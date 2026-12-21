use std::borrow::Cow;

use super::*;
use crate::interpreter::{
    Consumer, Projection, SubscribeContext, Tile, Value, operator_graph::value,
};

/// A value consumed as one key cannot be indexed before all its parts are known.
/// Materialization collapses each complete value at a level to its cell layout.
pub(crate) struct MaterializeValue {
    base: OperatorBase,
    input: Arc<dyn TileOperator>,
    level: CurryLevel,
}

impl dyn TileOperator {
    /// A consumer of rows at `level` needs physical keys for each enclosing collection.
    pub(crate) fn rows_at(self: Arc<Self>, level: CurryLevel) -> Arc<dyn TileOperator> {
        let depth = self.tiling().levels();
        if depth >= level.index() {
            return self;
        }
        let level = CurryLevel::new(depth);
        let input = self;
        let Tiling::Scalar(extent @ Extent::Function { .. }) = input.tiling().values_at(level)
        else {
            return input;
        };
        let tiling = with_values_at(input.tiling(), level, Tiling::from_extent(extent));
        Arc::new(MaterializeValue {
            base: OperatorBase::new(tiling),
            input,
            level,
        })
    }
}

impl MaterializeValue {
    pub(crate) fn when_needed(
        input: Arc<dyn TileOperator>,
        level: CurryLevel,
    ) -> Arc<dyn TileOperator> {
        if !input.tiling().values_at(level).holds_a_level() {
            return input;
        }
        let cells = Tiling::cells(input.tiling().values_at(level).extent());
        let tiling = with_values_at(input.tiling(), level, cells);
        Arc::new(Self {
            base: OperatorBase::new(tiling),
            input,
            level,
        })
    }
}

/// Both pulls and notifications about a part of a value name that value's enclosing row.
fn materialized_rows(projection: &Projection, level: CurryLevel) -> Projection {
    if level == CurryLevel::OUTERMOST && projection != &Projection::Nothing {
        Projection::Everything
    } else {
        projection.rows().above(level)
    }
}

impl TileOperator for MaterializeValue {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        visit(value("input", &*self.input));
    }

    fn subscribe(
        self: Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let level = self.level;
        let input = self.input.clone().subscribe(
            self.input.tiling().universal_guard(),
            crate::interpreter::notifications::restating(
                Box::new(move |region| materialized_rows(region, level)),
                consumer,
            ),
            cx,
        );
        Box::new(MaterializeValueProducer {
            base: ProducerBase::new(
                MaterializeValueProducer::alloc_id(),
                self.tiling(),
                self.clone(),
                cx,
            ),
            input,
            level,
        })
    }
}

struct MaterializeValueProducer {
    base: ProducerBase,
    input: Box<dyn TileProducer>,
    level: CurryLevel,
}

impl TileProducer for MaterializeValueProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        visit("input", &*self.input);
    }

    fn restates(&self) -> Restates {
        Restates::Above(self.level)
    }

    fn input_level(&self, _role: &str, level: CurryLevel) -> Option<CurryLevel> {
        Some(level)
    }

    fn get_impl(&self, guard: TileGuard) -> Tile {
        let projection = guard.projection_for(self);
        if projection == Projection::Nothing {
            return self.tiling().empty_tile();
        }
        let mut input = self
            .input
            .get(materialized_rows(&projection, self.level).guard(self.input.tiling()));
        // A dropped row is stated complete or withheld, so a release of the answer reaches it
        // ([`compact_answer`]).
        compact_answer(&mut input, || self.input.withheld_guard());
        let mut out = if let Tiling::Scalar(extent @ Extent::Function { .. }) =
            self.input.tiling().values_at(self.level)
        {
            let opened = input
                .values_at(self.level)
                .collection_with_extent(Some(extent))
                .entries()
                .open_rows(
                    self.tiling().values_at(self.level),
                    &input.row_paths_at(self.level.index()),
                );
            input.replace_values_at(self.level, opened);
            input
        } else {
            materialize_ready(input, self.level, self.tiling())
        };
        out.remove_guarded(self.obsolete_guard());
        out.restrict_to(&projection, self.tiling());
        out
    }

    fn release_impl(&self, guard: TileGuard) {
        self.input
            .release(crate::interpreter::tiling::through_shared_levels(
                guard,
                self.level.index(),
                self.input.tiling(),
            ));
    }
}

/// A row is withheld while any of its value's parts can still arrive.
fn materialize_ready(mut input: Tile, level: CurryLevel, output: &Tiling) -> Tile {
    let extent = output.values_at(level).extent();
    let Some(above) = level.enclosing() else {
        return if input.is_terminal() && input.has_materializable_row(0) {
            materialize_collections(input)
        } else {
            output.empty_tile()
        };
    };
    let paths = input.row_paths_at(level.index());
    let complete = input.completion_at(above);
    let mut keep = Vec::with_capacity(paths.len());
    let mut values: Vec<Value> = Vec::new();
    for row in 0..paths.len() {
        let value = input
            .group_at(level, row)
            .and_then(materialize_complete_value);
        keep.push(value.is_some());
        values.extend(value);
    }
    let withheld: Vec<&[Value]> = paths
        .iter()
        .zip(&keep)
        .filter(|(path, keep)| !**keep && !complete.contains_path(path))
        .map(|(path, _)| path.as_slice())
        .collect();
    input.withhold(above, &keep, &withheld);
    input.unfollow_values_at(level);
    *input.values_at_mut(level) = Tile::from_values(values, &extent);
    input.state_held_values_complete();
    input
}

/// Read a complete one-row group whose predicates are relative to that group.
pub(super) fn materialize_complete_value(group: Cow<'_, Tile>) -> Option<Value> {
    (group.is_terminal() && group.has_materializable_row(0))
        .then(|| materialized_row(group.into_owned()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interpreter::{BaseType, Extent, FuncBinding, Predicate};
    use bit_set::BitSet;

    #[test]
    fn materialization_waits_for_the_whole_key_value() {
        let input = |closed| {
            Tile::data_function(
                Tile::from_uints(vec![0]),
                Box::new(Tile::from_ints(vec![1])),
                if closed {
                    Predicate::True
                } else {
                    Predicate::False
                },
                BitSet::new(),
            )
        };
        let output = Tiling::cells(Extent::Function {
            domain: Box::new(Extent::UInt),
            codomain: Box::new(Extent::Base(BaseType::Int)),
        });
        assert!(materialize_ready(input(false), CurryLevel::OUTERMOST, &output).is_empty());
        assert_eq!(
            materialize_ready(input(true), CurryLevel::OUTERMOST, &output).as_single(),
            Some(Value::Function(vec![FuncBinding {
                input: Value::UInt(0),
                output: Value::int(1)
            }])),
        );
    }

    #[test]
    fn materialization_withholds_only_the_incomplete_rows() {
        let groups = Tile::grouped(
            vec![0, 1],
            Tile::uints_from_rows([0, 0]),
            Box::new(Tile::from_ints(vec![1, 2])),
            Predicate::True.qualified_by(&Predicate::point(Value::UInt(0)), 0),
            BitSet::new(),
        );
        let input = Tile::data_function(
            Tile::uints_from_rows([0, 1]),
            Box::new(groups),
            Predicate::False,
            BitSet::new(),
        );
        let output = Tiling::data_function(
            Extent::UInt,
            Tiling::cells(Extent::Function {
                domain: Box::new(Extent::UInt),
                codomain: Box::new(Extent::Base(BaseType::Int)),
            }),
        );
        let out = materialize_ready(input, CurryLevel::new(1), &output);
        let Tile::DataFunction {
            domain,
            codomain,
            domain_predicate,
            ..
        } = out
        else {
            panic!("a stream of keys");
        };
        assert_eq!(*domain, Tile::uints_from_rows([0]));
        assert_eq!(codomain.len(), 1);
        assert!(domain_predicate.contains(&Value::UInt(0)));
        assert!(!domain_predicate.contains(&Value::UInt(1)));
    }
}
