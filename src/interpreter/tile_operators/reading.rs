use crate::interpreter::Tile;
use bit_set::BitSet;
use std::sync::PoisonError;
use std::sync::RwLock;
use std::{
    collections::HashMap,
    hash::BuildHasher,
    sync::Arc,
    time::{SystemTime, UNIX_EPOCH},
};

use super::*;
use crate::ccl::ReadingKind;
use crate::interpreter::operator_graph::value;
use crate::interpreter::{BaseType, ColumnValue, Consumer, Extent, Value, fields_in_order};

/// What the run has read at one site ([`Reading::site`](crate::ccl::Reading::site)):
/// one value per position, taken the first time any reader asks for the position and returned
/// to every reader after (`docs/chl-spec.md`, "Inputs from outside the program").
///
/// It is input from outside the program, held at the boundary as a data source's arrival state
/// is, and every [`Readings`] operator of the site reads it. A pass may copy a reading, and
/// the copies are one evaluation: each asks for the positions its operand carries, so they agree
/// whichever rows each evaluates them at and whichever asks first.
///
/// A position is held until no reader can ask for it again. A reader whose rows are the loops'
/// positions asks for a position until it has released every key whose first components are the
/// position's ([`Extensions`]). A reader whose rows are a transaction driver's attempts asks for
/// a position until the driver has finished the position's item, since a retried attempt reads
/// what the first read (`docs/chl-spec.md`, "Inputs from outside the program").
#[derive(Debug)]
pub struct ReadingSource {
    kind: ReadingKind,
    /// The value taken at each position, by the position's [`components`].
    values: HashMap<Vec<Value>, i64>,
    /// The item of each position a reader of attempts evaluated: the source position of the
    /// item the attempt ran for.
    items: HashMap<Vec<Value>, Value>,
    /// Each reader, by the index [`Self::join`] or [`Self::join_attempts`] gave it.
    readers: Vec<Reader>,
}

/// One reader of a [`ReadingSource`].
#[derive(Debug, Default)]
struct Reader {
    /// What its releases cover, or `None` before its first release.
    released: Option<TileGuard>,
    /// A key path of one of its rows, which spells the keys of its rows at any position
    /// ([`Extensions::of`]), or `None` before its first row.
    row: Option<Vec<Value>>,
    /// Its producer is gone, and it asks for nothing more.
    gone: bool,
    /// For a reader whose rows are a transaction driver's attempts, the items the driver has
    /// finished, by their source positions. `None` for a reader whose rows are the loops'
    /// positions.
    finished: Option<Predicate>,
}

impl Reader {
    /// Whether this reader asks for `position` again. `items` holds the item of each position a
    /// reader of attempts evaluated.
    fn asks_for(&self, position: &[Value], items: &HashMap<Vec<Value>, Value>) -> bool {
        if self.gone || self.released.as_ref().is_some_and(TileGuard::is_universal) {
            return false;
        }
        // An attempt's row is the attempt, which no position is a key of. A position no attempt
        // has evaluated is held until one evaluates it or the reader is gone.
        if let Some(finished) = &self.finished {
            return items
                .get(position)
                .is_none_or(|item| !finished.contains(item));
        }
        let Some(released) = &self.released else {
            return true;
        };
        match &self.row {
            Some(row) => !Extensions::of(row, position).covered_by(released),
            None => true,
        }
    }
}

impl ReadingSource {
    pub fn new(kind: ReadingKind) -> Self {
        Self {
            kind,
            values: HashMap::new(),
            items: HashMap::new(),
            readers: Vec::new(),
        }
    }

    pub fn kind(&self) -> ReadingKind {
        self.kind
    }

    /// A new reader whose rows are the loops' positions, which has released nothing.
    fn join(&mut self) -> usize {
        self.readers.push(Reader::default());
        self.readers.len() - 1
    }

    /// A new reader whose rows are a transaction driver's attempts, whose driver has finished no
    /// item.
    fn join_attempts(&mut self) -> usize {
        self.readers.push(Reader {
            finished: Some(Predicate::False),
            ..Reader::default()
        });
        self.readers.len() - 1
    }

    /// The value at `position`, a position's [`components`], which `reader` evaluates at the row
    /// whose key path is `row`: the value already recorded there, or a new one.
    ///
    /// A loop's position is its key, and the passes after `ObserveWorld` elimination may evaluate
    /// a copy of the call under more loops than the call stands in, never fewer, keeping the keys
    /// outermost first. So the row's key path begins with the position.
    fn at(&mut self, reader: usize, position: Vec<Value>, row: &[Value]) -> i64 {
        let mut keys = Vec::new();
        row.iter().for_each(|key| components(key, &mut keys));
        assert!(
            keys.starts_with(&position),
            "a reading of `{}` at the position {position:?} is evaluated at the row {row:?}, whose \
             keys do not begin with the position",
            self.kind,
        );
        self.readers[reader].row.get_or_insert_with(|| row.to_vec());
        let kind = self.kind;
        *self.values.entry(position).or_insert_with(|| take(kind))
    }

    /// The value at `position`, a position's [`components`], which `reader`, a reader of a
    /// transaction driver's attempts, evaluates for an attempt at the item whose source position
    /// is `item`: the value already recorded there, or a new one.
    ///
    /// The transaction stands in one loop, the outermost, so the position begins with the item's.
    fn at_attempt(&mut self, reader: usize, position: Vec<Value>, item: Value) -> i64 {
        assert!(
            self.readers[reader].finished.is_some(),
            "reader {reader} of `{}` reads a loop's positions, not attempts",
            self.kind,
        );
        let mut leading = Vec::new();
        components(&item, &mut leading);
        assert!(
            position.starts_with(&leading),
            "a reading of `{}` at the position {position:?} is evaluated for the item {item:?}, \
             whose position does not begin it",
            self.kind,
        );
        self.items.insert(position.clone(), item);
        let kind = self.kind;
        *self.values.entry(position).or_insert_with(|| take(kind))
    }

    /// Record that `reader`'s driver has finished the items `finished`, and drop every position
    /// no reader asks for.
    fn finish(&mut self, reader: usize, finished: Predicate) {
        self.readers[reader].finished = Some(finished);
        self.forget();
    }

    /// Record what `reader` has released so far, and drop every position no reader asks for.
    fn release(&mut self, reader: usize, released: TileGuard) {
        self.readers[reader].released = Some(released);
        self.forget();
    }

    /// `reader`'s producer is gone.
    fn leave(&mut self, reader: usize) {
        self.readers[reader].gone = true;
        self.forget();
    }

    /// Drop the value at every position no reader asks for again.
    fn forget(&mut self) {
        let (readers, items) = (&self.readers, &self.items);
        self.values
            .retain(|position, _| readers.iter().any(|r| r.asks_for(position, items)));
        let values = &self.values;
        self.items
            .retain(|position, _| values.contains_key(position));
    }
}

/// The components of a key or a position, outermost first: a record's fields in order, the
/// payload of a tagged key, and any other value itself. A loop over several generators keys its
/// rows by the record of their positions, and a feed under nested loops by the record of the
/// loops' positions (`src/ccl/feed_nest.rs`), so a row's components are the positions of the
/// loops around it, whatever records the levels group them in.
fn components(value: &Value, out: &mut Vec<Value>) {
    match value {
        Value::Record(fields) => fields_in_order(fields.keys())
            .into_iter()
            .for_each(|name| components(&fields[name], out)),
        Value::Union { inner, .. } => components(inner, out),
        other => out.push(other.clone()),
    }
}

/// The outermost of the positions `operand` holds, an operand of a reading at `level`:
/// `ObserveWorld` elimination gives a reading under one loop that loop's position, and under
/// several the tuple of their positions, outermost first (`src/ccl/observe_world.rs`).
fn outermost_position(operand: Value, level: CurryLevel) -> Value {
    if level == CurryLevel::new(1) {
        return operand;
    }
    let Value::Record(mut positions) = operand else {
        unreachable!(
            "a reading under several loops takes the tuple of their positions, got {operand:?}"
        );
    };
    positions
        .remove(&crate::interpreter::tuple_field(0))
        .expect("a tuple of positions holds the outermost first")
}

/// The keys of a reader's rows whose components begin with one position's: the whole keys of the
/// levels the position fills, and over the level it fills in part, the record whose leading
/// fields are the position's.
#[derive(Debug)]
struct Extensions {
    whole: Vec<Value>,
    part: Option<Predicate>,
}

impl Extensions {
    /// The keys of the rows that share `row`'s levels and begin with `position`'s components.
    fn of(row: &[Value], position: &[Value]) -> Self {
        let mut rest = position;
        let mut whole = Vec::new();
        for key in row {
            if rest.is_empty() {
                break;
            }
            let (spelled, part) = Self::spell(key, &mut rest);
            match part {
                None => whole.push(spelled),
                Some(part) => {
                    return Self {
                        whole,
                        part: Some(part),
                    };
                }
            }
        }
        assert!(
            rest.is_empty(),
            "the row {row:?} holds the position {position:?}"
        );
        Self { whole, part: None }
    }

    /// `key` with its leading components replaced by those `rest` holds, taking them from it,
    /// and, where `rest` runs out inside it, the predicate of the keys sharing them.
    fn spell(key: &Value, rest: &mut &[Value]) -> (Value, Option<Predicate>) {
        match key {
            Value::Record(fields) => {
                let mut spelled = HashMap::new();
                let mut parts = HashMap::new();
                let mut partial = false;
                for name in fields_in_order(fields.keys()) {
                    let field = &fields[name];
                    if rest.is_empty() {
                        partial = true;
                        parts.insert(name.clone(), Predicate::True);
                        continue;
                    }
                    let (value, part) = Self::spell(field, rest);
                    partial |= part.is_some();
                    parts.insert(
                        name.clone(),
                        part.unwrap_or_else(|| Predicate::point(value.clone())),
                    );
                    spelled.insert(name.clone(), value);
                }
                match partial {
                    true => (Value::Unit, Some(Predicate::normalized_record(parts))),
                    false => (Value::Record(spelled), None),
                }
            }
            Value::Union { tag, inner } => {
                let (value, part) = Self::spell(inner, rest);
                match part {
                    None => (
                        Value::Union {
                            tag: tag.clone(),
                            inner: Box::new(value),
                        },
                        None,
                    ),
                    Some(part) => (
                        Value::Unit,
                        Some(Predicate::tagged(
                            std::iter::once((tag.clone(), part)).collect(),
                            false,
                        )),
                    ),
                }
            }
            _ => {
                let (first, after) = rest.split_first().expect("a component is left");
                *rest = after;
                (first.clone(), None)
            }
        }
    }

    /// Whether `released` covers every one of these keys.
    fn covered_by(&self, released: &TileGuard) -> bool {
        match &self.part {
            None if self.whole.is_empty() => released.is_universal(),
            None => released.covers_path(&self.whole),
            Some(part) => covers_part(released, &self.whole, part, 0),
        }
    }
}

/// Whether `guard`, at `level`, covers every key at the level beneath the path `whole` that
/// `part` admits, and every path through one. Where `guard` is a union of arms, it answers for an
/// arm that covers them alone, and keeps a position whose keys only the arms together cover.
fn covers_part(guard: &TileGuard, whole: &[Value], part: &Predicate, level: usize) -> bool {
    match guard {
        TileGuard::Or(arms) => arms.iter().any(|arm| covers_part(arm, whole, part, level)),
        TileGuard::Function(FunctionGuard::Domain(pred)) if level < whole.len() => {
            pred.contains_path(&whole[..=level])
        }
        TileGuard::Function(FunctionGuard::Domain(pred)) => pred.subsumes(&Predicate::qualified(
            Predicate::exactly(whole),
            part.clone(),
        )),
        TileGuard::Function(FunctionGuard::Codomain(inner)) if level < whole.len() => {
            covers_part(inner, whole, part, level + 1)
        }
        TileGuard::Function(FunctionGuard::Codomain(inner)) => inner.is_universal(),
        TileGuard::Record(fields) => fields
            .values()
            .all(|field| covers_part(field, whole, part, level)),
        TileGuard::Union(_) => {
            unreachable!("a reading's Int output has no variant payload guard")
        }
        TileGuard::Scalar(pred) | TileGuard::Aggregation(pred) => {
            let rows = TileGuard::leaf_rows(pred);
            rows.is_true() || (level <= whole.len() && rows.contains_path(&whole[..level]))
        }
    }
}

/// A new reading of `kind`.
fn take(kind: ReadingKind) -> i64 {
    match kind {
        ReadingKind::Clock => clock(),
        ReadingKind::Random => std::collections::hash_map::RandomState::new().hash_one(0u8) as i64,
    }
}

/// The system wall clock, in signed nanoseconds since the Unix epoch, without correction
/// (`docs/chl-spec.md`, "`time::now()`").
fn clock() -> i64 {
    epoch_nanoseconds(SystemTime::now())
}

fn epoch_nanoseconds(sample: SystemTime) -> i64 {
    let nanos = match sample.duration_since(UNIX_EPOCH) {
        Ok(d) => d.as_nanos() as i128,
        Err(e) => -(e.duration().as_nanos() as i128),
    };
    i64::try_from(nanos).expect("system clock reading is outside the Int range in nanoseconds")
}

/// A reading at each of its positions: outside every loop, the one position with no keys; in a
/// loop, the position each of `input`'s values at `level` holds, the operand `ObserveWorld`
/// elimination gave the call (`src/ccl/observe_world.rs`).
///
/// The values come from the call path's [`ReadingSource`], which every copy of the call reads.
/// The keys above each value say which rows a release covers, and so when the source may forget
/// a position. In a transaction writer's body the outermost keys are the driver's attempts
/// instead, and the driver's finished items say when ([`Readings::in_attempts`]).
pub struct Readings {
    /// Output tiling: an `Int`, or `input`'s tiling with an `Int` at `level`.
    base: OperatorBase,
    /// The positions, one at each value at `level`, or `None` outside every loop.
    input: Option<std::sync::Arc<dyn TileOperator>>,
    source: Arc<RwLock<ReadingSource>>,
    /// The level whose values the reading replaces.
    level: CurryLevel,
    /// In a transaction writer's body, the items the driver has finished
    /// ([`Finished`](crate::interpreter::commit_operator::Finished)).
    finished: Option<std::sync::Arc<dyn TileOperator>>,
}

impl Readings {
    /// The reading at the one position outside every loop.
    pub fn once(source: Arc<RwLock<ReadingSource>>) -> Self {
        Self {
            base: OperatorBase::new(Tiling::cells(Extent::Base(BaseType::Int))),
            input: None,
            source,
            level: CurryLevel::OUTERMOST,
            finished: None,
        }
    }

    /// The reading at the position of each of `input`'s values at `level`.
    pub fn at(
        input: std::sync::Arc<dyn TileOperator>,
        source: Arc<RwLock<ReadingSource>>,
        level: CurryLevel,
    ) -> Self {
        let tiling = with_values_at(
            input.tiling(),
            level,
            Tiling::cells(Extent::Base(BaseType::Int)),
        );
        Self {
            base: OperatorBase::new(tiling),
            input: Some(input),
            source,
            level,
            finished: None,
        }
    }

    /// The reading at the position of each of `input`'s values at `level`, in a transaction
    /// writer's body: `input`'s outermost keys are the driver's attempts, and each position
    /// begins with the source position of the attempt's item. `finished` is the items the
    /// driver has finished ([`Finished`](crate::interpreter::commit_operator::Finished)). The
    /// source keeps a position until its item is finished, since a retried attempt asks for it
    /// again.
    pub fn in_attempts(
        input: std::sync::Arc<dyn TileOperator>,
        source: Arc<RwLock<ReadingSource>>,
        level: CurryLevel,
        finished: std::sync::Arc<dyn TileOperator>,
    ) -> Self {
        Self {
            finished: Some(finished),
            ..Self::at(input, source, level)
        }
    }
}

impl TileOperator for Readings {
    impl_operator_base!();

    fn visit_inputs(&self, visit: &mut dyn FnMut(InputEdgeSpec<'_>)) {
        if let Some(input) = &self.input {
            visit(value("input", &**input));
        }
        if let Some(finished) = &self.finished {
            visit(value("finished", &**finished));
        }
    }

    fn subscribe(
        self: std::sync::Arc<Self>,
        _intent_guard: TileGuard,
        consumer: Box<dyn Consumer>,
        cx: &mut SubscribeContext,
    ) -> Box<dyn TileProducer> {
        let reader = {
            let mut source = self.source.write().unwrap_or_else(PoisonError::into_inner);
            match self.finished {
                Some(_) => source.join_attempts(),
                None => source.join(),
            }
        };
        // The finished items change no value this operator emits: they say only which positions
        // the source may forget, and each pull reads them. So their notifications wake nothing.
        let finished = self.finished.as_ref().map(|finished| {
            finished
                .clone()
                .subscribe(finished.tiling().universal_guard(), Box::new(|| {}), cx)
        });
        let mut base = ProducerBase::new(
            ReadingsProducer::alloc_id(),
            self.tiling(),
            self.clone(),
            cx,
        );
        let input = match &self.input {
            Some(input) => Some(input.clone().subscribe(
                input.tiling().universal_guard(),
                consumer,
                cx,
            )),
            None => {
                // A reading outside a loop has one position, available on subscription.
                base = base.leaf(crate::interpreter::notifications::shared_consumer(consumer));
                None
            }
        };
        Box::new(ReadingsProducer {
            base,
            input,
            source: Arc::clone(&self.source),
            reader,
            level: self.level,
            finished,
        })
    }
}

struct ReadingsProducer {
    base: ProducerBase,
    input: Option<Box<dyn TileProducer>>,
    source: Arc<RwLock<ReadingSource>>,
    /// This producer's index among the source's readers.
    reader: usize,
    level: CurryLevel,
    /// In a transaction writer's body, the driver's finished items.
    finished: Option<Box<dyn TileProducer>>,
}

impl Drop for ReadingsProducer {
    fn drop(&mut self) {
        self.source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .leave(self.reader);
    }
}

impl TileProducer for ReadingsProducer {
    impl_producer_base!();

    fn visit_input_producers(&self, visit: &mut dyn FnMut(&str, &dyn TileProducer)) {
        if let Some(input) = &self.input {
            visit("input", &**input);
        }
        if let Some(finished) = &self.finished {
            visit("finished", &**finished);
        }
    }

    fn get_impl(&self, projection_guard: TileGuard) -> Tile {
        let Some(input) = &self.input else {
            if self.obsolete_guard().is_universal() {
                return self.tiling().empty_tile();
            }
            let reading = self
                .source
                .write()
                .unwrap_or_else(PoisonError::into_inner)
                .at(self.reader, Vec::new(), &[]);
            let mut output = Tile::Scalar(ColumnValue::ints(vec![reading]));
            output.remove_guarded(self.obsolete_guard().clone());
            return output;
        };
        let input_guard = match projection_guard {
            TileGuard::Function(FunctionGuard::Domain(p)) => {
                TileGuard::Function(FunctionGuard::Domain(p))
            }
            _ => input.tiling().universal_guard(),
        };
        let mut output = input.get(input_guard);
        // The key path of each value at `level`, and the rows among them the input marks
        // deleted, which are never read and take no reading. At the outermost level every value
        // stands at the path with no keys.
        let (rows, deleted) = match self.level.enclosing() {
            Some(rows) => match output.values_at(rows) {
                Tile::DataFunction { deleted, .. } => (output.paths_at(rows), deleted.clone()),
                other => unreachable!("a reading's rows are a level of keys, got {other:?}"),
            },
            None => (
                vec![Vec::new(); output.values_at(self.level).rows()],
                BitSet::new(),
            ),
        };
        let operands = output.values_at(self.level);
        let mut source = self.source.write().unwrap_or_else(PoisonError::into_inner);
        let readings: Vec<i64> = rows
            .iter()
            .enumerate()
            .map(|(row, path)| {
                if deleted.contains(row) {
                    return 0;
                }
                let operand = operands.index_at(row);
                let mut position = Vec::new();
                components(&operand, &mut position);
                match self.finished {
                    Some(_) => {
                        let item = outermost_position(operand, self.level);
                        source.at_attempt(self.reader, position, item)
                    }
                    None => source.at(self.reader, position, path),
                }
            })
            .collect();
        if let Some(finished) = &self.finished {
            let Tile::DataFunction {
                domain_predicate, ..
            } = finished.get(finished.tiling().universal_guard())
            else {
                unreachable!("a driver's finished items are a collection over its source");
            };
            source.finish(self.reader, domain_predicate);
        }
        let slot = output.values_at_mut(self.level);
        assert_eq!(
            slot.rows(),
            readings.len(),
            "each value of the input stands at one position"
        );
        *slot = Tile::Scalar(ColumnValue::ints(readings));
        output.remove_guarded(self.obsolete_guard().clone());
        output
    }

    /// The output is rebuilt from the input's keys on every pull, so only a release naming a
    /// whole value at `level` reaches the input, as for [`MapResultToConst`]. The source drops
    /// every position all its readers have released.
    fn release_impl(&self, obsolete_guard: TileGuard) {
        self.source
            .write()
            .unwrap_or_else(PoisonError::into_inner)
            .release(self.reader, self.obsolete_guard());
        if let Some(input) = &self.input {
            let upstream = crate::interpreter::tiling::through_shared_levels(
                obsolete_guard,
                self.level.index(),
                input.tiling(),
            );
            input.release(upstream);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clock_samples_are_signed_and_uncorrected() {
        use std::time::Duration;
        let offset = Duration::from_nanos(123);
        assert_eq!(epoch_nanoseconds(UNIX_EPOCH + offset), 123);
        assert_eq!(epoch_nanoseconds(UNIX_EPOCH), 0);
        assert_eq!(epoch_nanoseconds(UNIX_EPOCH - offset), -123);
    }

    #[test]
    #[should_panic(expected = "system clock reading is outside the Int range")]
    fn clock_samples_outside_int_range_are_rejected() {
        let offset = std::time::Duration::from_nanos(i64::MAX as u64 + 1);
        epoch_nanoseconds(UNIX_EPOCH + offset);
    }

    fn exactly(path: &[Value]) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(Predicate::exactly(path)))
    }

    fn pair(outer: u64, inner: u64) -> Value {
        Value::Record(HashMap::from([
            (crate::interpreter::tuple_field(0), Value::UInt(outer)),
            (crate::interpreter::tuple_field(1), Value::UInt(inner)),
        ]))
    }

    /// A reader of attempts keeps a position while its item's attempt may be retried, its rows
    /// released or not, and drops it once the driver finishes the item.
    #[test]
    fn a_reader_of_attempts_keeps_a_position_until_its_item_is_finished() {
        let mut source = ReadingSource::new(ReadingKind::Random);
        let reader = source.join_attempts();
        let item = Value::index(2);
        let first = source.at_attempt(reader, vec![item.clone()], item.clone());
        source.release(reader, exactly(&[Value::UInt(0)]));
        assert_eq!(
            source.at_attempt(reader, vec![item.clone()], item.clone()),
            first,
            "a retried attempt reads what the first read"
        );
        source.finish(reader, Predicate::point(Value::index(1)));
        assert_eq!(source.values.len(), 1, "item 2 is not finished");
        source.finish(reader, Predicate::at_or_below(Value::index(2)));
        assert!(source.values.is_empty());
        assert!(source.items.is_empty());
    }

    /// A position is dropped once every reader has released it, and kept while one has not.
    #[test]
    fn a_position_is_forgotten_once_every_reader_released_it() {
        let mut source = ReadingSource::new(ReadingKind::Random);
        let (a, b) = (source.join(), source.join());
        let one = [Value::UInt(1)];
        let two = [Value::UInt(2)];
        let kept = source.at(a, two.to_vec(), &two);
        source.at(a, one.to_vec(), &one);
        source.at(b, one.to_vec(), &one);
        source.release(a, exactly(&one));
        assert_eq!(source.values.len(), 2, "b has not released 1");
        source.release(b, exactly(&one));
        assert_eq!(source.values.len(), 1);
        assert_eq!(source.at(a, two.to_vec(), &two), kept);
    }

    /// A reader whose producer is gone asks for nothing, so it holds no position back.
    #[test]
    fn a_reader_that_left_holds_nothing_back() {
        let mut source = ReadingSource::new(ReadingKind::Random);
        let (a, b) = (source.join(), source.join());
        let one = [Value::UInt(1)];
        source.at(b, one.to_vec(), &one);
        source.leave(a);
        assert_eq!(source.values.len(), 1, "b has not released 1");
        source.release(b, exactly(&one));
        assert!(source.values.is_empty());
    }

    /// A copy evaluated under an inner loop as well reads the value of its own position at
    /// every inner row, and the position is held until every row extending it is released.
    #[test]
    fn rows_under_an_inner_loop_share_their_position() {
        let mut source = ReadingSource::new(ReadingKind::Random);
        let reader = source.join();
        let outer = [Value::UInt(0)];
        let first = source.at(reader, outer.to_vec(), &[pair(0, 0)]);
        assert_eq!(source.at(reader, outer.to_vec(), &[pair(0, 1)]), first);
        let row = |outer: u64, inner| {
            Predicate::normalized_record(HashMap::from([
                (
                    crate::interpreter::tuple_field(0),
                    Predicate::point(Value::UInt(outer)),
                ),
                (crate::interpreter::tuple_field(1), inner),
            ]))
        };
        let released = |inner| TileGuard::Function(FunctionGuard::Domain(row(0, inner)));
        source.release(reader, released(Predicate::at_or_below(Value::UInt(1))));
        assert_eq!(
            source.values.len(),
            1,
            "a later inner row may still read the position"
        );
        source.release(reader, released(Predicate::True));
        assert!(source.values.is_empty());
    }
}
