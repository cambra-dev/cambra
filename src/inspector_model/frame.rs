//! Rendering a probe frame: the JSON probe publishing sends.
//!
//! A pure function of the probe table and the sources' windows, so it is wire
//! and only its delivery is transport. Leaving it behind the websocket route would
//! have put a socket between a host with no sockets and the bytes it needs.
//!
//! The shape is declared once, as the `Serialize` types below.
//! `wire_check::assert_probe_frame_shape` pins it from outside: its key lists
//! are written out rather than derived from these types, so a field renamed
//! here fails there.

use std::collections::BTreeMap;

use crate::ccl::provenance::NodeId;
use crate::interpreter::value_probe::{Flow, ProbeTable, ReadingRow, SourceWindow};

/// What `/api/live` sends: the whole probe state, published after a pull that
/// carried rows.
///
/// Borrows from the [`ProbeTable`] and the source windows it renders: a frame
/// is built to be serialized at once, so copying every rendered string out of
/// the table first would buy nothing.
#[derive(Debug, serde::Serialize)]
pub struct ProbeFrame<'a> {
    /// The `main` branch version whose payload this frame's node ids are meant
    /// against, as `meta.version` names it. A client holding a payload of a
    /// lower version refetches it rather than matching these ids against the
    /// wrong node table.
    pub version: u64,
    /// Frames published before and including this one, so a client that
    /// reconnects or misses a wake can tell it is behind. A reading's own `seq`
    /// is the finer signal, for a gap within one probe's readings.
    pub published: u64,
    /// Whether the run is over and this frame is the last. A reader that never
    /// sees one and then loses the socket has been disconnected; a reader
    /// holding one knows the quiet is the end rather than a pause.
    #[serde(rename = "final")]
    pub final_frame: bool,
    /// Every node with a probe that has carried rows, in ascending `NodeId`.
    pub nodes: Vec<ProbedNode<'a>>,
    /// Every source with a window. A source ships beside the operators rather
    /// than among them: it has no producer and takes no `get`.
    pub sources: Vec<SourceWindowWire<'a>>,
}

/// One operator's probes.
#[derive(Debug, serde::Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ProbedNode<'a> {
    pub node_id: NodeId,
    /// In ascending `producer_id`.
    pub probes: Vec<ProbeWire<'a>>,
}

/// One probe's last row-carrying reading, with the guards of its newest.
#[derive(Debug, serde::Serialize)]
#[serde(rename_all = "camelCase")]
pub struct ProbeWire<'a> {
    pub producer_id: usize,
    pub producer: &'a str,
    pub shape: &'static str,
    /// The newest reading's completeness, which may have advanced past the
    /// rows'.
    pub completeness: Option<&'a str>,
    /// The newest reading's obsolete guard, which may have grown past the
    /// rows'.
    pub obsolete: Option<&'a str>,
    pub note: Option<&'static str>,
    /// The reading's position in the probe table's total order. A client that
    /// sees the same `seq` in two frames is looking at the same rows, which is
    /// how it measures how long a probe has gone without new ones.
    pub seq: u64,
    /// Whether newer readings of this probe carried nothing.
    ///
    /// A producer under a settling scheduler answers empty many times per row,
    /// so most probes are stale in most frames.
    pub stale: bool,
    pub total: usize,
    /// `total - rows.len()`.
    pub dropped: usize,
    pub rows: Vec<RowWire<'a>>,
}

/// One rendered row.
#[derive(Debug, serde::Serialize)]
pub struct RowWire<'a> {
    pub key: Option<&'a str>,
    pub value: &'a str,
    pub deleted: bool,
}

/// A source's retained window.
#[derive(Debug, serde::Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SourceWindowWire<'a> {
    /// The `IterateExtent`s over the source's domain. A source is not a graph
    /// node, so these are where a click on its window resolves.
    pub node_ids: &'a [NodeId],
    pub name: &'a str,
    pub total: usize,
    /// `total - rows.len()`.
    pub dropped: usize,
    pub rows: Vec<RowWire<'a>>,
}

/// Build the probe frame for the probe table's current state.
///
/// Each probe contributes the rows of its last flow rather than of its newest
/// reading. A producer pulled twice in one pass answers the second call empty,
/// and another answers with the same tile twice, so the newest reading's rows
/// are the wrong ones to send and merging the two double-counts. See
/// [`ProbeTable::last_flow`](crate::interpreter::value_probe::ProbeTable::last_flow).
///
/// Completeness and the obsolete guard come from the newest reading instead.
/// Both advance on readings that carry nothing, so the last flow's would report
/// a region the producer has since grown past as current.
pub fn probe_frame<'a>(
    probes: &'a ProbeTable,
    sources: &'a [SourceWindow],
    version: u64,
    published: u64,
    final_frame: bool,
) -> ProbeFrame<'a> {
    // Ordered by `NodeId`, which is both stable and meaningful: an operator's id
    // is minted when it is constructed, and construction is bottom-up, so a
    // smaller id sits further upstream.
    let mut by_node: BTreeMap<NodeId, Vec<ProbeWire<'a>>> = BTreeMap::new();
    for (node_id, producer_id) in probes.probe_keys() {
        let Some(node) = node_id else { continue };
        let Some(flow) = probes.last_flow(node_id, producer_id) else {
            continue;
        };
        by_node.entry(node).or_default().push(probe_wire(flow));
    }
    let nodes = by_node
        .into_iter()
        .map(|(node_id, mut node_probes)| {
            // A node's probes are keyed by the producer's allocation counter, so
            // ordering by it is stable across frames; a `HashMap` iteration is not.
            node_probes.sort_by_key(|probe| probe.producer_id);
            ProbedNode {
                node_id,
                probes: node_probes,
            }
        })
        .collect();
    let sources = sources
        .iter()
        .map(|window| SourceWindowWire {
            node_ids: &window.node_ids,
            name: &window.name,
            total: window.total,
            dropped: window.dropped(),
            rows: window.rows.iter().map(row_wire).collect(),
        })
        .collect();
    ProbeFrame {
        version,
        published,
        final_frame,
        nodes,
        sources,
    }
}

/// [`probe_frame`], serialized: the text a publish sends.
pub fn render_probe_frame(
    probes: &ProbeTable,
    sources: &[SourceWindow],
    version: u64,
    published: u64,
    final_frame: bool,
) -> String {
    serde_json::to_string(&probe_frame(
        probes,
        sources,
        version,
        published,
        final_frame,
    ))
    .expect("a probe frame holds only strings, numbers and booleans")
}

fn row_wire(row: &ReadingRow) -> RowWire<'_> {
    RowWire {
        key: row.key.as_deref(),
        value: &row.value,
        deleted: row.deleted,
    }
}

fn probe_wire(flow: Flow<'_>) -> ProbeWire<'_> {
    let reading = flow.rows;
    ProbeWire {
        producer_id: reading.producer_id,
        producer: &reading.producer,
        shape: reading.shape,
        completeness: flow.newest.completeness.as_deref(),
        obsolete: flow.newest.obsolete.as_deref(),
        note: reading.note,
        seq: reading.seq,
        stale: flow.stale(),
        total: reading.total,
        dropped: reading.dropped(),
        rows: reading.rows.iter().map(row_wire).collect(),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use bit_set::BitSet;
    use serde_json::Value;

    use super::*;
    use crate::inspector_server::wire_check::assert_probe_frame_shape;
    use crate::interpreter::{
        ColumnValue, Value as CellValue,
        tiling::{FunctionGuard, Predicate, Tile, TileGuard},
        value_probe::{ProbeTable, ROWS_PER_READING, one_key_store, render_source_window},
    };

    /// The obsolete guard of a collection producer whose consumer has released
    /// the keys up to `through`, or nothing.
    fn released(through: Option<u64>) -> TileGuard {
        TileGuard::Function(FunctionGuard::Domain(match through {
            Some(key) => Predicate::at_or_below(CellValue::UInt(key)),
            None => Predicate::False,
        }))
    }

    /// The committed frame, shared with the frontend's tests once a reader of
    /// `/api/live` exists there.
    const GOLDEN: &str = "web/src/__fixtures__/probe_frame.json";

    fn strings(values: &[&str]) -> Tile {
        Tile::Scalar(ColumnValue::Strings(
            values.iter().map(|s| (*s).into()).collect(),
        ))
    }

    fn collection(values: &[&str], deleted: &[usize]) -> Tile {
        Tile::data_function(
            Tile::uints_from_rows(0..values.len()),
            Box::new(strings(values)),
            Predicate::True,
            deleted.iter().copied().collect::<BitSet>(),
        )
    }

    /// Replace each id `minted` holds with its position in `minted`, counting
    /// from 1, so the frame is the same bytes in every process. An id `minted`
    /// does not hold fails: the frame named a node the test never built.
    fn renumber(v: &mut Value, minted: &HashMap<u64, u64>) {
        let renumbered = |id: &Value| {
            let raw = id.as_u64().expect("an id is a number");
            let ordinal = minted.get(&raw).unwrap_or_else(|| {
                panic!("the frame names node {raw}, which the test never minted")
            });
            Value::from(*ordinal)
        };
        for node in v["nodes"].as_array_mut().expect("nodes") {
            node["nodeId"] = renumbered(&node["nodeId"]);
        }
        for source in v["sources"].as_array_mut().expect("sources") {
            for id in source["nodeIds"].as_array_mut().expect("nodeIds") {
                *id = renumbered(id);
            }
        }
    }

    /// A producer's terminal answer is usually empty, and its consumer releases
    /// after the `get` that carried the rows, so the guards a frame ships come
    /// from the newest reading while its rows come from the last flow.
    #[test]
    fn a_probe_ships_its_newest_guards_beside_its_last_rows() {
        let mut probes = ProbeTable::with_defaults();
        let node = NodeId::fresh();
        let partial = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(vec![0, 1])),
            Box::new(strings(&["a", "b"])),
            Predicate::at_or_below(CellValue::UInt(1)),
            BitSet::new(),
        );
        probes.observe_held(Some(node), 1, "IterateExtent#1", &partial, &released(None));
        let terminal = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(Vec::new())),
            Box::new(strings(&[])),
            Predicate::True,
            BitSet::new(),
        );
        probes.observe_held(
            Some(node),
            1,
            "IterateExtent#1",
            &terminal,
            &released(Some(1)),
        );

        let frame = probe_frame(&probes, &[], 0, 1, true);
        let probe = &frame.nodes[0].probes[0];
        assert_eq!(probe.rows.len(), 2, "the rows are the last flow's");
        assert!(probe.stale);
        assert_eq!(probe.completeness, Some("True"));
        assert_eq!(
            probe.obsolete.map(str::to_string),
            Some(format!("{:?}", released(Some(1))))
        );
    }

    /// A probe ships only its last flow, so a producer that was pulled and
    /// answered empty every time is absent from the frame, the same as one
    /// nothing pulled.
    #[test]
    fn a_probe_whose_every_reading_is_empty_ships_no_node() {
        let mut probes = ProbeTable::with_defaults();
        let node = NodeId::fresh();
        let empty = Tile::data_function(
            Tile::Scalar(ColumnValue::UInts(Vec::new())),
            Box::new(strings(&[])),
            Predicate::True,
            BitSet::new(),
        );
        probes.observe_held(Some(node), 1, "IterateExtent#1", &empty, &released(None));
        probes.observe_held(Some(node), 1, "IterateExtent#1", &empty, &released(None));

        let frame = probe_frame(&probes, &[], 0, 1, true);
        assert!(
            frame.nodes.is_empty(),
            "a pulled producer that answered empty ships nothing"
        );
    }

    /// One frame covering every row shape the pane renders: a stale probe, a
    /// deleted row, a record codomain, a store's changelog, a reading truncated
    /// past the row cap, two probes on one node, and a source window.
    #[test]
    fn a_probe_frame_matches_its_golden() {
        let ids: Vec<NodeId> = (0..4).map(|_| NodeId::fresh()).collect();
        let mut table = ProbeTable::with_defaults();
        {
            table.observe_held(
                Some(ids[0]),
                1,
                "IterateExtent#1",
                &collection(&["a", "b"], &[]),
                &released(None),
            );
            table.observe_held(
                Some(ids[0]),
                1,
                "IterateExtent#1",
                &collection(&[], &[]),
                &released(Some(1)),
            );
            table.observe_held(
                Some(ids[1]),
                1,
                "Restrict#1",
                &collection(&["a", "skip"], &[1]),
                &released(None),
            );
            table.observe_held(
                Some(ids[1]),
                2,
                "Restrict#2",
                &collection(&["b"], &[]),
                &released(Some(0)),
            );
            let mut fields = HashMap::new();
            fields.insert("text".into(), strings(&["a"]));
            fields.insert("tagged".into(), strings(&["> a"]));
            table.observe_held(
                Some(ids[2]),
                1,
                "FanIn#1",
                &Tile::data_function(
                    Tile::Scalar(ColumnValue::UInts(vec![0])),
                    Box::new(Tile::record(fields)),
                    Predicate::True,
                    BitSet::new(),
                ),
                &released(None),
            );
            table.observe_held(
                Some(ids[3]),
                1,
                "Commit#1",
                &one_key_store(
                    "acc",
                    vec![0, 1],
                    Tile::Scalar(ColumnValue::Variants(vec![
                        CellValue::Unit,
                        CellValue::Unit,
                    ])),
                    Some(1),
                    true,
                ),
                &released(None),
            );
            let long: Vec<String> = (0..ROWS_PER_READING + 2).map(|i| format!("v{i}")).collect();
            let long: Vec<&str> = long.iter().map(String::as_str).collect();
            table.observe_held(
                Some(ids[3]),
                2,
                "MapResult#1",
                &collection(&long, &[]),
                &released(None),
            );
        }
        let window = render_source_window(
            vec![ids[0]],
            "stdin",
            1,
            &Tile::Scalar(ColumnValue::UInts(vec![1])),
            &strings(&["b"]),
        );

        let mut frame = serde_json::to_value(probe_frame(&table, &[window], 1, 2, false))
            .expect("a probe frame serializes");
        assert_probe_frame_shape(&frame);
        let minted: HashMap<u64, u64> = ids
            .iter()
            .zip(1..)
            .map(|(id, ordinal)| (id.as_u64(), ordinal))
            .collect();
        renumber(&mut frame, &minted);
        let rendered = serde_json::to_string_pretty(&frame).expect("pretty") + "\n";

        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(GOLDEN);
        if std::env::var_os("CAMBRA_BLESS").is_some() {
            std::fs::write(&path, &rendered).expect("writing the golden frame");
        }
        let golden = std::fs::read_to_string(&path).unwrap_or_default();
        assert_eq!(
            rendered, golden,
            "the probe frame differs from {GOLDEN}; if the change is intended, re-run \
             with CAMBRA_BLESS=1 and review the fixture's diff"
        );
    }
}
