//! Group sales records by region and report the per-region total —
//! the canonical "group by + per-group aggregate" shape.
//!
//! Each group becomes a record of its region and its total, built by two inner
//! comprehensions over the group, and a loop writes one line per record.

use super::common::expect_stdout;

#[test]
fn groupby_rollup() {
    expect_stdout("groupby_rollup", &["east: 200", "south: 75", "west: 300"]);
}
