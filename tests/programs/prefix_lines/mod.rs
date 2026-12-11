//! The canonical streaming-pipeline shape: transform each element of a
//! string list with a constant prefix.

use super::common::expect_stdout;

#[test]
fn prefix_lines() {
    expect_stdout("prefix_lines", &["> hello", "> world"]);
}
