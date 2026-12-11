//! A function returns collection data read from its private Feed. The caller
//! combines that collection's total with contributions to its own Feed.

use super::common::expect_stdout;

#[test]
fn defer_lift() {
    expect_stdout("defer_lift", &["10"]);
}
