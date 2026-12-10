//! Write each element of a literal list to stdout.
//!
//! The second of the inspector's two full-wire canaries (fixture `list_min`):
//! being this small, its snapshot is the one to read when asking what the
//! payload looks like at all.

use super::common::expect_stdout;

#[test]
fn list_min() {
    expect_stdout("list_min", &["1", "2", "3", "4"]);
}
