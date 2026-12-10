//! Bind a variable, then use it in a second expression — smoke-test for
//! sequencing and reference resolution.

use super::common::expect_stdout;

#[test]
fn arithmetic() {
    expect_stdout("arithmetic", &["20"]);
}
