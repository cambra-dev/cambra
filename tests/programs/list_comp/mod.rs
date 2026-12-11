//! An unfiltered comprehension over a list literal, used once.
//!
//! The inspector fixture `list_comp`: the only one carrying nodes the
//! comprehension phase mints (`via: "Comprehension"`). A comprehension bound
//! by a `let` is generalized and monomorphization re-tags its clone, so this
//! one appears directly as the loop's source.

use super::common::expect_stdout;

#[test]
fn list_comp() {
    expect_stdout("list_comp", &["2", "3"]);
}
