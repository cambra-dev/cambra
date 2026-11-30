//! Checking an inferred tree for unresolved types must allocate no faster than the tree grows.
//!
//! The check visits every node, and an error it reports names the expression whose type failed
//! by its symbolic rendering. That rendering is linear in the expression's size, so building it
//! at every node, error or not, makes a nested expression cost the square of its depth. Measured
//! here, the check makes 9 allocations at depth 40 and 10 at depth 80; rendering at every node, it
//! made 9,389 and 36,370.
//!
//! Allocation count is the probe rather than wall-clock, as in `nested_extract_allocations`: it
//! is deterministic, so the guard is a hard bound.

use crate::it::alloc_probe::allocations;
use cambra::ccl::context::{Phase, compile_to};
use cambra::ccl::infer::check_fully_typed;

/// `x = 1`, then `x` with `+ 1` applied `depth` times, each application around the last.
fn nested_additions(depth: usize) -> String {
    let mut term = "x".to_string();
    for _ in 0..depth {
        term = format!("({term} + 1)");
    }
    format!("x = 1\n{term}\n")
}

/// Allocations `check_fully_typed` performs on the inferred tree of `code`.
fn check_allocations(code: &str) -> usize {
    let loaded = cambra::ccl::load::LoadedProgram::test(code);
    let expr = compile_to(&loaded, Phase::Infer).expect("the program compiles");
    let mut checked = false;
    let allocs = allocations(|| checked = check_fully_typed(&expr).is_ok());
    assert!(checked, "the inferred tree is fully typed");
    allocs
}

#[test]
fn checking_a_nested_expression_allocates_linearly_in_its_depth() {
    let (shallow, deep) = (
        check_allocations(&nested_additions(40)),
        check_allocations(&nested_additions(80)),
    );
    assert!(
        deep < shallow * 3,
        "doubling the depth from 40 to 80 multiplied the check's allocations from {shallow} to \
         {deep}: the check is building a rendering it does not report"
    );
}
