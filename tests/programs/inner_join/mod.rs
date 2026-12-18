//! SQL-style INNER JOIN over two record lists — pair each user with their
//! orders by user-id, projecting customer name and order total.

use super::common::expect_stdout;

#[test]
fn inner_join() {
    expect_stdout("inner_join", &["alice: 50", "alice: 100", "bob: 75"]);
}
