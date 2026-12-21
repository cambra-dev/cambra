//! Rebuild both regions from the original rows after each edit. A line's
//! sequence number ties the answer to its edit even if stdout delivers another
//! position first.

use super::common::expect_stdin_program_within;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;
use std::time::Duration;

enum Edit {
    Customer(&'static str, &'static str),
    Product(&'static str, &'static str, i64),
    Order(&'static str, &'static str, &'static str, i64, &'static str),
}

#[test]
fn existing_orders_follow_price_category_and_customer_edits() {
    use Edit::{Customer, Order, Product};

    let mut input = String::new();
    let mut expected = Vec::new();
    let mut customers = HashMap::new();
    let mut products = HashMap::new();
    let mut orders = HashMap::new();
    let edits = [
        Customer("u1", "eu"),
        Customer("u2", "eu"),
        Customer("u3", "us"),
        Product("p1", "toys", 3),
        Product("p2", "books", 5),
        Product("p3", "toys", 2),
        Order("o1a", "u1", "p1", 2, "paid"),
        Order("o1b", "u1", "p2", 1, "paid"),
        Order("o2", "u2", "p3", 4, "paid"),
        Order("o3", "u3", "p2", 3, "paid"),
        Order("o4", "u3", "p1", 10, "cancelled"),
        Order("o5", "u1", "p1", 1, "paid"),
        Product("p1", "toys", 1),
        Product("p2", "toys", 5),
        Customer("u1", "us"),
        Order("o3", "u3", "p2", 3, "cancelled"),
        Order("o5", "u1", "p3", 2, "paid"),
        Order("o2", "u2", "p3", 4, "cancelled"),
        Product("p3", "toys", 0),
        Customer("u1", "eu"),
        Order("o1a", "u1", "p1", 2, "cancelled"),
        Order("o1b", "u1", "p2", 1, "cancelled"),
        Order("o5", "u1", "p3", 2, "cancelled"),
        Order("o4", "u3", "p1", 1, "paid"),
    ];
    for (step, edit) in edits.into_iter().enumerate() {
        let form = match edit {
            Customer(id, region) => {
                customers.insert(id, region);
                format!("kind=customer&id={id}&region={region}")
            }
            Product(id, category, price) => {
                products.insert(id, (category, price));
                format!("kind=product&id={id}&category={category}&price={price}")
            }
            Order(id, customer, sku, qty, status) => {
                orders.insert(id, (customer, sku, qty, status));
                format!(
                    "kind=order&id={id}&customer={customer}&sku={sku}&qty={qty}&status={status}"
                )
            }
        };
        input.push_str(&form);
        input.push('\n');
        let mut snapshot = (step + 1).to_string();
        for region in ["eu", "us"] {
            let mut buyers = HashSet::new();
            let mut sales = HashMap::<_, i64>::new();
            for &(buyer, sku, qty, status) in orders.values() {
                if status == "cancelled" || customers[buyer] != region {
                    continue;
                }
                buyers.insert(buyer);
                let (category, price) = products[sku];
                *sales.entry(category).or_default() += qty * price;
            }
            let top = sales
                .values()
                .max()
                .map_or_else(|| "-".to_owned(), i64::to_string);
            let active = if buyers.is_empty() {
                "-".to_owned()
            } else {
                buyers.len().to_string()
            };
            write!(snapshot, " {top} {active}").unwrap();
        }
        expected.push(snapshot);
    }
    // The static storefront's first order has two lines.
    assert_eq!(expected[10], "11 14 2 15 1");
    // The CLI compiles the graph and executes all 24 transactions in one process.
    // With debug checks under concurrent CI load that exceeded the usual 30 s.
    // Keep the entire sequence under the suite's one-minute budget.
    expect_stdin_program_within(
        "indexed_storefront",
        &input,
        &expected.iter().map(String::as_str).collect::<Vec<_>>(),
        Duration::from_secs(60),
    );
}

/// The two foreign keys are the customer ID and the SKU. Repricing
/// and recategorizing use the same SKU index.
#[test]
fn customer_and_product_edits_have_an_order_index_each() {
    use cambra::ccl::context::{Phase, compile_to};
    use cambra::ccl::load::LoadedProgram;
    fn collect(expr: &cambra::ccl::Expr, names: &mut Vec<String>) {
        if let cambra::ccl::TypedExprNode::MutDecl { binding, .. } = &expr.node {
            let name = binding.name.base();
            if name.starts_with("joined'index_orders") && !name.ends_with("_count") {
                names.push(name.to_owned());
            }
        }
        expr.walk_children(|child| collect(child, names));
    }
    let program = LoadedProgram::test(include_str!("program.cambra"));
    let inlined = compile_to(&program, Phase::Inline).expect("the storefront derives");
    let mut indexes = Vec::new();
    collect(&inlined, &mut indexes);
    indexes.sort();
    assert_eq!(indexes, ["joined'index_orders", "joined'index_orders1"]);
}
