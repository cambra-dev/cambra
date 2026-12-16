//! The example programs of the `cambra-coding` skill, compiled and run.
//!
//! The skill teaches CHL through the commented programs in
//! `.claude/skills/cambra-coding/examples/`, and an agent imitates them. Each test asserts the sink output
//! its example's header comment states, so an example that stops compiling or changes its output
//! fails here. The tests live outside the skill so
//! that the skill directory holds only what an agent reads.

use std::{collections::BTreeSet, fs, path::Path, path::PathBuf};

use super::common::{Server, expect_stdout_file};

fn examples_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(".claude/skills/cambra-coding/examples")
}

/// Every example's path relative to [`examples_dir`]. A test below runs each one.
const EXAMPLES: &[&str] = &[
    "sales_report.cambra",
    "inventory_service.cambra",
    "command_stream.cambra",
    "modules/shop.cambra",
    "modules/ledger.cambra",
    "modules/pricing.cambra",
];

#[test]
fn sales_report() {
    expect_stdout_file(
        &examples_dir().join("sales_report.cambra"),
        "",
        &["ada: 1215", "bo: 1500", "cy: 0", "largest: 1500"],
    );
}

#[test]
fn inventory_service() {
    let server = Server::start(include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/.claude/skills/cambra-coding/examples/inventory_service.cambra"
    )));
    let replies = [
        server.post("/reserve", "pen"),
        server.post("/reserve", "pen"),
        server.post("/reserve", "ink"),
        server.post("/reserve", "cap"),
        server.post("/restock", "ink"),
        server.post("/restock", "cap"),
        server.post("/reserve", "ink"),
        server.get("/last"),
    ];
    assert_eq!(
        replies,
        [
            "reserved pen",
            "sold out: pen",
            "sold out: ink",
            "sold out: cap",
            "restocked ink",
            "unknown cap",
            "reserved ink",
            "ink",
        ]
    );
}

#[test]
fn command_stream() {
    expect_stdout_file(
        &examples_dir().join("command_stream.cambra"),
        "inc\ninc\n\nreset\ninc\ndec\ninc\ninc\n",
        &["2"],
    );
}

/// `shop.cambra` is the root; it runs `ledger.cambra`, which imports `pricing.cambra`.
#[test]
fn modules() {
    expect_stdout_file(&examples_dir().join("modules/shop.cambra"), "", &["702"]);
}

#[test]
fn every_example_is_tested() {
    fn cambra_files(dir: &Path, root: &Path, found: &mut BTreeSet<String>) {
        for entry in fs::read_dir(dir).expect("examples directory is readable") {
            let path = entry.expect("examples entry is readable").path();
            if path.is_dir() {
                cambra_files(&path, root, found);
            } else if path.extension().is_some_and(|ext| ext == "cambra") {
                let relative = path.strip_prefix(root).unwrap().to_string_lossy();
                found.insert(relative.into_owned());
            }
        }
    }
    let root = examples_dir();
    let mut found = BTreeSet::new();
    cambra_files(&root, &root, &mut found);
    let listed: BTreeSet<String> = EXAMPLES.iter().map(|s| s.to_string()).collect();
    assert_eq!(
        found, listed,
        "each example under `.claude/skills/cambra-coding/examples/` needs a test in this file \
         and an entry in `EXAMPLES`"
    );
}
