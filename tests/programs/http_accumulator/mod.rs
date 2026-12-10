//! POST /sign appends to an induction accumulator and returns its running text.
//! One unconditional Feed write per request constructs a nominal Response. Its
//! collection retains the exact request domain required by the response connection.

use super::common::Server;

#[test]
fn http_accumulator() {
    let server = Server::start(include_str!("program.cambra"));

    // Each POST adds an entry; the response is the full guestbook so far.
    let actual = [
        server.post("/sign", "alice: hi"),
        server.post("/sign", "bob: hello"),
        server.post("/sign", "carol: hey"),
    ];
    assert_eq!(
        actual,
        [
            "alice: hi\n",
            "alice: hi\nbob: hello\n",
            "alice: hi\nbob: hello\ncarol: hey\n",
        ],
    );
}
