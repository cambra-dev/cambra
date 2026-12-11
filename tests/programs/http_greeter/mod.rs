//! Three HTTP endpoints on the same port, sharing an outer `prefix` let —
//! `GET /greet` (static), `POST /echo` (passthrough), `POST /shout` (templated).
//!
//! The executable serves the routes; each request is sent after the previous reply.

use super::common::Server;

#[test]
fn http_greeter() {
    let server = Server::start(include_str!("program.cambra"));

    let actual = [
        server.get("/greet"),
        server.post("/echo", "world"),
        server.post("/shout", "loud"),
    ];
    assert_eq!(
        actual,
        [
            "Hello, stranger!\n",
            "You said: world\n",
            "Hello, loud!!!\n",
        ],
    );
}
