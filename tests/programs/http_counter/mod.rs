//! A scalar transactional mutable variable shared *live* across endpoints: `POST /set`
//! overwrites `latest` (`Mut(String, Txn)`, last-write-wins); `GET /get` reads its
//! current value cross-endpoint. The GET reads `latest` inside a `with begin():` block that
//! only reads: a transaction of `latest`'s store, placed in the commit order when the
//! request arrives, whose reply rides its commit keyed by the request position (which is
//! how the HTTP sink dispatches). It resolves over a *live* store, where the terminal
//! `await_final` read would never converge.
//!
//! The reply carries no id: replies are keyed by the request loop's positions, so
//! plain position-based HTTP dispatch on `String` values suffices — no
//! `{id, payload}` records.

use super::common::Server;

#[test]
fn http_counter() {
    let server = Server::start(include_str!("program.cambra"));

    let got = {
        assert_eq!(server.get("/get"), "(none)");
        // Two overwrites, then read: the live mutable variable must reflect the *latest*
        // committed value (`bob`) — not the init `(none)`, nor the first write
        // `alice`. Writes precede the read, so it isn't racing cross-endpoint
        // commit visibility.
        server.post("/set", "alice");
        assert_eq!(server.get("/get"), "alice");
        server.post("/set", "bob");
        server.get("/get")
    };
    assert_eq!(got, "bob");
}

/// A *computed* live cross-endpoint read: `GET /get` replies `latest + "!"`, where
/// `latest` is overwritten by `POST /set`. The GET block's reply tap holds the computed
/// value, and this confirms it resolves at runtime rather than hanging. (A `String`
/// reply — the http sink only serializes `Strings` — with a non-identity map, the point
/// being the map, not the value.)
#[test]
fn http_computed_live_read() {
    let source = indoc::indoc!(
        r#"
            import std::http as http_api
            run std::http::serve(port="{PORT}", method="POST", path="/set") as setter
            setter_replies: Feed(http_api::Response)
            set_reqs = [request.body() for request in setter::requests]
            run std::http::serve(port="{PORT}", method="GET", path="/get") as getter
            getter_replies: Feed(http_api::Response)
            get_reqs = [request.body() for request in getter::requests]
            latest: Mut(String, Txn) := "(none)"
            for msg in set_reqs:
                with begin():
                    latest := msg
                setter_replies << http_api::ok_text("ok\n")
            for req in get_reqs:
                with begin():
                    getter_replies << http_api::ok_text(latest + "!")
            setter::respond(setter_replies)
            getter::respond(getter_replies)
            "#
    );
    let server = Server::start(source);

    let got = {
        // Overwrite to `bob`, then read the computed reply `bob!`.
        server.post("/set", "alice");
        server.post("/set", "bob");
        server.get("/get")
    };
    assert_eq!(got.trim(), "bob!");
}

/// A *multi-variable* live cross-endpoint read: `GET /get` replies `a + b`,
/// reading **two** live mutable variables in one transaction. Snapshot consistency requires both
/// reads to come from one commit snapshot, which the GET block's transaction reads them at. A
/// `POST /set` writes both mutable variables, so `a + b` reflects the latest committed
/// values.
#[test]
fn http_multi_mut_var_live_read() {
    let source = indoc::indoc!(
        r#"
            import std::http as http_api
            run std::http::serve(port="{PORT}", method="POST", path="/set") as setter
            setter_replies: Feed(http_api::Response)
            set_reqs = [request.body() for request in setter::requests]
            run std::http::serve(port="{PORT}", method="GET", path="/get") as getter
            getter_replies: Feed(http_api::Response)
            get_reqs = [request.body() for request in getter::requests]
            a: Mut(String, Txn) := "a0"
            b: Mut(String, Txn) := "b0"
            for msg in set_reqs:
                with begin():
                    a := msg
                    b := msg
                setter_replies << http_api::ok_text("ok\n")
            for req in get_reqs:
                with begin():
                    getter_replies << http_api::ok_text(a + b)
            setter::respond(setter_replies)
            getter::respond(getter_replies)
            "#
    );
    let server = Server::start(source);

    let got = {
        server.post("/set", "x");
        server.get("/get")
    };
    assert_eq!(got.trim(), "xx");
}
