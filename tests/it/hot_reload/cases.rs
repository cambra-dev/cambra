//! One case per row of the guard table in `tests/it/hot_reload.rs`.

use std::sync::PoisonError;
use std::{collections::HashMap, sync::mpsc, thread, time::Duration};

use indoc::{formatdoc, indoc};
use rstest_log::rstest;

use cambra::{
    ccl::context::{GlobalContext, Phase, ReuseTally},
    interpreter::{TestSink, Value, http_server::BIND_ADDRESS, operator_conversion::VarPath},
    live_program::{LiveProgram, MAIN_BRANCH, ReloadReport},
};

use super::harness::*;
use super::serving::{
    assert_port_released, drive_until, exchange, http_get, http_post, raw_http, raw_http_response,
    reserve_test_port, start_sink,
};

/// A loop the reload adds over a collection an existing loop folded reads that
/// collection whole.
///
/// The added loop starts at the value it declares, which summarizes no position,
/// so the elements the running program has read are elements it still has to
/// read. The collection is a list literal, so a fresh iteration over it is the
/// same collection and the reload builds one.
///
/// The regression this pins: the binding under `items` is spent once the first
/// fold finishes, so the reload rebuilds it for a live operator, and while that
/// rebuild was recorded as a *change* to what `items` computes the existing loop
/// lost its own kept iteration too and re-folded the whole list on top of the
/// value it was carrying. `n` came back `"abcabc"` — a value silently doubled by
/// a reload that changed nothing about it.
#[test]
fn a_loop_added_over_a_folded_collection_reads_it_whole() {
    let fold = |added: &str, result: &str| {
        format!(
            indoc! {r#"
                items = ["a", "b", "c"]
                n := ""
                for x in items:
                    n := n + x
                {added}{result}
            "#},
            added = added,
            result = result,
        )
    };
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &fold("", "n")).expect("v1 compiles");
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "abc",
        "the fold runs to the end, so `items` is spent"
    );

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &fold(
            indoc::indoc! {r#"
                p := ""
                for y in items:
                    p := p + y
                "#},
            "n + p",
        ),
    )
    .expect("a second loop over a list literal is a collection this version can build again");

    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "abcabc",
        "`n` carries and folds nothing more; `p` starts at its init and folds the list whole",
    );
}

/// A loop the reload adds over a collection it cannot read again begins above
/// that collection, and the report says so.
///
/// `seen` is a view over a request source, so the elements the first loop read
/// are gone: its readers released them, and a source offers a new producer only
/// what its retired producers had not released — the same condition read off two
/// mechanisms. Rebuilding `seen` recovers neither, and `m` declares its own init
/// rather than carrying one, so there is no position it can start at that is the
/// beginning of what it reads.
///
/// Accepted rather than refused, because there is nothing better available: the
/// elements are gone, so folding from where the input starts is all that is
/// left. What the source does not say is whether the author meant a running
/// total from here or a view of history, so the report names the loop and how
/// much it will not see. `interpreter-hot-reload-persisted-annotation` is where
/// the declaration comes to state it.
#[test]
fn a_loop_that_cannot_read_its_collection_from_the_start_is_reported() {
    let port = reserve_test_port();
    let (v1, v2) = (
        source("view-fold", port),
        source("view-fold-revariabled", port),
    );
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &v1).expect("v1 compiles");
    let before: Vec<String> = exchange(&mut live, move || {
        (1..=3)
            .map(|i| http_post(port, "/bump", &i.to_string()))
            .collect()
    });
    assert_eq!(before, vec!["1!", "1!2!", "1!2!3!"]);

    let report = live
        .reload_text(&mut ctx, MAIN_BRANCH, &v2)
        .expect("the elements are gone, so this is a fact about the reload rather than a refusal");
    let rendered: Vec<String> = report.unreadable.iter().map(ToString::to_string).collect();
    assert_eq!(
        rendered.len(),
        1,
        "one loop begins above its input: {rendered:?}"
    );
    assert!(
        rendered[0].contains("`m`") && rendered[0].contains("element 3"),
        "the report names the variable and where it begins: {rendered:?}",
    );
    // The report is a field, not part of the difference: a reply that rendered
    // both would say it twice, and deriving it for the difference as well would
    // compile the planned tree a second time.
    assert!(
        !report.diff.contains("`m`"),
        "the difference carries the difference and nothing else: {}",
        report.diff,
    );

    let after = exchange(&mut live, move || vec![http_post(port, "/bump", "4")]);
    assert_eq!(
        after,
        vec!["4!"],
        "`m` folds from where `seen` starts, which is the fourth request",
    );
}

/// A reload that adds no loop over a consumed input reports none.
///
/// The complement of the case above, and what keeps the report from reading as
/// noise: a loop whose collection this version can build again is rebuilt and
/// folds it whole, so nothing is unreadable.
#[test]
fn a_loop_added_over_a_buildable_collection_reports_nothing() {
    let mut ctx = GlobalContext::default();
    let v1 = indoc! {r#"
        items = ["a", "b", "c"]
        n := ""
        for x in items:
            n := n + x
        n
    "#};
    let v2 = indoc! {r#"
        items = ["a", "b", "c"]
        n := ""
        for x in items:
            n := n + x
        p := ""
        for y in items:
            p := p + y
        n + p
    "#};
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "abc");

    let report = live
        .reload_text(&mut ctx, MAIN_BRANCH, v2)
        .expect("accepted");
    assert!(
        report.unreadable.is_empty(),
        "`items` is a list literal, so `p`'s loop reads it whole: {:?}",
        report.unreadable,
    );
}

/// A stateless loop that gains an accumulator over an advanced source is
/// reported, though nothing corresponded at its input.
///
/// The complement of
/// `a_loop_that_cannot_read_its_collection_from_the_start_is_reported`, and what
/// keeps the report from being incidental. There the previous version had a
/// store folding that input, so a correspondence names how far it got. Here it
/// had a stateless loop over `/q`, which records nothing at that node — and the
/// request already answered is just as gone. The report reads where the loop
/// will begin off the source itself in that case ([`source_start`]), so which
/// shape the previous version had does not decide whether the author is told.
///
/// `a_stateless_loop_may_gain_an_accumulator_over_an_advanced_source` is the same
/// reload, asserting what the two variables come to hold.
#[test]
fn a_stateless_loop_gaining_an_accumulator_over_an_advanced_source_is_reported() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("one-stateful-loop", port));

    let before = exchange(&mut live, move || {
        vec![http_post(port, "/p", "x"), http_post(port, "/q", "x")]
    });
    assert_eq!(before, vec!["a\n", "q\n"]);

    let report = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("one-stateful-loop-both", port),
        )
        .expect("`n` is unchanged and `m` is new");
    let rendered: Vec<String> = report.unreadable.iter().map(ToString::to_string).collect();
    assert_eq!(
        rendered.len(),
        1,
        "`m` begins above `/q`, and `n` carries so it does not: {rendered:?}",
    );
    assert!(
        rendered[0].contains("`m`") && rendered[0].contains("element 1"),
        "the report names the variable and where it begins: {rendered:?}",
    );
}

/// A loop the reload adds over a source nothing has read begins at that source's
/// first element, and is not reported.
///
/// The ordinary added-endpoint case, and the lower bound on the report: `/tick`
/// is a route this version opens, so its first position is `0` and the loop over
/// it reads everything it will ever be offered.
#[test]
fn a_loop_added_over_an_unread_source_reports_nothing() {
    let port = reserve_test_port();
    let mut ctx = GlobalContext::default();
    let mut live =
        LiveProgram::start_text(&mut ctx, &source("view-fold", port)).expect("v1 compiles");
    let before: Vec<String> = exchange(&mut live, move || {
        (1..=3)
            .map(|i| http_post(port, "/bump", &i.to_string()))
            .collect()
    });
    assert_eq!(before, vec!["1!", "1!2!", "1!2!3!"]);

    let report = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("view-fold-second-route", port),
        )
        .expect("a loop over a second route reads a source of its own");
    assert!(
        report.unreadable.is_empty(),
        "nothing has posted to `/tick`, so `t` begins at its first element: {:?}",
        report.unreadable,
    );

    let after = exchange(&mut live, move || {
        vec![http_post(port, "/bump", "4"), http_post(port, "/tick", "z")]
    });
    assert_eq!(
        after,
        vec!["1!2!3!4!", "z"],
        "`n` carries and continues; `t` folds from its own first request",
    );
}

/// A reload replaces the edited logic and leaves the untouched logic running,
/// with everything that logic has accumulated.
///
/// The guestbook is signed twice, `/peek` is edited, and the third signature
/// still returns all three entries.
///
/// Only the signing loop is stateful, so the program has one store with one key,
/// and `/peek`'s loop reaches no store at all. Editing `/peek` leaves the store's
/// term untouched, so the store is kept and the entries survive by being the
/// same accumulation rather than by being re-derived.
/// The gallery entry (`tests/programs/hot_reload/`) holds the case that
/// rebuilds it, over the same program.
#[test]
fn a_reload_keeps_the_state_of_logic_it_did_not_change() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    let before = exchange(&mut live, move || {
        vec![
            http_post(port, "/sign", "alice: hi"),
            http_post(port, "/sign", "bob: hello"),
            http_get(port, "/peek"),
        ]
    });
    assert_eq!(
        before,
        vec!["alice: hi\n", "alice: hi\nbob: hello\n", "peek\n"],
    );

    let report: ReloadReport = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("guestbook-stateless-edit", port),
        )
        .expect("the new version only changes logic between existing endpoints");

    let after = exchange(&mut live, move || {
        vec![
            http_get(port, "/peek"),
            http_post(port, "/sign", "carol: hey"),
        ]
    });
    assert_eq!(
        after,
        vec![
            // The edited binding was rebuilt.
            "peek edited\n",
            // The untouched one kept its accumulation across the swap.
            "alice: hi\nbob: hello\ncarol: hey\n",
        ],
    );

    let ReuseTally { kept, bound } = report.reuse;
    assert!(
        kept > 0 && kept < bound,
        "an edit to one of two independent bindings should keep some and rebuild some, \
         got {kept}/{bound}",
    );
}

/// A store resumes correctly however far its source has advanced.
///
/// The regression this pins: the writer body is fed through a buffer this store
/// appends to, so a decision is indexed by the row that produced it — the *n*th
/// position *this store* drove. A store resuming a running program starts at the
/// source's frontier rather than at `0`, so looking a decision up by absolute
/// position found nothing and the drive stopped, silently: the reload was
/// accepted, the program's other endpoints kept serving, and the resumed loop
/// answered nothing.
///
/// Six prior requests rather than the two or three the cases above use. That is
/// the whole point of this case: at one or two the row index and the absolute
/// position coincide often enough for the drive to stumble through, so the rest
/// of this suite passed throughout.
#[test]
fn a_store_resumes_however_far_its_source_has_advanced() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    let before: Vec<String> = exchange(&mut live, move || {
        (1..=6)
            .map(|i| http_post(port, "/sign", &format!("e{i}")))
            .collect()
    });
    assert_eq!(before.len(), 6);
    assert_eq!(before[5], "e1\ne2\ne3\ne4\ne5\ne6\n");

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("guestbook-stateful-edit", port),
    )
    .expect("editing a loop body is a change between existing endpoints");

    let after = exchange(&mut live, move || vec![http_post(port, "/sign", "e7")]);
    assert_eq!(
        after,
        // Six entries as they were recorded, and the seventh under the new rule.
        vec!["e1\ne2\ne3\ne4\ne5\ne6\n- e7\n"],
    );
}

/// Two accumulators of one loop keep their own values when the loop is
/// rewritten with them in the other order.
///
/// The regression this pins: a write set used to reach the store as an
/// unlabelled tuple, so an accumulator was known downstream only by its position
/// within its loop. Reordering two left both positions occupied and pointing at
/// each other, and resuming from them wrote each variable's history into the
/// other — `aaa|BBB` came back as `BBBa|aaaB`, which no assertion about a single
/// accumulator could have caught.
#[test]
fn reordering_two_accumulators_does_not_cross_their_state() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("two-accumulators", port));

    let before: Vec<String> = exchange(&mut live, move || {
        (0..3).map(|_| http_post(port, "/bump", "x")).collect()
    });
    assert_eq!(before[2], "aaa|BBB\n");

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("two-accumulators-reordered", port),
    )
    .expect("reordering two accumulators is a change between existing endpoints");

    let after = exchange(&mut live, move || vec![http_post(port, "/bump", "x")]);
    assert_eq!(
        after,
        vec!["aaaa|BBBB\n"],
        "each accumulator keeps its own value"
    );
}

/// A version may add an accumulator to a loop: the ones already there resume and
/// the new one starts from its init.
///
/// The complement of dropping one, which is refused — a variable the new version
/// introduces has no value to lose.
#[test]
fn a_loop_may_gain_an_accumulator() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("two-accumulators", port));

    let before: Vec<String> = exchange(&mut live, move || {
        (0..2).map(|_| http_post(port, "/bump", "x")).collect()
    });
    assert_eq!(before[1], "aa|BB\n");

    let report = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("two-accumulators-added", port),
        )
        .expect("adding an accumulator loses nothing");

    // One loop drives one position sequence, so the added variable begins where
    // the loop is rather than at the first element. The two that were there
    // carry, so only the added one is reported.
    let rendered: Vec<String> = report.unreadable.iter().map(ToString::to_string).collect();
    assert_eq!(
        rendered.len(),
        1,
        "one variable begins above the loop's input: {rendered:?}"
    );
    assert!(
        rendered[0].contains("`extra`") && rendered[0].contains("element 2"),
        "the report names the added variable and the two elements it will not see: {rendered:?}",
    );

    let after = exchange(&mut live, move || vec![http_post(port, "/bump", "x")]);
    assert_eq!(
        after,
        // The two that were there carry; the added one starts empty.
        vec!["aaa|BBB|c\n"],
    );
}

/// A variable that moves to another loop takes its value and counts what that
/// loop still has.
///
/// The value is the variable's; the position is the iteration's. `n` accumulated
/// over `/p` and now accumulates over `/q`, so it seeds with what it held and
/// decides the positions `/q` has not delivered — none of which its predecessor
/// ever read, so none is decided twice and none is skipped.
#[test]
fn a_variable_that_moves_to_another_loop_takes_its_value_and_restarts() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("one-stateful-loop", port));

    let before = exchange(&mut live, move || {
        vec![http_post(port, "/p", "x"), http_post(port, "/p", "x")]
    });
    assert_eq!(before, vec!["a\n", "aa\n"]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("one-stateful-loop-moved", port),
    )
    .expect("`n` is still declared, at the same type");

    let after = exchange(&mut live, move || {
        vec![http_post(port, "/q", "x"), http_post(port, "/p", "x")]
    });
    assert_eq!(
        after,
        vec!["aaa\n", "p\n"],
        "`n` carried its `aa` into the loop it moved to",
    );
}

/// A program that moves to another port keeps what it has accumulated.
///
/// Why a position is never carried: the new source shares nothing with the old
/// one — different route, different buffer, its own positions — so the loop over
/// it is a different iteration and says for itself where to start. The value is
/// the variable's and follows it, which is what an author moving a service to
/// another port means by keeping the guestbook.
#[test]
fn moving_a_program_to_another_port_keeps_its_state() {
    let old_port = reserve_test_port();
    let new_port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", old_port));

    let before = exchange(&mut live, move || {
        vec![
            http_post(old_port, "/sign", "alice"),
            http_post(old_port, "/sign", "bob"),
        ]
    });
    assert_eq!(before, vec!["alice\n", "alice\nbob\n"]);

    live.reload_text(&mut ctx, MAIN_BRANCH, &source("guestbook", new_port))
        .expect("`entries` is still declared, at the same type");

    let after = exchange(&mut live, move || {
        vec![http_post(new_port, "/sign", "carol")]
    });
    assert_eq!(
        after,
        vec!["alice\nbob\ncarol\n"],
        "the guestbook moved with the program",
    );

    // The old port served nothing after the swap, so it was released with its
    // last route.
    assert_port_released(old_port);
}

/// A root cell survives an edit to the writer that commits it.
///
/// The commit store is rebuilt, because the edit is inside its recurrence, and
/// resumes `latest` from the value the retired version had committed. The read
/// endpoint is untouched throughout, so a `GET` before any further write is
/// asking the resumed store directly.
///
/// The regression this pins: the commit store published its state and was
/// kept when unchanged, but nothing seeded a rebuilt one, so editing a
/// transactional writer silently reset the variable to its declared init.
#[test]
fn a_transactional_variable_survives_an_edit_to_its_writer() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("latest-write", port));

    let before = exchange(&mut live, move || {
        vec![http_post(port, "/set", "bob"), http_get(port, "/get")]
    });
    assert_eq!(before, vec!["ok\n", "bob"]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("latest-write-writer-edit", port),
    )
    .expect("editing a transactional writer is a change between existing endpoints");

    let after = exchange(&mut live, move || {
        vec![
            // Committed before the swap, so it stands as committed.
            http_get(port, "/get"),
            http_post(port, "/set", "carol"),
            // Committed after, so the new rule governs it.
            http_get(port, "/get"),
        ]
    });
    assert_eq!(after, vec!["bob", "ok\n", "carol!"]);
}

/// Editing one of `two-loops`' two independent loops leaves the other's store
/// kept, with its entries, and applies the new rule to the edited one.
#[test]
fn an_edit_to_one_accumulator_leaves_the_other_running() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("two-loops", port));

    let before = exchange(&mut live, move || {
        vec![http_post(port, "/a", "p"), http_post(port, "/b", "q")]
    });
    assert_eq!(before, vec!["p\n", "q\n"]);

    let report = live
        .reload_text(&mut ctx, MAIN_BRANCH, &source("two-loops-one-edited", port))
        .expect("editing one loop is a change between existing endpoints");
    // Reuse is not observable in the values below: a rebuilt store resumes
    // from the value it carried, so it answers what a kept one answers. The
    // tally is the only thing that tells the two apart, so the claim that one
    // store was kept rests on it.
    let ReuseTally { kept, bound } = report.reuse;
    assert!(
        kept > 0 && kept < bound,
        "one loop's subgraph is unchanged and the other's is edited, so a reload \
         keeps some and rebuilds some, got {kept}/{bound}",
    );

    let after = exchange(&mut live, move || {
        vec![http_post(port, "/a", "r"), http_post(port, "/b", "s")]
    });
    assert_eq!(
        after,
        vec![
            // Untouched: its store was kept, entries and all.
            "p\nr\n",
            // Edited: its store was rebuilt but resumed from `q`, so the entry it
            // already held stands as recorded and the new rule governs from here.
            // `q` keeping its original form also shows the two loops' state does
            // not collide, each being scoped by the source its loop reads.
            "q\n* s\n",
        ],
    );
}

/// How much a reload reuses does not depend on how many reloads came before it.
///
/// The regression this pins: while a binding's class was its identity hash when
/// kept and a fresh value when built, a first compilation handed out classes
/// that no later one reproduced, so every binding reading another was rebuilt on
/// the first reload and reuse only settled in on the second. A program is most
/// likely to be reloaded exactly once, which is the case that lost the most.
#[test]
fn reuse_does_not_depend_on_how_many_reloads_came_before() {
    let first = {
        let port = reserve_test_port();
        let (mut ctx, mut live) = start_sink(&source("two-loops", port));
        live.reload_text(&mut ctx, MAIN_BRANCH, &source("two-loops-one-edited", port))
            .expect("accepted")
            .reuse
    };
    let after_a_no_op = {
        let port = reserve_test_port();
        let (mut ctx, mut live) = start_sink(&source("two-loops", port));
        live.reload_text(&mut ctx, MAIN_BRANCH, &source("two-loops", port))
            .expect("accepted");
        live.reload_text(&mut ctx, MAIN_BRANCH, &source("two-loops-one-edited", port))
            .expect("accepted")
            .reuse
    };
    assert_eq!(
        first, after_a_no_op,
        "the same edit reused {first:?} as a program's first reload and \
         {after_a_no_op:?} as its second",
    );
    let ReuseTally { kept, bound } = first;
    assert!(
        kept * 2 > bound,
        "editing one of two independent loops should leave most of the program \
         in place, got {kept}/{bound}",
    );
}

/// The control port answers `/diff` itself, at the phase the request names, and
/// rejects a phase it does not offer.
///
/// Every other case here calls `LiveProgram::diff_against` directly (through
/// `OneFile::diff_text`), so this is what covers the wire: both ways of carrying
/// the source, the leading `phase=`, and the main loop servicing a `Diff`
/// between ticks.
#[rstest::rstest]
fn the_control_port_answers_a_diff_request() {
    let v1 = stdin_writer(r#""> " + line"#);
    let v2 = stdin_writer(r#"">> " + line"#);

    let launched = launch_under_control(&v1);
    let control = launched.control;

    // The source is the body here, which is how a client sends a file. A space in
    // a request line would end the target, so the query form has to be encoded.
    let post = |query: &str, body: &str| {
        raw_http(
            control,
            &format!(
                "POST /diff{query} HTTP/1.1\r\nHost: 127.0.0.1:{control}\r\n\
                 Content-Length: {}\r\nConnection: close\r\n\r\n{body}",
                body.len()
            ),
        )
    };

    let same = post("", &v1);
    assert!(
        same.contains("no difference"),
        "the running source does not differ from itself: {same}"
    );

    let edited = post("?phase=inferred&", &v2);
    assert!(
        edited.contains("divergence"),
        "an edit is a divergence at the phase asked for: {edited}"
    );

    let bad = raw_http_response(
        control,
        &format!(
            "POST /diff?phase=nonsense& HTTP/1.1\r\nHost: 127.0.0.1:{control}\r\n\
             Content-Length: {}\r\nConnection: close\r\n\r\n{v1}",
            v1.len()
        ),
    );
    assert!(
        bad.starts_with("HTTP/1.1 400"),
        "an unoffered phase is a rejection, not a default: {bad}"
    );
    assert!(
        bad.contains("channelized"),
        "and the reply names the offered set: {bad}"
    );

    // The query form, which is what `percent_decode` and `split_phase_param` are
    // for. Every non-alphanumeric byte is escaped, a space included: the query is
    // percent-encoded rather than form-encoded, so `+` stands for itself — see
    // `percent_decode`.
    let encoded: String = v1
        .trim_end()
        .bytes()
        .map(|b| match b {
            b if b.is_ascii_alphanumeric() => (b as char).to_string(),
            b => format!("%{b:02X}"),
        })
        .collect();
    let query_form = raw_http(
        control,
        &format!(
            "GET /diff?{encoded} HTTP/1.1\r\nHost: 127.0.0.1:{control}\r\n\
             Connection: close\r\n\r\n"
        ),
    );
    assert!(
        query_form.contains("no difference"),
        "the same source through the query string reads the same: {query_form}"
    );
}

/// A web page cannot reload the program: the cross-site `POST` a page can send
/// without a preflight carries `Origin`, and the control port refuses it.
#[test]
fn the_control_port_refuses_a_request_from_a_web_page() {
    let v1 = stdin_writer(r#""> " + line"#);
    let v2 = stdin_writer(r#"">> " + line"#);

    let launched = launch_under_control(&v1);
    let control = launched.control;
    let reload = |headers: &str| {
        raw_http_response(
            control,
            &format!(
                "POST /reload HTTP/1.1\r\nHost: 127.0.0.1:{control}\r\n{headers}\
                 Content-Type: text/plain\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{v2}",
                v2.len()
            ),
        )
    };

    let from_a_page = reload("Origin: http://example.com\r\nSec-Fetch-Site: cross-site\r\n");
    assert!(from_a_page.starts_with("HTTP/1.1 403"), "{from_a_page}");
    let info = raw_http(
        control,
        &format!(
            "GET /branch/main/info HTTP/1.1\r\nHost: 127.0.0.1:{control}\r\n\
             Connection: close\r\n\r\n"
        ),
    );
    assert!(info.contains("> \""), "main still runs v1: {info}");
    assert!(!info.contains(">> \""), "main still runs v1: {info}");

    let from_curl = reload("");
    assert!(from_curl.starts_with("HTTP/1.1 200"), "{from_curl}");
}

/// A finished program takes no control request, and says so rather than
/// hanging: under `--inspect` the binary goes on serving after the driver loop
/// has ended, and the control port with it.
#[test]
fn a_finished_program_answers_a_control_request_with_409() {
    let launched = launch_under_control_with(
        FINITE_STDOUT,
        &[format!("--inspect={}", reserve_test_port())],
    );
    let response = launched.wait_until_finished(Duration::from_secs(30));
    assert!(response.starts_with("HTTP/1.1 409"), "{response}");
    assert!(response.contains("finished"), "{response}");
}

/// A stdout program can reload while it reads stdin.
///
/// Its source is `stdin`, which is unbounded, so the program keeps running and
/// the binary's own driver loop services the control port between pulls. The
/// line written before the swap is answered by the old version and the one after
/// by the new.
#[rstest::rstest]
fn a_stdout_program_over_stdin_reloads() {
    let (reply, out) = stdin_across_reload(
        &stdin_writer(r#""> " + line"#),
        &stdin_writer(r#"">> " + line"#),
        "one",
        "two",
    );
    assert!(
        reply.contains("reloaded"),
        "the reload should be accepted: {reply}"
    );
    assert!(
        out.contains("> one\n"),
        "the first line predates the swap: {out}"
    );
    assert!(
        out.contains(">> two\n"),
        "the second line follows it: {out}"
    );
    assert!(
        !out.contains(">> one\n"),
        "the swap must not reprocess the line the old version answered: {out}"
    );
}

#[test]
fn a_stdout_program_cannot_reload_to_a_trailing_expression() {
    let (reply, out) = stdin_across_reload(&stdin_writer(r#""> " + line"#), "42\n", "one", "two");
    assert!(reply.contains("causes nothing"), "{reply}");
    crate::it::cli::assert_stdout_lines(out.as_bytes(), &["> one", "> two"]);
}

/// A pure element-wise transformation splits exactly at the swap: every element
/// is emitted once, by the version that was running when it arrived.
///
/// Eight lines with the swap after the fourth. Nothing here holds state, so what
/// is being checked is the seam itself — that the stream is neither replayed
/// through the new version nor has elements dropped at the handover. A row on standard output
/// has left the program, so the reload leaves the rows written before it as they are: no
/// version rewrites, repeats or withdraws one.
#[rstest::rstest]
fn an_element_wise_transformation_splits_exactly_at_the_swap() {
    let (reply, out) = stdin_across_reload(
        &stdin_writer(r#""A" + line"#),
        &stdin_writer(r#""B" + line"#),
        "L1\nL2\nL3\nL4",
        "L5\nL6\nL7\nL8",
    );
    assert!(
        reply.contains("reloaded"),
        "the reload should be accepted: {reply}"
    );
    crate::it::cli::assert_stdout_lines(
        out.as_bytes(),
        &["AL1", "AL2", "AL3", "AL4", "BL5", "BL6", "BL7", "BL8"],
    );
}

/// A stdout program's accumulator carries across the swap, and each
/// half of the stream is counted by the rule in force when it arrived.
///
/// Four lines, the rule changing from `+1` to `+2` after the second: the value
/// at EOF is `6`, not `4` (the old rule throughout) and not `8` (the new one
/// applied retroactively). Reading the accumulator after the loop waits for EOF.
#[rstest::rstest]
fn a_stdout_accumulator_carries_across_the_swap() {
    let (reply, out) = stdin_across_reload(
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            n := 0
            for line in stdin::lines():
                n := n + 1
            stdout::writeln(string::from_int(n))
        "#},
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            n := 0
            for line in stdin::lines():
                n := n + 2
            stdout::writeln(string::from_int(n))
        "#},
        "a\nb",
        "c\nd",
    );
    assert!(
        reply.contains("reloaded"),
        "the reload should be accepted: {reply}"
    );
    assert_eq!(out, "6\n");
}

/// An accumulator over a **product** carries across the swap. The loop's positions are
/// records, one field per factor, ordered field by field, so the swap resumes above a record
/// position.
///
/// Each line pairs with both of `[1, 2]`. Two lines before the swap count four positions at
/// `+1`, and two after count four at `+2`: `4 + 8`.
#[rstest::rstest]
fn an_accumulator_over_a_product_carries_across_the_swap() {
    let (reply, out) = stdin_across_reload(
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            n := 0
            for pair in [(line, k) for line in stdin::lines() for k in [1, 2]]:
                n := n + 1
            stdout::writeln(string::from_int(n))
        "#},
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            n := 0
            for pair in [(line, k) for line in stdin::lines() for k in [1, 2]]:
                n := n + 2
            stdout::writeln(string::from_int(n))
        "#},
        "a\nb",
        "c\nd",
    );
    assert!(
        reply.contains("reloaded"),
        "the reload should be accepted: {reply}"
    );
    assert_eq!(out, "12\n");
}

/// A stdout program reports its accumulator live when it feeds one out,
/// and the feed shows the swap taking effect mid-stream.
///
/// `out << n` per line makes each step observable rather than only the value at
/// EOF, so the sequence `1, 2, 4, 6` is the accumulator itself: two steps of `+1`,
/// then the swap, then two of `+2` continuing from `2` rather than restarting.
#[rstest::rstest]
fn a_fed_accumulator_is_observable_across_the_swap() {
    let (reply, out) = stdin_across_reload(
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            out: Feed(_)
            n := 0
            for line in stdin::lines():
                n := n + 1
                out << n
            for value in out:
                stdout::writeln(string::from_int(value))
        "#},
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            out: Feed(_)
            n := 0
            for line in stdin::lines():
                n := n + 2
                out << n
            for value in out:
                stdout::writeln(string::from_int(value))
        "#},
        "a\nb",
        "c\nd",
    );
    assert!(
        reply.contains("reloaded"),
        "the reload should be accepted: {reply}"
    );
    crate::it::cli::assert_stdout_lines(out.as_bytes(), &["1", "2", "4", "6"]);
}

/// A channel fed from several sites keeps its sites' tags when a version adds a site in
/// another definition, so the arms it already had carry across the swap under the tags they had
/// (`src/ccl/design/sites.md`, "Stability").
#[test]
fn a_site_added_elsewhere_keeps_a_channels_tags() {
    use cambra::interpreter::{BaseType, ColumnValue, Tile};

    let v1 = indoc! {r#"
        out: Feed(_)
        n := 0
        for line in source1():
            n := n + 1
            out << n
            out << n * 10
        out
        "#};
    let v2 = indoc! {r#"
        out: Feed(_)
        def note(x, out: Feed(_)):
            out << x
        n := 0
        for line in source1():
            n := n + 1
            out << n
            out << n * 10
            note(n * 100, &out)
        out
        "#};
    let rows = [Value::int(0), Value::int(0), Value::int(0)];
    let mut ctx = GlobalContext::default();
    let source = source_prefix(&mut ctx, &rows, 2, BaseType::Int);
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    let tagged = |tile: Tile| {
        let Tile::DataFunction {
            domain, codomain, ..
        } = tile
        else {
            panic!("expected a collection, got {tile:?}");
        };
        let Tile::Scalar(ColumnValue::Ints(values)) = *codomain else {
            panic!("expected Int contributions, got {codomain:?}");
        };
        let mut entries: Vec<_> = values
            .as_small()
            .expect("small Int contributions")
            .iter()
            .copied()
            .enumerate()
            .map(|(i, value)| {
                let Value::Union { tag, .. } = domain.index_at(i) else {
                    panic!("expected a channel tag");
                };
                (tag.to_string(), value)
            })
            .collect();
        entries.sort();
        entries
    };
    assert_eq!(
        tagged(crate::it::serving::run_branch_to_idle(
            &mut live,
            MAIN_BRANCH
        )),
        [
            ("out<<".to_owned(), 1),
            ("out<<".to_owned(), 2),
            ("out<<#1".to_owned(), 10),
            ("out<<#1".to_owned(), 20)
        ],
    );
    live.reload_text(&mut ctx, MAIN_BRANCH, v2)
        .expect("v2 replaces v1");
    finish_source(&source, &rows, 2);
    assert_eq!(
        tagged(crate::it::serving::run_branch_to_idle(
            &mut live,
            MAIN_BRANCH
        )),
        [
            ("note()/note.out<<".to_owned(), 300),
            ("out<<".to_owned(), 3),
            ("out<<#1".to_owned(), 30)
        ],
    );
}

/// The state guard covers a `stdin`-sourced loop, not just an HTTP one.
///
/// Nothing about the guard is HTTP-specific: it reads the variables a version
/// declares off its planned tree, and `stdin` declares them the same way.
/// The value never reaches the program's output (a scalar read of an
/// accumulator over an unbounded source never finalizes), which is exactly why
/// the guard has to catch the change rather than leaving it to be noticed.
#[rstest::rstest]
fn the_state_guard_covers_a_stdin_sourced_loop() {
    let (reply, _) = stdin_across_reload(
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            n := ""
            for line in stdin::lines():
                n := n + line
            stdout::writeln(n)
        "#},
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            n := 0
            for line in stdin::lines():
                n := n + 1
            stdout::writeln(string::from_int(n))
        "#},
        "a",
        "b",
    );
    assert!(
        reply.contains("`n` is now Int"),
        "the rejection should name the stdin loop's variable and its new type: {reply}"
    );
}

/// A variable holding a nominal value does not carry over a reload yet. A renamed type has
/// the representation of the old one, so comparing extents would let the value through
/// where the spec refuses it (`docs/chl-spec.md`, "Reloading a nominal type").
#[rstest::rstest]
fn a_reload_refuses_a_variable_of_a_nominal_type() {
    let (reply, _) = stdin_across_reload(
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            type Price = Int

            n: Mut(Price) := Price::new(0)
            for line in stdin::lines():
                n := Price::new(1)
            stdout::writeln(string::from_int(n.extract()))
        "#},
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            type Cost = Int

            n: Mut(Cost) := Cost::new(0)
            for line in stdin::lines():
                n := Cost::new(1)
            stdout::writeln(string::from_int(n.extract()))
        "#},
        "a",
        "b",
    );
    assert!(
        reply.contains("`n` holds a value of a nominal type"),
        "the rejection should name the variable holding a nominal value: {reply}"
    );
}

/// The refusal reads the running program's type too: a structural variant with the
/// representation of the nominal type it replaces does not take the value over.
#[rstest::rstest]
fn a_reload_refuses_a_nominal_value_retyped_to_its_representation() {
    let (reply, _) = stdin_across_reload(
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            type Price = Int

            n: Mut(Price) := Price::new(0)
            for line in stdin::lines():
                n := Price::new(1)
            stdout::writeln(string::from_int(n.extract()))
        "#},
        indoc! {r#"
            import std::io::stdin
            import std::io::stdout
            import std::string
            n: Mut({`new{Int}}) := `new(0)
            for line in stdin::lines():
                n := `new(1)
            match n:
                case `new(value):
                    stdout::writeln(string::from_int(value))
        "#},
        "a",
        "b",
    );
    assert!(
        reply.contains("`n` holds a value of a nominal type"),
        "the rejection should name the variable the running program holds at a nominal type: \
         {reply}"
    );
}

/// A version may add an endpoint, and serves it as soon as the swap completes.
///
/// The endpoint set is not frozen: a route the registry already holds is bound
/// and one it does not is opened, in a replacement exactly as in a first
/// version. The endpoints that were already there keep working, state included.
#[test]
fn a_reload_may_add_an_endpoint() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    let before = exchange(&mut live, move || vec![http_post(port, "/sign", "alice")]);
    assert_eq!(before, vec!["alice\n"]);

    live.reload_text(&mut ctx, MAIN_BRANCH, &source("guestbook-adds-route", port))
        .expect("adding an endpoint is allowed");

    let after = exchange(&mut live, move || {
        vec![
            // The added route serves.
            http_get(port, "/added"),
            // The endpoints that were already there are unaffected, state and all.
            http_get(port, "/peek"),
            http_post(port, "/sign", "bob"),
        ]
    });
    assert_eq!(after, vec!["added\n", "peek\n", "alice\nbob\n"]);
}

/// A route the program stops serving can be served again.
///
/// The regression this pins: a source handle outlived the version that opened it
/// and nothing removed one, so re-opening the address minted a second source
/// under the same id and `SourceRegistry::add_source_handle` refused to register it
/// beside the stale one — a panic inside the second reload, after the running
/// program had already been torn down.
#[test]
fn a_route_a_version_retired_can_be_served_again() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));
    assert_eq!(
        exchange(&mut live, move || vec![http_get(port, "/peek")]),
        vec!["peek\n"],
    );

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("guestbook-drops-route", port),
    )
    .expect("dropping a route is allowed");
    live.reload_text(&mut ctx, MAIN_BRANCH, &source("guestbook", port))
        .expect("re-adding the route it dropped is allowed");

    assert_eq!(
        exchange(&mut live, move || vec![http_get(port, "/peek")]),
        vec!["peek\n"],
        "the re-added route serves again",
    );
}

/// A program that moves to another port can move back.
///
/// Same cause as `a_route_a_version_retired_can_be_served_again`, on the shape
/// the PR advertises: `moving_a_program_to_another_port_keeps_its_state` covers
/// the move out, and moving back re-opens an address the registry had retired.
#[test]
fn a_program_can_move_back_to_the_port_it_left() {
    let first = reserve_test_port();
    let second = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", first));
    assert_eq!(
        exchange(&mut live, move || vec![http_post(first, "/sign", "alice")]),
        vec!["alice\n"],
    );

    live.reload_text(&mut ctx, MAIN_BRANCH, &source("guestbook", second))
        .expect("moving to another port is allowed");
    crate::it::serving::dispatch_until_idle(&mut live);
    assert_port_released(first);

    live.reload_text(&mut ctx, MAIN_BRANCH, &source("guestbook", first))
        .expect("moving back is allowed");
    assert_eq!(
        exchange(&mut live, move || vec![http_post(first, "/sign", "bob")]),
        vec!["alice\nbob\n"],
        "back on the first port, with the entries it had",
    );
}

/// A version that stops serving a route retires it, so the address answers 404.
///
/// The listener and its routing-table entry belong to the source/sink registry
/// and outlive the version that opened them, so a version that stops binding a
/// route has to say so. Left registered, the route keeps matching requests and
/// buffering them for a reader that no longer exists, and the client waits on a
/// reply nobody will compute — this test hangs rather than fails if that
/// regresses, because the request never comes back at all.
#[test]
fn a_version_that_stops_serving_a_route_retires_it() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    let before = exchange(&mut live, move || vec![http_get(port, "/peek")]);
    assert_eq!(before, vec!["peek\n"]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("guestbook-drops-route", port),
    )
    .expect("dropping a stateless route is allowed");

    let after = exchange(&mut live, move || {
        vec![
            // Retired: the dispatcher answers rather than buffering.
            http_get(port, "/peek"),
            // The route that stayed is unaffected.
            http_post(port, "/sign", "alice"),
        ]
    });
    assert_eq!(after, vec!["Not Found", "alice\n"]);
}

/// A version that declares a held variable at a different type is rejected, and
/// the running program keeps serving.
///
/// The value cannot be the seed of a store built for another shape. Left to
/// proceed, the store is constructed around a constant of the wrong extent and
/// the process dies on the next pull (`Scalar(Strings([..])) vs Scalar(Int)`),
/// taking every endpoint with it — the reload is not recoverable at that point,
/// so it has to be refused before the swap.
#[test]
fn a_reload_may_not_change_the_type_of_held_state() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    let before = exchange(&mut live, move || vec![http_post(port, "/sign", "alice")]);
    assert_eq!(before, vec!["alice\n"]);

    let errors = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("guestbook-retypes-state", port),
        )
        .err()
        .expect("`entries` holds a String; the new version declares it an Int");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("`entries`") && rendered.contains("Int") && rendered.contains("String"),
        "the rejection should name the variable and both types: {rendered}",
    );

    let still_serving = exchange(&mut live, move || vec![http_post(port, "/sign", "bob")]);
    assert_eq!(still_serving, vec!["alice\nbob\n"], "state intact");
}

/// A route that a refused version adds on a port the program already serves answers 404.
///
/// The compile that precedes installing a version binds the ports it adds and registers no route.
/// A route it registered would stay in the live listener's routing table after the refusal, with
/// its channel's receiver dropped along with that compile. The dispatcher would then hand each
/// request for the address to that channel, and tiny_http answers the dropped request with an empty
/// 500.
#[test]
fn a_refused_version_leaves_the_route_it_adds_unserved() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    let before = exchange(&mut live, move || vec![http_post(port, "/sign", "alice")]);
    assert_eq!(before, vec!["alice\n"]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("guestbook-retypes-state-adds-route", port),
    )
    .err()
    .expect("`entries` holds a String; the new version declares it an Int");

    let after = exchange(&mut live, move || {
        vec![http_get(port, "/added"), http_post(port, "/sign", "bob")]
    });
    assert_eq!(
        after,
        vec!["Not Found", "alice\nbob\n"],
        "the refused version's route is not served, and the running version is intact",
    );
}

/// A port that a refused version adds is released.
///
/// The compile that precedes installing a version binds the port and registers no route on it, so
/// the refusal's `release_unrouted_ports` finds no route there and drops the listener.
#[test]
fn a_port_a_refused_version_adds_is_released() {
    let port = reserve_test_port();
    let added = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    let adds_a_port = source("guestbook-retypes-state", port).replace(
        "for entry in sign_reqs:",
        indoc! {r#"
            run std::http::serve(port="{PORT}", method="GET", path="/other") as http_other_resps
            http_other_resps_replies: Feed(http_api::Response)
            other_reqs = [request.body() for request in http_other_resps::requests]

            for req in other_reqs:
                http_other_resps_replies << http_api::ok_text("other\n")

            http_other_resps::respond(http_other_resps_replies)
            for entry in sign_reqs:
        "#}
        .replace("{PORT}", &added.to_string())
        .trim_end(),
    );
    let error = live
        .reload_text(&mut ctx, MAIN_BRANCH, &adds_a_port)
        .err()
        .expect("`entries` holds a String; the new version declares it an Int");
    assert!(format!("{error:?}").contains("entries"), "{error:?}");

    assert_port_released(added);
    assert_eq!(
        exchange(&mut live, move || vec![http_get(port, "/peek")]),
        vec!["peek\n"],
        "the running program is still serving",
    );
}

/// A version that spells its port differently keeps the routes it serves and what they hold.
///
/// A route is keyed by its port as a number, so `"0…"` names the route the running version serves
/// and the reload inherits it rather than registering a second route at its address.
#[test]
fn a_version_that_respells_its_port_keeps_its_routes() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    let before = exchange(&mut live, move || vec![http_post(port, "/sign", "alice")]);
    assert_eq!(before, vec!["alice\n"]);

    let respelled =
        source("guestbook", port).replace(&format!("\"{port}\""), &format!("\"0{port}\""));
    assert_ne!(
        respelled,
        source("guestbook", port),
        "the fixture names its port"
    );
    live.reload_text(&mut ctx, MAIN_BRANCH, &respelled)
        .expect("`0…` names the port the running version serves");

    let after = exchange(&mut live, move || vec![http_post(port, "/sign", "bob")]);
    assert_eq!(after, vec!["alice\nbob\n"]);
}

// ── `@LoadFrom(x)`: seeding a variable from the value the predecessor held ───

/// A version that retires a variable and seeds a new one from the value it held
/// is accepted, and the new variable starts at that value.
///
/// The migration is the declaration. Nothing else in the version says a value
/// moved, and the variable the value came from is gone by the time the swap
/// completes.
#[test]
fn a_retired_variable_seeds_its_replacement() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("latest-write", port));

    let before = exchange(&mut live, move || {
        vec![http_post(port, "/set", "bob"), http_get(port, "/get")]
    });
    assert_eq!(before, vec!["ok\n", "bob"]);

    let report = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("latest-write-migrated", port),
        )
        .expect("retiring `latest` is accepted where a `@LoadFrom` reads it");
    // The seed summarizes the position the retired variable folded, so the store
    // resumes above it. Answered from variable identity alone, `marked` reads as
    // fresh and the report claims a position that was never lost.
    assert!(
        report.unreadable.is_empty(),
        "a store seeded from a load continues, so it begins at no input it cannot read: {:?}",
        report.unreadable,
    );

    let after = exchange(&mut live, move || vec![http_get(port, "/get")]);
    assert_eq!(
        after,
        vec!["bob!"],
        "the new variable starts at the retired one's value, migrated",
    );
}

/// Declaring a variable and carrying it are independent: a version may do both,
/// keeping the old variable live while seeding a new one from it.
///
/// The two share a commit store — one transaction reads both, so they
/// fall in one causal group — which is the shape where a `@LoadFrom` reads a key
/// of the very store its own key is seeded into.
#[test]
fn a_loaded_variable_may_stay_declared() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("latest-write", port));

    let before = exchange(&mut live, move || {
        vec![http_post(port, "/set", "bob"), http_get(port, "/get")]
    });
    assert_eq!(before, vec!["ok\n", "bob"]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("latest-write-migrated-beside", port),
    )
    .expect("keeping a variable and seeding another from it is one version");

    let after = exchange(&mut live, move || vec![http_get(port, "/get")]);
    assert_eq!(
        after,
        vec!["bob/bob!"],
        "`latest` resumes where it was and `marked` starts from the same value",
    );
}

/// A migrating version is not a version that can be reloaded onto itself.
///
/// `@LoadFrom` is transitional: it reads a variable the predecessor holds, and
/// the version that performs the migration retires that variable, so the version
/// after it holds nothing of that name. Recompiling the same source is
/// consequently refused — the migration comes out in the next version, which is
/// the cleanup the author owes anyway.
///
/// The running program keeps serving, as at every other refusal.
#[test]
fn a_migrating_version_does_not_reload_onto_itself() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("latest-write", port));

    exchange(&mut live, move || vec![http_post(port, "/set", "bob")]);
    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("latest-write-migrated", port),
    )
    .expect("the migration");

    let errors = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("latest-write-migrated", port),
        )
        .err()
        .expect("`latest` is gone, so there is nothing left for `@LoadFrom` to read");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("`@LoadFrom(latest)`"),
        "the rejection should name the variable the source loads from: {rendered}",
    );

    let after = exchange(&mut live, move || vec![http_get(port, "/get")]);
    assert_eq!(
        after,
        vec!["bob!"],
        "the refusal leaves the migrated version serving, with the value it seeded",
    );
}

/// `@LoadFrom(x)` for a variable no running program holds is refused, and the
/// running program keeps serving.
#[test]
fn a_reload_may_not_load_a_variable_nothing_holds() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("latest-write", port));

    exchange(&mut live, move || vec![http_post(port, "/set", "bob")]);

    let errors = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("latest-write-loads-a-stranger", port),
        )
        .err()
        .expect("`nonesuch` is a variable no version ever declared");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("`@LoadFrom(nonesuch)`") && rendered.contains("does not hold"),
        "the rejection should name the variable: {rendered}",
    );

    let still_serving = exchange(&mut live, move || vec![http_get(port, "/get")]);
    assert_eq!(still_serving, vec!["bob"], "state intact");
}

/// Reading a loaded value at a type the running program does not hold it at is
/// refused, by the comparison a declaration gets.
#[test]
fn a_reload_may_not_load_a_variable_at_another_type() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("latest-write", port));

    exchange(&mut live, move || vec![http_post(port, "/set", "bob")]);

    let errors = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("latest-write-migrated-retyped", port),
        )
        .err()
        .expect("`latest` holds a String; the new version reads it as an Int");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("`@LoadFrom` reads `latest`")
            && rendered.contains("Int")
            && rendered.contains("String"),
        "the rejection should name the site and both types: {rendered}",
    );

    let still_serving = exchange(&mut live, move || vec![http_get(port, "/get")]);
    assert_eq!(still_serving, vec!["bob"], "state intact");
}

/// A record carries whole, and the shape the site is read at is what has to
/// match — not the shape the variable was declared at.
///
/// A record used one field at a time infers a record of that one field, so the
/// expression around a `@LoadFrom` decides what shape is demanded of the
/// predecessor. Stating the shape is what makes a partial use compile.
#[test]
fn a_loaded_record_is_read_at_the_shape_annotated() {
    let base = |port: u16| {
        format!(
            indoc! {r#"
                import std::http as http_api
                run std::http::serve(port="{port}", method="POST", path="/bump") as http_resps
                http_resps_replies: Feed(http_api::Response)
                reqs = [request.body() for request in http_resps::requests]
                n := (tag="x", count=0)
                for r in reqs:
                    n := (tag=n.tag + "!", count=n.count + 1)
                    http_resps_replies << http_api::ok_text(n.tag + "\n")
                http_resps::respond(http_resps_replies)
            "#},
            port = port,
        )
    };
    // Both fields used, so the site infers the whole record.
    let whole = |port: u16| {
        format!(
            indoc! {r#"
                import std::http as http_api
                run std::http::serve(port="{port}", method="POST", path="/bump") as http_resps
                http_resps_replies: Feed(http_api::Response)
                reqs = [request.body() for request in http_resps::requests]
                @LoadFrom(n)
                held <: {{tag: String, count: Int}}
                m := held
                for r in reqs:
                    m := (tag=m.tag + "?", count=m.count + 1)
                    http_resps_replies << http_api::ok_text(m.tag + "\n")
                http_resps::respond(http_resps_replies)
            "#},
            port = port,
        )
    };
    // One field used, and the annotation is what states the rest.
    let one_field = |port: u16| {
        format!(
            indoc! {r#"
                import std::http as http_api
                run std::http::serve(port="{port}", method="POST", path="/bump") as http_resps
                http_resps_replies: Feed(http_api::Response)
                reqs = [request.body() for request in http_resps::requests]
                @LoadFrom(n)
                s: {{tag: String, count: Int}}
                m := s.tag + "?"
                for r in reqs:
                    m := m + "!"
                    http_resps_replies << http_api::ok_text(m + "\n")
                http_resps::respond(http_resps_replies)
            "#},
            port = port,
        )
    };

    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&base(port));
    assert_eq!(
        exchange(&mut live, move || vec![http_post(port, "/bump", "a")]),
        vec!["x!\n"],
    );
    live.reload_text(&mut ctx, MAIN_BRANCH, &whole(port))
        .expect("a record carries whole");
    assert_eq!(
        exchange(&mut live, move || vec![http_post(port, "/bump", "b")]),
        vec!["x!?\n"],
    );

    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&base(port));
    assert_eq!(
        exchange(&mut live, move || vec![http_post(port, "/bump", "a")]),
        vec!["x!\n"],
    );
    live.reload_text(&mut ctx, MAIN_BRANCH, &one_field(port))
        .expect("the annotation states the shape the predecessor holds");
    assert_eq!(
        exchange(&mut live, move || vec![http_post(port, "/bump", "b")]),
        vec!["x!?!\n"],
    );
}

/// The same program without the annotation is refused, naming both shapes.
#[test]
fn a_loaded_record_annotated_at_one_field_is_refused() {
    let base = |port: u16| {
        format!(
            indoc! {r#"
                import std::http as http_api
                run std::http::serve(port="{port}", method="POST", path="/bump") as http_resps
                http_resps_replies: Feed(http_api::Response)
                reqs = [request.body() for request in http_resps::requests]
                n := (tag="x", count=0)
                for r in reqs:
                    n := (tag=n.tag + "!", count=n.count + 1)
                    http_resps_replies << http_api::ok_text(n.tag + "\n")
                http_resps::respond(http_resps_replies)
            "#},
            port = port,
        )
    };
    let one_field = |port: u16| {
        format!(
            indoc! {r#"
                import std::http as http_api
                run std::http::serve(port="{port}", method="POST", path="/bump") as http_resps
                http_resps_replies: Feed(http_api::Response)
                reqs = [request.body() for request in http_resps::requests]
                @LoadFrom(n)
                held <: {{tag: String}}
                m := held.tag + "?"
                for r in reqs:
                    m := m + "!"
                    http_resps_replies << http_api::ok_text(m + "\n")
                http_resps::respond(http_resps_replies)
            "#},
            port = port,
        )
    };

    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&base(port));
    exchange(&mut live, move || vec![http_post(port, "/bump", "a")]);

    let errors = live
        .reload_text(&mut ctx, MAIN_BRANCH, &one_field(port))
        .err()
        .expect("the site infers a one-field record; the program holds two");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("`@LoadFrom` reads `n`")
            && rendered.contains("state the whole of what the running program holds"),
        "the rejection should name the site and the remedy: {rendered}",
    );

    let still_serving = exchange(&mut live, move || vec![http_post(port, "/bump", "b")]);
    assert_eq!(still_serving, vec!["x!!\n"], "state intact");
}

/// A source containing `@LoadFrom(x)` cannot be started from nothing: it is an
/// upgrade of a specific predecessor, and a first compilation has none.
#[test]
fn a_version_loading_state_is_not_a_cold_start() {
    let port = reserve_test_port();
    let mut ctx = GlobalContext::default();

    let errors = LiveProgram::start_text(&mut ctx, &source("latest-write-migrated", port))
        .err()
        .expect("there is no previous version to read `latest` from");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("`@LoadFrom(latest)`")
            && rendered.contains("cannot be started from nothing"),
        "the rejection should say what is missing: {rendered}",
    );
}

/// An induction accumulator carries the same way a root cell does,
/// and the value reaches the arithmetic that migrates it.
///
/// Built here rather than named because it has no `{PORT}` to substitute: the
/// program's value is its accumulator, pulled to terminal.
///
/// The regression this pins: before `@LoadFrom`, a new variable's initialiser
/// naming the old one bound the plain `let` the declaration lowers to rather
/// than the value the store held, so the migration silently read the declared
/// init — `2` here rather than `8`.
#[test]
fn an_induction_accumulator_carries_into_its_replacement() {
    let v1 = indoc! {r#"
        n := 2
        for x in [1, 2, 3]:
            n := n + x
        n
    "#};
    let v2 = indoc! {r#"
        @LoadFrom(n)
        held: Int
        m := held * 10000
        for x in [1, 2, 3]:
            m := m + x
        m
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 8);

    live.reload_text(&mut ctx, MAIN_BRANCH, v2)
        .expect("retiring `n` is accepted where a `@LoadFrom` reads it");

    // `80000`, and nothing more: the seed summarizes every position of `[1, 2, 3]`,
    // so `m`'s drive resumes above them rather than folding them a second time.
    assert_eq!(drive_main_int(&mut ctx, &mut live), 80000);
}

/// A `Map`-valued variable carries whole, and the version that takes it over
/// writes on top of what it held.
///
/// The value a store hands on is a `Value`, and the extent comes from what
/// inference concluded for the site, so a collection is not a case of its own —
/// this pins that rather than leaving it to the scalar and record cases to
/// imply. It is also the shape a unit change on persisted state has: one keyed
/// collection, retired into another.
#[test]
fn a_map_valued_variable_carries_whole() {
    let v1 = indoc! {r#"
        qty: Cell(Map(String, Int)) := box(map([("btc", 2), ("eth", 1)]))
        for r in [1]:
            with begin():
                qty["sol"] := 5
        await_final(qty)
    "#};
    let v2 = indoc! {r#"
        @LoadFrom(qty)
        held: Map(String, Int)
        qty_units: Cell(Map(String, Int)) := held
        for r in [1]:
            with begin():
                qty_units["sol"] := 9
        await_final(qty_units)
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(
        drive_main_map(&mut ctx, &mut live),
        vec![
            ("btc".to_string(), 2),
            ("eth".to_string(), 1),
            ("sol".to_string(), 5),
        ],
    );

    live.reload_text(&mut ctx, MAIN_BRANCH, v2)
        .expect("retiring a keyed collection is accepted where a `@LoadFrom` reads it");

    // The collection carries whole, `sol` included. The writer does not fire
    // again: its one position of `[1]` is committed into the value that was
    // loaded, and replaying it is what a store resuming above its input avoids.
    assert_eq!(
        drive_main_map(&mut ctx, &mut live),
        vec![
            ("btc".to_string(), 2),
            ("eth".to_string(), 1),
            ("sol".to_string(), 5),
        ],
    );
}

/// The migration of [`a_loaded_collection_is_transformed_into_its_replacement`]: `qty`'s units
/// times 10^4, with a writer adding a key `qty` never held.
const SCALED_QTY: &str = indoc! {r#"
    @LoadFrom(qty)
    held <: Map(String, Int)
    qty_units: Cell(Map(String, Int)) := box([q * 10000 for q in held])
    for c in [1]:
        with begin():
            qty_units["xrp"] := 70000
    await_final(qty_units)
"#};

/// Check what a refused reload of the main branch left. Its version is still 1. Its variables hold
/// `held`, what they held before the refusal. `next`, reloaded onto it and run through the
/// dispatcher, answers `expected`, which each caller picks to differ from what `next` answers from
/// a fresh start, so the answer shows the run read the state the refusal left.
fn refused_reload_left_v1<T: PartialEq + std::fmt::Debug>(
    ctx: &mut GlobalContext,
    live: &mut LiveProgram,
    held: &HashMap<VarPath, Value>,
    next: &str,
    drive: impl FnOnce(&mut GlobalContext, &mut LiveProgram) -> T,
    expected: T,
) {
    assert_eq!(
        live.branches()[0].version,
        1,
        "the refused reload leaves v1 installed"
    );
    assert_eq!(
        live.held_state(MAIN_BRANCH).as_ref(),
        Some(held),
        "the refused reload leaves v1's variables as they were"
    );
    live.reload_text(ctx, MAIN_BRANCH, next)
        .expect("the next version is one the reload takes");
    assert_eq!(
        drive(ctx, live),
        expected,
        "the next version runs on the state the refused reload left"
    );
    assert_eq!(live.branches()[0].version, 2);
}

/// A loaded collection is transformed on its way into the variable that
/// replaces it — the whole of a unit change on persisted state, as a
/// declaration.
///
/// A comprehension over a map binds each value and keeps the domain, so scaling
/// every quantity is a value-only transformation over the loaded collection.
/// Both the seed's keys and the one the retired version wrote survive it.
#[test]
fn a_loaded_collection_is_transformed_into_its_replacement() {
    // Whole units.
    let v1 = indoc! {r#"
        qty: Cell(Map(String, Int)) := box(map([("btc", 2), ("eth", 1)]))
        for c in [1]:
            with begin():
                qty["sol"] := 3
        await_final(qty)
    "#};
    // Units x 10^4, and the arithmetic that reads them moves in the same version.
    let v2 = SCALED_QTY;
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(
        drive_main_map(&mut ctx, &mut live),
        vec![
            ("btc".to_string(), 2),
            ("eth".to_string(), 1),
            ("sol".to_string(), 3),
        ],
    );

    live.reload_text(&mut ctx, MAIN_BRANCH, v2)
        .expect("the migration is a declaration, and the compiler takes it");

    // `xrp` is absent: the writer's one position is committed into the value that
    // was loaded, so it does not fire again. Its key is one the retired version
    // never wrote, which is what makes a replay visible here rather than masked
    // by an overwrite landing on the same value.
    assert_eq!(
        drive_main_map(&mut ctx, &mut live),
        vec![
            ("btc".to_string(), 20000),
            ("eth".to_string(), 10000),
            ("sol".to_string(), 30000),
        ],
        "every quantity the retired version held is scaled, and nothing is replayed",
    );
}

/// A rebuilt collection is a plain collection over the witness the loaded one carries
/// (`docs/chl-spec.md`, "7.4 `box`"), so it does not initialize a variable annotated with a
/// sum until it is boxed, whichever annotation the load has
/// ([`a_loaded_collection_is_transformed_into_its_replacement`] boxes it).
#[test]
fn a_rebuilt_collection_initializes_a_sum_only_boxed() {
    let v1 = indoc! {r#"
        qty: Cell(Map(String, Int)) := box(map([("btc", 2), ("eth", 1)]))
        for c in [1]:
            with begin():
                qty["sol"] := 3
        await_final(qty)
    "#};
    // The identity comprehension, so the rejection cannot be read as a
    // disagreement about the value.
    let v2 = indoc! {r#"
        @LoadFrom(qty)
        held: Map(String, Int)
        qty_units: Cell(Map(String, Int)) := [q for q in held]
        await_final(qty_units)
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    let _ = drive_main_map(&mut ctx, &mut live);

    let errors = live
        .reload_text(&mut ctx, MAIN_BRANCH, v2)
        .err()
        .expect("an unboxed comprehension does not initialize a sum");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("initializer of mutable `qty_units`")
            && rendered.contains("a plain collection reached a sum"),
        "the initializer is refused for the kinds it joins: {rendered}",
    );
}

/// A loaded collection whose values are records is transformed on its way into
/// the variable that replaces it.
///
/// A map's seed reaches the store as a column of values, and a column of records
/// has two representations. A value carried whole arrives boxed; a comprehension
/// over that value builds each field separately and arrives struct-of-arrays.
/// Only the combination reaches the second: a scalar-valued transform has no
/// fields to build separately, and a record-valued carry is not rebuilt.
///
/// The regression this pins: the seed's drain accepted only the boxed form and
/// read the struct-of-arrays one as a seed that had not settled yet, so the
/// reload exhausted its pull bound and panicked.
#[test]
fn a_loaded_record_valued_collection_is_transformed_into_its_replacement() {
    // A quantity and the lot it was booked under.
    let v1 = indoc! {r#"
        qty: Cell(Map(String, {units: Int, lot: Int})) := box(map([("btc", (units=2, lot=7)), ("eth", (units=1, lot=8))]))
        for c in [1]:
            with begin():
                qty["sol"] := (units=3, lot=9)
        await_final(qty)
    "#};
    // Units x 10^4, the lot each was booked under left alone.
    let v2 = indoc! {r#"
        @LoadFrom(qty)
        held <: Map(String, {units: Int, lot: Int})
        qty_units: Cell(Map(String, {units: Int, lot: Int})) := box([(units=q.units * 10000, lot=q.lot) for q in held])
        for c in [1]:
            with begin():
                qty_units["xrp"] := (units=70000, lot=1)
        await_final(qty_units)
    "#};
    // One entry of what `drive_main_record_map` answers, whose fields are in name
    // order.
    let entry = |key: &str, lot: i64, units: i64| {
        (
            key.to_string(),
            vec![("lot".to_string(), lot), ("units".to_string(), units)],
        )
    };
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(
        drive_main_record_map(&mut ctx, &mut live),
        vec![entry("btc", 7, 2), entry("eth", 8, 1), entry("sol", 9, 3)],
    );

    live.reload_text(&mut ctx, MAIN_BRANCH, v2)
        .expect("the migration is a declaration, and the compiler takes it");

    // Every field of every entry the retired version held survives the transform,
    // and `xrp` is absent for the same reason it is in the scalar-valued case: the
    // writer's one position is committed into the value that was loaded.
    assert_eq!(
        drive_main_record_map(&mut ctx, &mut live),
        vec![
            entry("btc", 7, 20000),
            entry("eth", 8, 10000),
            entry("sol", 9, 30000),
        ],
    );
}

/// A collection whose load names nothing is refused like a scalar's, before
/// anything is torn down.
///
/// The refusals are checked against a collection as well as a scalar because
/// `LoadFromAt` compares runtime `Extent`s: a collection's is a function extent,
/// where a scalar's is not, and only a case off a collection reaches that
/// comparison.
#[test]
fn a_collection_load_naming_nothing_is_refused() {
    let v1 = indoc! {r#"
        qty: Cell(Map(String, Int)) := box(map([("btc", 2), ("eth", 1)]))
        for c in [1]:
            with begin():
                qty["sol"] := 3
        await_final(qty)
    "#};
    // `a_loaded_collection_is_transformed_into_its_replacement`'s v2, exactly, but for
    // the spelling the load names.
    let v2 = indoc! {r#"
        @LoadFrom(nonesuch)
        held <: Map(String, Int)
        qty_units: Cell(Map(String, Int)) := box([q * 10000 for q in held])
        await_final(qty_units)
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(
        drive_main_map(&mut ctx, &mut live),
        vec![
            ("btc".to_string(), 2),
            ("eth".to_string(), 1),
            ("sol".to_string(), 3),
        ],
    );

    let held = live.held_state(MAIN_BRANCH).expect("the main branch");
    let rendered = match live.reload_text(&mut ctx, MAIN_BRANCH, v2) {
        Ok(_) => panic!("`nonesuch` is a variable no version ever declared"),
        Err(errors) => format!("{errors:?}"),
    };
    assert!(
        rendered.contains("`@LoadFrom(nonesuch)` has no variable to read"),
        "the refusal names the spelling, got {rendered}",
    );

    refused_reload_left_v1(
        &mut ctx,
        &mut live,
        &held,
        SCALED_QTY,
        drive_main_map,
        vec![
            ("btc".to_string(), 20000),
            ("eth".to_string(), 10000),
            ("sol".to_string(), 30000),
        ],
    );
}

/// A collection read at another codomain is refused under the bounded annotation
/// too — `<:` leaves the domain to be inferred, and weakens no shape check.
///
/// The value carries whole or not at all, so what a migration may change is the
/// units, not the type they are kept in. `held <: Map(String, String)` compiles
/// and its comprehension typechecks; the refusal comes from the extent the running
/// program holds `qty` at, which neither annotation mode reaches.
#[test]
fn a_bounded_annotation_does_not_weaken_a_collections_shape_check() {
    let v1 = indoc! {r#"
        qty: Cell(Map(String, Int)) := box(map([("btc", 2), ("eth", 1)]))
        for c in [1]:
            with begin():
                qty["sol"] := 3
        await_final(qty)
    "#};
    let v2 = indoc! {r#"
        @LoadFrom(qty)
        held <: Map(String, String)
        labels: Cell(Map(String, String)) := box([q + "!" for q in held])
        await_final(labels)
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    let _ = drive_main_map(&mut ctx, &mut live);
    let held = live.held_state(MAIN_BRANCH).expect("the main branch");

    let rendered = match live.reload_text(&mut ctx, MAIN_BRANCH, v2) {
        Ok(_) => panic!("`qty` holds Ints; the new version reads its values as Strings"),
        Err(errors) => format!("{errors:?}"),
    };
    assert!(
        rendered.contains("`@LoadFrom` reads `qty`")
            && rendered.contains("String")
            && rendered.contains("Int"),
        "the refusal names the site and both extents, got {rendered}",
    );

    refused_reload_left_v1(
        &mut ctx,
        &mut live,
        &held,
        SCALED_QTY,
        drive_main_map,
        vec![
            ("btc".to_string(), 20000),
            ("eth".to_string(), 10000),
            ("sol".to_string(), 30000),
        ],
    );
}

/// A load resolves to the top-level variable however many bindings enclose the
/// value on its way to a mutable one.
///
/// A declaration's address is the chain enclosing it and a `@LoadFrom` lowers
/// into the binding it seeds, so the site's own chain already names a binding
/// the source's `n` does not sit under. This puts a further binding between the
/// two, which must not move the address either.
#[test]
fn a_load_resolves_outward_through_the_bindings_around_it() {
    let v1 = indoc! {r#"
        n := 2
        for x in [1, 2, 3]:
            n := n + x
        n
    "#};
    let v2 = indoc! {r#"
        @LoadFrom(n)
        held: Int
        seed = held * 10000
        m := seed
        for x in [1, 2, 3]:
            m := m + x
        m
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 8);

    live.reload_text(&mut ctx, MAIN_BRANCH, v2)
        .expect("neither `held` nor `seed` is a chain segment the address has");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 80000);
}

/// Each version loads from the one before it, three deep.
///
/// A load is transitional per version, not once per program: the version that
/// migrates retires what it loaded and declares something new, which the version
/// after it may load in turn.
#[test]
fn a_load_chains_across_successive_versions() {
    let fold = |decl: &str, name: &str| {
        format!(
            indoc! {r#"
                {decl}
                for k in [1]:
                    with begin():
                        {name} := {name} + 1
                await_final({name})
            "#},
            decl = decl,
            name = name,
        )
    };
    let v1 = fold("a: Cell(Int) := 6", "a");
    let v2 = fold(
        indoc::indoc! {r#"
            @LoadFrom(a)
            held: Int
            b: Cell(Int) := held * 10"#},
        "b",
    );
    let v3 = fold(
        indoc::indoc! {r#"
            @LoadFrom(b)
            held: Int
            c: Cell(Int) := held * 100"#},
        "c",
    );

    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &v1).expect("v1 compiles");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 7);

    live.reload_text(&mut ctx, MAIN_BRANCH, &v2)
        .expect("v2 loads `a`");
    // `a` had folded the one position of `[1]`, and the value `b` loads says so,
    // so `b` resumes above it rather than counting it again.
    assert_eq!(drive_main_int(&mut ctx, &mut live), 70);

    live.reload_text(&mut ctx, MAIN_BRANCH, &v3)
        .expect("v3 loads `b`, which v2 declared and this version retires");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 7000);
}

/// One version may load two variables, and one loaded value may feed a
/// declaration that reads both.
#[test]
fn a_version_may_load_more_than_one_variable() {
    let v1 = indoc! {r#"
        p: Cell(Int) := 0
        q: Cell(Int) := 0
        for c in [1]:
            with begin():
                p := p + 3
                q := q + 5
        await_final(p)
    "#};
    let v2 = indoc! {r#"
        @LoadFrom(p)
        hp: Int
        @LoadFrom(q)
        hq: Int
        r: Cell(Int) := hp * 100 + hq
        for c in [1]:
            with begin():
                r := r + 1
        await_final(r)
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 3);

    live.reload_text(&mut ctx, MAIN_BRANCH, v2)
        .expect("both `p` and `q` are taken over by a load");
    // `3 * 100 + 5`. The one position of `[1]` is in both loaded values, so `r`
    // resumes above it and the writer does not fire again.
    assert_eq!(drive_main_int(&mut ctx, &mut live), 305);
}

/// A version can fail both ways at once, and each direction is reported in its
/// own paragraph.
#[test]
fn both_directions_of_refusal_are_reported_together() {
    let v1 = indoc! {r#"
        a: Cell(Int) := 0
        for c in [1]:
            with begin():
                a := a + 7
        await_final(a)
    "#};
    // Drops `a` (nothing loads it) and loads a name no version declared.
    let v2 = indoc! {r#"
        @LoadFrom(nonesuch)
        held: Int
        b: Cell(Int) := held
        for c in [1]:
            with begin():
                b := b + 1
        await_final(b)
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    drive_main_int(&mut ctx, &mut live);

    let errors = live
        .reload_text(&mut ctx, MAIN_BRANCH, v2)
        .err()
        .expect("`a` is dropped and `nonesuch` is not there to load");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("`a` is no longer declared")
            && rendered.contains("`@LoadFrom(nonesuch)`"),
        "both directions should be named: {rendered}",
    );
}

/// A variable the running program declares but has decided no value for is not a
/// variable a load can take, and saying so is not the same as saying it is gone.
///
/// A store nothing reads is never driven, so it hands on nothing. The version is
/// right about where the value goes, which is why this is neither a drop nor a
/// missing predecessor — and the contrast is the same program with the variable
/// read, where the load is accepted.
#[test]
fn an_undriven_store_has_no_value_to_load() {
    // `x` and `y` are written by the same loop; which one the program's value
    // reads is what decides whether `x`'s store is ever driven.
    let v1 = |read: &str| {
        format!(
            indoc! {r#"
                x: Cell(Int) := 41
                y: Cell(Int) := 0
                for c in [1]:
                    with begin():
                        x := x + 1
                    with begin():
                        y := y + 2
                await_final({read})
            "#},
            read = read,
        )
    };
    // `y` stays declared, so `x` is the only variable in question.
    let v2 = indoc! {r#"
        @LoadFrom(x)
        held: Int
        y: Cell(Int) := 0
        for c in [1]:
            with begin():
                y := y + held
        await_final(y)
    "#};

    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &v1("y")).expect("v1 compiles");
    drive_main_int(&mut ctx, &mut live);
    let errors = live
        .reload_text(&mut ctx, MAIN_BRANCH, v2)
        .err()
        .expect("nothing read `x`, so its store decided no value");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("`x` is declared but has decided no value")
            && !rendered.contains("`x` is no longer declared"),
        "the refusal should say the value is missing, not the variable: {rendered}",
    );

    // The same program, with `x` read: its store is driven, and the load takes it.
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &v1("x")).expect("v1 compiles");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 42);
    live.reload_text(&mut ctx, MAIN_BRANCH, v2)
        .expect("a driven store hands its value on");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 42);
}

/// A load inside a stateful function reaches the variable that function's own
/// instantiation declares.
///
/// This is the address the scope exists for. `count_by`'s body is reached by the
/// call in `a`'s definition, so the variable it declares is `` `a`.`count_by()`.`total` ``
/// and the load stands in the same scope. The search runs outward from the load's own
/// scope, which leaves out the binding the load seeds, and stops at the instantiation's.
#[test]
fn a_load_inside_an_instantiation_reaches_its_own_variable() {
    let v1 = indoc! {r#"
        def count_by(items, step) => Int:
            total := 0
            for x in items:
                total := total + step
            total

        a = count_by([1, 2], 3)
        a
    "#};
    let v2 = indoc! {r#"
        def count_by(items, step) => Int:
            @LoadFrom(total)
            held: Int
            scaled := held * 10
            for x in items:
                scaled := scaled + step
            scaled

        a = count_by([1, 2], 3)
        a
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 6);

    live.reload_text(&mut ctx, MAIN_BRANCH, v2)
        .expect("the load resolves outward to the variable of its own instantiation");
    // The loaded 6 scaled by ten. `[1, 2]` is not folded again: the value
    // loaded already summarizes both its positions.
    assert_eq!(drive_main_int(&mut ctx, &mut live), 60);
}

/// The same variable is not reachable from the top level, because no source can
/// name it there.
///
/// A variable inside an instantiation is addressed under the binding the call
/// was assigned to. The outward search starts at the site's own chain and widens,
/// so a top-level load never descends into one — and the version is refused for
/// dropping the variable, which is what it does.
#[test]
fn a_top_level_load_does_not_reach_inside_an_instantiation() {
    let v1 = indoc! {r#"
        def count_by(items, step) => Int:
            total := 0
            for x in items:
                total := total + step
            total

        a = count_by([1, 2], 3)
        a
    "#};
    let v2 = indoc! {r#"
        @LoadFrom(total)
        held: Int
        held
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 6);

    let errors = live
        .reload_text(&mut ctx, MAIN_BRANCH, v2)
        .err()
        .expect("`total` at the top level names nothing the program holds");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("`a`.`count_by()`.`total` is no longer declared"),
        "the refusal should name the address the variable actually has: {rendered}",
    );
}

/// The binding a load seeds is not an address, so a variable of the loaded
/// spelling inside an instantiation stays unreachable even when the two are
/// spelled alike.
///
/// A `@LoadFrom` lowers into the binding it seeds, which puts that binding's name
/// on the site's own chain. Searching outward from the whole chain would make the
/// innermost candidate `` `held`.`count_by()`.`qty` `` — the variable inside `held`'s
/// instantiation, which is exactly the address
/// [`a_top_level_load_does_not_reach_inside_an_instantiation`] says no source can
/// name. Nothing is ever declared under a load's binding, its definition being
/// the leaf and nothing else, so the chain does not carry it.
#[test]
fn a_load_is_not_addressed_under_the_binding_it_seeds() {
    let v1 = indoc! {r#"
        def count_by(items, step) => Int:
            qty := 0
            for x in items:
                qty := qty + step
            qty

        held = count_by([1, 2], 3)
        held
    "#};
    // `qty` at the top level names nothing, and the target's spelling matching
    // the binding the instantiation's `qty` lives under must not change that.
    let v2 = indoc! {r#"
        @LoadFrom(qty)
        held: Int
        held
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 6);

    let errors = live
        .reload_text(&mut ctx, MAIN_BRANCH, v2)
        .err()
        .expect("`qty` at the top level names nothing the program holds");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("`@LoadFrom(qty)` has no variable to read")
            && rendered.contains("`held`.`count_by()`.`qty` is no longer declared"),
        "the load should reach nothing, and the variable it did not take should be \
         reported dropped: {rendered}",
    );
}

/// A load does not make its loop re-read what the loaded value already counted,
/// at any cut the fold admits.
///
/// The value a load carries summarizes the positions the retired version folded
/// into the variable it came from, so the store built around it continues a
/// recurrence rather than beginning one — whatever the identity of the variable
/// it seeds. Sweeping the cut pins that at every prefix rather than at one.
///
/// The regression this pins: `continues` asked whether the *variable* carries a
/// value, which a load's target never does, so the drive was rebuilt from zero
/// and every position the seed summarized was folded a second time. The total was
/// wrong and nothing said so.
///
/// The second sweep is the contrast that keeps the first honest: over a
/// *different* collection there is no correspondent to resume, so the new
/// collection is folded whole on top of the loaded value, which is what the
/// sequence its positions were counted in being gone means.
#[test]
fn a_load_does_not_refold_the_positions_its_value_summarizes() {
    const V0: &str = indoc! {r#"
        n := 0
        for x in [1, 2, 3, 4]:
            n := n + x
        n
    "#};
    let same = indoc! {r#"
        @LoadFrom(n)
        held: Int
        m := held
        for x in [1, 2, 3, 4]:
            m := m + x
        m
    "#};
    let other = indoc! {r#"
        @LoadFrom(n)
        held: Int
        m := held
        for x in [10, 20]:
            m := m + x
        m
    "#};

    let values: Vec<Value> = (1..=4).map(Value::int).collect();
    for cut in 1..=values.len() {
        for (replacement, expected) in [(same, 10), (other, (1..=cut as i64).sum::<i64>() + 30)] {
            let mut ctx = GlobalContext::default();
            let source = source_prefix(&mut ctx, &values, cut, cambra::ccl::BaseType::Int);
            let before = V0.replace("[1, 2, 3, 4]", "source1()");
            let after = replacement.replace("[1, 2, 3, 4]", "source1()");
            let mut live = LiveProgram::start_text(&mut ctx, &before).expect("v0 compiles");
            super::serving::run_branch_to_idle(&mut live, MAIN_BRANCH);
            live.reload_text(&mut ctx, MAIN_BRANCH, &after)
                .expect("n loads");
            finish_source(&source, &values, cut);
            assert_eq!(drive_main_int(&mut ctx, &mut live), expected, "cut {cut}");
        }
    }
}

/// A version that stops declaring a variable the running program is holding a
/// value for is rejected, and the running program keeps serving.
///
/// This is the whole endpoint/state guard: dropping a value is the one outcome
/// an author cannot see having happened, since the program carries on answering
/// and only the accumulated history is gone.
#[test]
fn a_reload_may_not_drop_state() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    let before = exchange(&mut live, move || vec![http_post(port, "/sign", "alice")]);
    assert_eq!(before, vec!["alice\n"]);

    let errors = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("guestbook-drops-state", port),
        )
        .err()
        .expect("a version that stops declaring `entries` would discard its value");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains("cannot take over") && rendered.contains("`entries`"),
        "the rejection should name the variable: {rendered}",
    );

    let still_serving = exchange(&mut live, move || vec![http_post(port, "/sign", "bob")]);
    assert_eq!(still_serving, vec!["alice\nbob\n"], "state intact");
}

/// A version naming a port it cannot bind is refused, and the running program
/// keeps serving.
///
/// The regression this pins: the guard's compile named an address it did not hold
/// rather than taking it, so a port already in use failed only in the compile
/// *after* the running graph was torn down — where the failure is documented as a
/// compiler bug and panics, taking every endpoint with it. A typo, the program's
/// own control port, and a port another process holds all reach it.
#[test]
fn a_version_naming_an_unbindable_port_is_refused() {
    let port = reserve_test_port();
    let taken = reserve_test_port();
    let held = std::net::TcpListener::bind((BIND_ADDRESS, taken)).expect("hold the port");

    let (mut ctx, mut live) = start_sink(&source("guestbook", port));
    assert_eq!(
        exchange(&mut live, move || vec![http_post(port, "/sign", "alice")]),
        vec!["alice\n"],
    );

    let adds_a_held_port = source("guestbook", port).replace(
        "for entry in sign_reqs:",
        indoc! {r#"
            run std::http::serve(port="{PORT}", method="GET", path="/other") as http_other_resps
            http_other_resps_replies: Feed(http_api::Response)
            other_reqs = [request.body() for request in http_other_resps::requests]

            for req in other_reqs:
                http_other_resps_replies << http_api::ok_text("other\n")

            http_other_resps::respond(http_other_resps_replies)
            for entry in sign_reqs:
        "#}
        .replace("{PORT}", &taken.to_string())
        .trim_end(),
    );
    let err = live
        .reload_text(&mut ctx, MAIN_BRANCH, &adds_a_held_port)
        .err()
        .expect("the port is held, so the version cannot be installed");
    assert!(
        format!("{err:?}").contains("bind"),
        "the refusal says what it could not do: {err:?}",
    );

    assert_eq!(
        exchange(&mut live, move || vec![http_get(port, "/peek")]),
        vec!["peek\n"],
        "the running program is still serving",
    );
    drop(held);
}

/// Retyping one field of a record-valued variable is refused.
///
/// The "records included" half of the retype refusal, which nothing covered: the
/// only other retype fixture goes `String` → `Int` at the top level.
/// `state_conflicts` compares `Extent`s structurally, so a field is as much of a
/// change as the whole value — and the change only exists between versions,
/// because inference rejects a field at two types within one program.
#[test]
fn retyping_one_field_of_a_record_variable_is_refused() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("record-accumulator", port));
    assert_eq!(
        exchange(&mut live, move || vec![http_post(port, "/bump", "x")]),
        vec!["ok\n"],
    );

    let err = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("record-accumulator-retyped-field", port),
        )
        .err()
        .expect("`n`'s value cannot seed a store built for another shape");
    let rendered = format!("{err:?}");
    assert!(
        rendered.contains("`n`"),
        "the refusal names the variable: {rendered}",
    );

    assert_eq!(
        exchange(&mut live, move || vec![http_post(port, "/bump", "x")]),
        vec!["ok\n"],
        "the refused reload left the program serving",
    );
}

/// A version that does not compile is rejected before the running program is
/// touched.""""""
#[test]
fn a_rejected_reload_leaves_the_program_serving() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    live.reload_text(&mut ctx, MAIN_BRANCH, "x = = 1")
        .err()
        .expect("a syntax error is not a reload");

    let still_serving = exchange(&mut live, move || vec![http_get(port, "/peek")]);
    assert_eq!(still_serving, vec!["peek\n"]);
}

/// A running version that no longer compiles is reported as one error, rendered
/// against the running version's own file rather than the new version's.
///
/// The running version reads a source the context it is compared in does not
/// register, so its recompile fails while the new version compiles.
#[test]
fn a_running_version_that_no_longer_compiles_renders_against_its_own_file() {
    use cambra::{
        ccl::Type,
        ccl::load::LoadedProgram,
        interpreter::{BaseType, Extent, TestDataSource},
        live_program::{BranchError, ReloadError},
    };

    let running = indoc! {"
        total := 0
        for n in source1():
            total += n
        total
    "};
    let mut ctx = GlobalContext::default();
    ctx.register_source(TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    ));
    let live = LiveProgram::start(
        &mut ctx,
        &LoadedProgram::from_text("running.cambra", running),
    )
    .expect("the running version compiles where its source is registered");

    let new = LoadedProgram::from_text("new.cambra", "1\n");
    let Err(BranchError::Reload(err)) = live.diff_against(
        &GlobalContext::default(),
        MAIN_BRANCH,
        &new,
        Phase::Channelize,
    ) else {
        panic!("a running version that does not compile has no difference to report");
    };
    let ReloadError::RunningVersion(rendered) = &err else {
        panic!("expected a RunningVersion refusal, got {err:?}");
    };
    assert!(
        rendered.contains("running.cambra") && rendered.contains("source1()"),
        "the errors should quote the running file: {rendered}",
    );
    assert!(
        !rendered.contains("new.cambra"),
        "the errors should not name the new version's file: {rendered}",
    );
    assert!(
        err.render(new.sources())
            .starts_with("error: the running version no longer compiles:\n"),
    );
}

/// Diffing a running program against a new version opens nothing and changes
/// nothing — the endpoint set it compiles against is the one already bound.
///
/// The naive alternative, compiling the new version in a fresh context, would
/// try to bind a port this program holds.
#[test]
fn diffing_a_running_http_program_leaves_it_untouched() {
    let port = reserve_test_port();
    let (ctx, mut live) = start_sink(&source("guestbook", port));

    let identical = live
        .diff_text(
            &ctx,
            MAIN_BRANCH,
            &source("guestbook", port),
            Phase::Channelize,
        )
        .expect("the running source compiles against its own endpoints")
        .diff;
    assert!(
        identical.contains("no difference"),
        "a program should not differ from itself: {identical}",
    );

    let changed = live
        .diff_text(
            &ctx,
            MAIN_BRANCH,
            &source("guestbook-stateless-edit", port),
            Phase::Channelize,
        )
        .expect("the new version compiles against the running endpoints")
        .diff;
    assert!(
        changed.contains("divergence"),
        "an edited program should report a divergence: {changed}",
    );

    let still_serving = exchange(&mut live, move || vec![http_get(port, "/peek")]);
    assert_eq!(still_serving, vec!["peek\n"]);
}

/// Two calls to one function, each carrying its own loop and its own accumulator,
/// keep their state apart across a reload.
///
/// Inlining clones the function body per call site, so both accumulators are the
/// same source declaration — same spelling, same lexical position, no name of
/// their own to tell them apart. Nor can anything they compute: once `step` is
/// substituted the two stores differ *only* in their writer bodies, which is
/// exactly what the edit changes. Their identities are the spelling plus an index
/// among the variables of that spelling, which is why the edit carries and the
/// two do not cross.
#[rstest::rstest]
fn two_instantiations_of_one_function_keep_their_accumulators_apart() {
    let v1 = indoc::indoc! {r#"
        import std::io::stdin
        import std::io::stdout
        import std::string
        def count_by(src, step) => Int:
            total := 0
            for x in src:
                total := total + step
            total

        lines = stdin::lines()
        a = count_by(lines, 1)
        b = count_by(lines, 10)
        stdout::writeln(string::from_int(a * 1000 + b))
        "#};
    let v2 = v1.replace("total + step", "total + step * 2");
    let (reply, out) = stdin_across_reload(v1, &v2, "m\nn", "o\np");
    assert!(
        reply.contains("reloaded"),
        "the reload should be accepted: {reply}"
    );
    assert_eq!(out, "6060\n");
}

/// Two causally independent transaction groups keep their state apart across an
/// reload that rebuilds one of them.
///
/// A program has one commit store per causal group, not one commit store, so `x`
/// and `y` here live in different stores sequenced by the same `Txn` domain, and
/// an edit to one group's writer rebuilds that group's store alone.
///
/// Neither store hands on a position: a commit clock is private and restartable,
/// so a rebuilt store seeds tick `0` from the value its variable carried. What
/// this pins is that the two groups' *values* stay apart — the rebuilt one
/// resumes from what `x` held, and `y`'s store is untouched.
#[test]
fn two_transaction_groups_keep_their_state_apart() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("two-transactions", port));

    let before = exchange(&mut live, move || {
        vec![
            http_post(port, "/a", "1"),
            http_post(port, "/a", "2"),
            http_post(port, "/a", "3"),
            http_post(port, "/a", "4"),
            http_post(port, "/b", "9"),
            http_get(port, "/ga"),
            http_get(port, "/gb"),
        ]
    });
    assert_eq!(
        before,
        vec!["ok\n", "ok\n", "ok\n", "ok\n", "ok\n", "1234", "9"],
    );

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("two-transactions-one-writer-edited", port),
    )
    .expect("editing one group's writer declares the same variables at the same types");

    let after = exchange(&mut live, move || {
        vec![
            http_get(port, "/ga"),
            http_get(port, "/gb"),
            http_post(port, "/a", "5"),
            http_post(port, "/b", "8"),
            http_get(port, "/ga"),
            http_get(port, "/gb"),
        ]
    });
    assert_eq!(
        after,
        vec!["1234", "9", "ok\n", "ok\n", "1234-5", "98"],
        "each group stands where it stood, and the new rule governs `x` from here",
    );
}

/// A request in flight across a swap is answered exactly once.
///
/// What this pins is the count, not which version answers: the request is
/// accepted by the listener and nothing pumps the scheduler until after the
/// reload, so whether the retired version read it before going depends on the
/// dispatcher, and either way it must be answered and counted once. A replay
/// would read `alice` twice, which the second assertion catches.
///
/// It does not pin the release carry, despite reading like it should. Nothing has
/// pumped, so every producer's recorded release is `Predicate::False` and the
/// agreement `carry_to_new_producers` records is empty — the case cannot tell
/// carrying it from carrying nothing. The carry is pinned by
/// `a_store_resumes_however_far_its_source_has_advanced`,
/// `two_loops_may_swap_which_source_they_read`,
/// `a_stateless_loop_may_gain_an_accumulator_over_an_advanced_source`, and
/// `UIntStreamBuffer`'s unit tests. `a_version_installed_mid_fold_is_pulled_without_a_new_arrival`
/// is the case where the retired version demonstrably decided a prefix first.
#[test]
fn a_request_that_arrived_before_the_swap_is_answered_after_it() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    let (tx, rx) = mpsc::channel::<Vec<String>>();
    thread::spawn(move || tx.send(vec![http_post(port, "/sign", "alice")]).unwrap());
    // Long enough for the dispatcher thread to have taken the request off the
    // socket. Nothing has pumped, so no reply exists. One poll would finish this
    // request outright rather than catching it partway — `/sign` is one step —
    // which is why establishing that the retired version decided a prefix needs
    // the twenty-element fold `a_version_installed_mid_fold_is_pulled_without_a_new_arrival`
    // uses.
    thread::sleep(Duration::from_millis(300));
    assert!(rx.try_recv().is_err(), "no reply before the swap");

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("guestbook-stateless-edit", port),
    )
    .expect("editing `/peek` leaves `/sign` alone");

    let answered = drive_until(&mut live, &rx, Duration::from_secs(5));
    assert_eq!(
        answered,
        vec!["alice\n"],
        "the replacement answers the request its predecessor received",
    );

    let next = exchange(&mut live, move || vec![http_post(port, "/sign", "bob")]);
    assert_eq!(
        next,
        vec!["alice\nbob\n"],
        "and counted it once: a replay would read `alice` twice",
    );
}

/// A request that arrived before its route was retired is answered 404.
///
/// The regression this pins: a retired route's source is kept alive past the
/// route by the handover the retired version's operators sit in, so
/// a request already in flight was neither replied to nor dropped, and the
/// client waited for the life of the process. Retirement answers it instead,
/// with the same 404 the address now gives —
/// `a_version_that_stops_serving_a_route_retires_it` is the case where the
/// request arrives after.
///
/// The request is caught in the dispatcher's channel here, before the source has
/// accepted it, because nothing pumps between its arrival and the swap. That is
/// the stage a client can reach without cooperating with the test; the pending
/// map is the other one `answer_in_flight` drains.
#[test]
fn a_request_that_arrived_before_its_route_was_retired_is_answered() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));
    assert_eq!(
        exchange(&mut live, move || vec![http_get(port, "/peek")]),
        vec!["peek\n"],
        "`/peek` serves before the swap",
    );

    let (tx, rx) = mpsc::channel::<Vec<String>>();
    thread::spawn(move || tx.send(vec![http_get(port, "/peek")]).unwrap());
    // Long enough for the dispatcher to have taken the request off the socket.
    // Nothing pumps, so no version ever reads it.
    thread::sleep(Duration::from_millis(300));
    assert!(rx.try_recv().is_err(), "no reply before the swap");

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("guestbook-drops-route", port),
    )
    .expect("dropping a stateless route is allowed");

    let answered = drive_until(&mut live, &rx, Duration::from_secs(5));
    assert_eq!(
        answered,
        vec!["Not Found"],
        "the retired route answers the request it was holding",
    );
}

/// Diffing against a version that stops serving a route leaves the route serving.
///
/// A diff answers a question; only a reload changes what the program serves. The
/// two compile against the same registry, so the compile that answers the
/// question must not act on the difference it finds — the route it would retire
/// belongs to the running program, and its listener is shared.
#[test]
fn diffing_against_a_version_that_drops_a_route_does_not_retire_it() {
    let port = reserve_test_port();
    let (ctx, mut live) = start_sink(&source("guestbook", port));

    let changed = live
        .diff_text(
            &ctx,
            MAIN_BRANCH,
            &source("guestbook-drops-route", port),
            Phase::Channelize,
        )
        .expect("the new version compiles against the running endpoints")
        .diff;
    assert!(
        changed.contains("divergence"),
        "dropping a route is a difference: {changed}",
    );

    let still_serving = exchange(&mut live, move || vec![http_get(port, "/peek")]);
    assert_eq!(
        still_serving,
        vec!["peek\n"],
        "`/peek` is still the running program's route; only a reload retires it",
    );
}

/// A port whose last route goes is released; one that keeps a route keeps serving.
///
/// A listener outlives the version that opened it, but not the program's interest
/// in the address. While a sibling route survives on the port, a retired route's
/// address answers 404 — there is still a server there. Once nothing is
/// registered, the port itself goes, so a program that moves its endpoints around
/// over a long life does not hold every port it ever served.
#[test]
fn a_port_whose_last_route_goes_is_released() {
    let kept = reserve_test_port();
    let dropped = reserve_test_port();
    let two_ports = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{KEPT}", method="GET", path="/a") as http_a_resps
        http_a_resps_replies: Feed(http_api::Response)
        a_reqs = [request.body() for request in http_a_resps::requests]
        run std::http::serve(port="{DROPPED}", method="GET", path="/b") as http_b_resps
        http_b_resps_replies: Feed(http_api::Response)
        b_reqs = [request.body() for request in http_b_resps::requests]
        run std::http::serve(port="{KEPT}", method="GET", path="/c") as http_c_resps
        http_c_resps_replies: Feed(http_api::Response)
        c_reqs = [request.body() for request in http_c_resps::requests]
        for r in a_reqs:
            http_a_resps_replies << http_api::ok_text("a\n")
        for r in b_reqs:
            http_b_resps_replies << http_api::ok_text("b\n")
        for r in c_reqs:
            http_c_resps_replies << http_api::ok_text("c\n")
        http_a_resps::respond(http_a_resps_replies)
        http_b_resps::respond(http_b_resps_replies)
        http_c_resps::respond(http_c_resps_replies)
    "#}
    .replace("{KEPT}", &kept.to_string())
    .replace("{DROPPED}", &dropped.to_string());
    let one_port = indoc! {r#"
        import std::http as http_api
        run std::http::serve(port="{KEPT}", method="GET", path="/a") as http_a_resps
        http_a_resps_replies: Feed(http_api::Response)
        a_reqs = [request.body() for request in http_a_resps::requests]
        for r in a_reqs:
            http_a_resps_replies << http_api::ok_text("a\n")
        http_a_resps::respond(http_a_resps_replies)
    "#}
    .replace("{KEPT}", &kept.to_string());

    let (mut ctx, mut live) = start_sink(&two_ports);
    assert_eq!(
        exchange(&mut live, move || vec![
            http_get(kept, "/a"),
            http_get(dropped, "/b")
        ]),
        vec!["a\n", "b\n"],
    );

    live.reload_text(&mut ctx, MAIN_BRANCH, &one_port)
        .expect("dropping routes declares no state, so it is accepted");

    // `/c` shared the kept port, so its address is a 404 rather than a refusal:
    // the listener is still there for `/a`'s sake.
    let retired = exchange(&mut live, move || {
        vec![http_get(kept, "/a"), http_get(kept, "/c")]
    });
    assert_eq!(retired, vec!["a\n", "Not Found"]);

    // The other port lost its only route, so nothing is listening there.
    assert_port_released(dropped);
}

/// Every phase the control port offers is a working diff point, not only the
/// default. Driven off `OFFERED_PHASES` itself, so a phase added to the offered
/// set is covered here without anyone remembering to add it.
#[test]
fn every_offered_phase_is_a_diff_point() {
    let port = reserve_test_port();
    let (ctx, live) = start_sink(&source("guestbook", port));

    for (spelling, phase) in cambra::control_port::OFFERED_PHASES {
        let rendered = live
            .diff_text(
                &ctx,
                MAIN_BRANCH,
                &source("guestbook-stateless-edit", port),
                *phase,
            )
            .unwrap_or_else(|e| panic!("diff at {spelling} failed: {e:?}"))
            .diff;
        assert!(
            rendered.contains("divergence"),
            "the edit should be visible at {spelling}: {rendered}",
        );
    }
}

/// Repeated reloads keep working, including switching back to a version that
/// already ran.
#[test]
fn a_program_can_be_reloaded_repeatedly() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("guestbook", port));

    for (name, expected) in [
        ("guestbook-stateless-edit", "peek edited\n"),
        ("guestbook", "peek\n"),
        ("guestbook-stateless-edit", "peek edited\n"),
        // Twice in a row: a reload to the version already running is a no-op
        // that must still leave it serving.
        ("guestbook-stateless-edit", "peek edited\n"),
    ] {
        live.reload_text(&mut ctx, MAIN_BRANCH, &source(name, port))
            .unwrap_or_else(|e| panic!("reload to {name} rejected: {e:?}"));
        let served = exchange(&mut live, move || vec![http_get(port, "/peek")]);
        assert_eq!(served, vec![expected], "after reloading to {name}");
    }
}

/// A second reload does not replay what the first one's version committed.
///
/// The regression this pins: a source's release records were keyed by producer
/// name and never removed, so the producers a reload dropped went on
/// constraining the agreement from wherever they stopped. The agreement handed to
/// the next version's producers was pinned there, and the request the middle
/// version had committed was offered again — visible here because each `/set`
/// appends, so a replay leaves a mark.
///
/// The record is handed back when the producer drops its retirement handle
/// (`DataSourceDomainExtentImpl::producer_retirement`), so this passes only while a
/// retired version's operators are actually freed. Two back-edges used to keep
/// them alive: a fan-out's notification closure held its own shared state, and a
/// store's driver and writer owned the fan-out whose input chain contains them
/// (`FanHold`). `a_retired_producer_stops_holding_the_agreement` pins the
/// bookkeeping itself.
#[test]
fn a_second_reload_does_not_replay_what_the_first_committed() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("running-log", port));
    let _ = exchange(&mut live, move || vec![http_post(port, "/set", "1")]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("running-log-writer-edit", port),
    )
    .expect("editing the writer is allowed");
    let _ = exchange(&mut live, move || vec![http_post(port, "/set", "2")]);

    live.reload_text(&mut ctx, MAIN_BRANCH, &source("running-log", port))
        .expect("editing it back is allowed");
    let after = exchange(&mut live, move || {
        vec![http_post(port, "/set", "3"), http_get(port, "/get")]
    });
    assert_eq!(
        after,
        vec!["ok\n", "1-23"],
        "each request is committed once, by whichever version was running",
    );
}

/// A transaction over a fixed collection that has finished commits nothing again after a reload.
///
/// A done drive releases its source whole. The variable carries the value the retired version left
/// it holding, and the rebuilt drive commits no item a second time.
#[rstest]
#[case::default("", "Cell(String)", "")]
#[case::named_realm(indoc! {"
    import std::txn
    type Inventory = {}
    instance txn::Realm(Inventory)
"}, "Cell(String, Inventory)", "Inventory")]
fn a_finished_transaction_over_a_fixed_collection_does_not_replay(
    #[case] preamble: &str,
    #[case] cell: &str,
    #[case] realm: &str,
) {
    let program = |step: &str| {
        format!(
            indoc! {r#"
                {preamble}
                log: {cell} := ""
                for m in ["a", "b", "c", "d"]:
                    with begin({realm}):
                        {step}
                await_final(log)
            "#},
            preamble = preamble,
            cell = cell,
            realm = realm,
            step = step
        )
    };
    let mut ctx = GlobalContext::default();
    let mut live =
        LiveProgram::start_text(&mut ctx, &program("log := log + m")).expect("v1 compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "abcd");

    live.reload_text(&mut ctx, MAIN_BRANCH, &program(r#"log := log + m + "!""#))
        .expect("`log` is still declared, at the same type");
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "abcd",
        "each element is committed once, by the version that ran it",
    );
}

/// What a transaction writer's sinks hold at one point of a run: the items whose transactions
/// replied to `out`, sorted, and the pool each transaction left, highest first. Every
/// transaction lowers the pool, so highest first is commit order, whatever the reply sink is
/// keyed by.
#[derive(Debug, PartialEq)]
struct Held {
    replies: Vec<i64>,
    pools: Vec<i64>,
}

/// What a transaction writer over a live `source1()` leaves when its items arrive in batches
/// with reloads between them, each run to a drained boundary at `morsel_rows` rows to a work
/// morsel: what its sinks hold after each batch and right after each reload, with the source
/// still open, and the pool `total` takes once the source closes.
///
/// `source` is the writer's iteration, over `source1()`; `step` is its body, which reads `x`.
/// `deliveries` are `(position, item)` batches. The first arrives before any reload and settles
/// with the source still open; a reload that edits the writer, carrying `pool`, comes before
/// each later batch, and the source closes after the last. Each transaction replies its item to
/// `out` and the pool it leaves to `pools`.
fn transactions_across_reloads(
    source: &str,
    step: &str,
    deliveries: &[Vec<(usize, i64)>],
    morsel_rows: usize,
) -> (Vec<Held>, i64) {
    use cambra::ccl::Type;
    use cambra::interpreter::{BaseType, Extent, Predicate, TestDataSource, Value};

    let program = |mark: usize| {
        format!(
            indoc! {r#"
                out = test_sink()
                pools = test_sink()
                total = test_sink()
                pool: Cell(Int) := 100
                for x in {source}:
                    with begin():
                        pool := pool - ({step}) + {mark}
                        out << x
                        pools << pool
                total << await_final(pool)
            "#},
            source = source,
            step = step,
            mark = "0".repeat(mark + 1),
        )
    };
    let mut ctx = GlobalContext::default();
    let out = ctx.register_test_sink("out");
    let pools = ctx.register_test_sink("pools");
    let total = ctx.register_test_sink("total");
    let source = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(source.clone());
    let mut delivered = Predicate::False;
    let mut deliver = |batch: &[(usize, i64)]| {
        let rows: Vec<(Value, Value)> = batch
            .iter()
            .map(|&(at, item)| (Value::uint_from_row(at), Value::int(item)))
            .collect();
        for (at, _) in &rows {
            delivered = delivered.union(&Predicate::point(at.clone()));
        }
        let mut source = source.write().unwrap_or_else(PoisonError::into_inner);
        source.add_data(&rows);
        source.set_yield_predicate(delivered.clone());
    };
    let ints = |sink: &TestSink| -> Vec<i64> {
        match sink.written_so_far() {
            Ok(Value::Function(entries)) => entries
                .into_iter()
                .map(|binding| match binding.output {
                    Value::Int(value) => value.to_i64().unwrap(),
                    other => panic!("a reply is an integer, got {other:?}"),
                })
                .collect(),
            Ok(other) => panic!("a reply sink holds its replies by commit tick, got {other:?}"),
            Err(_) => Vec::new(),
        }
    };
    let held = || {
        let mut replies = ints(&out);
        replies.sort_unstable();
        let mut pools = ints(&pools);
        pools.sort_unstable_by(|a, b| b.cmp(a));
        Held { replies, pools }
    };
    let mut cuts = Vec::new();
    let mut live = LiveProgram::start_text(&mut ctx, &program(0)).expect("v1 compiles");
    for (version, batch) in deliveries.iter().enumerate() {
        if version > 0 {
            live.reload_text(&mut ctx, MAIN_BRANCH, &program(version))
                .expect("`pool` is still declared, at the same type");
            run_to_idle(&mut live, morsel_rows);
            cuts.push(held());
        }
        deliver(batch);
        run_to_idle(&mut live, morsel_rows);
        cuts.push(held());
    }
    source
        .write()
        .unwrap_or_else(PoisonError::into_inner)
        .set_yield_predicate(Predicate::True);
    run_to_idle(&mut live, morsel_rows);
    cuts.push(held());
    let pool = match total.value() {
        Ok(Value::Function(bindings)) if bindings.len() == 1 => match bindings[0].output {
            Value::Int(ref pool) => pool.to_i64().unwrap(),
            ref other => panic!("the pool is an integer, got {other:?}"),
        },
        other => panic!("`total` holds the settled pool once the source closes, got {other:?}"),
    };
    (cuts, pool)
}

/// Run `main`, a program of sinks alone, to its next drained boundary, `morsel_rows` rows to a
/// morsel.
pub(crate) fn run_to_idle(live: &mut LiveProgram, morsel_rows: usize) {
    struct Pause;
    impl cambra::interpreter::dispatcher::RunObserver for Pause {
        fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
            std::ops::ControlFlow::Break(())
        }
    }
    struct Unused;
    impl cambra::interpreter::DataSink for Unused {
        fn process(&self, _: &cambra::interpreter::Tile) {}
    }
    live.run_branch(
        MAIN_BRANCH,
        morsel_rows,
        &|_| std::sync::Arc::new(Unused),
        &mut Pause,
    )
    .expect("the branch dispatches");
}

/// Assert that `cuts`, from [`transactions_across_reloads`] over `deliveries`, hold at every
/// point exactly the transactions of the items delivered so far, each committed once.
/// `identities` maps a delivered item to the items its transactions reply, and each transaction
/// subtracts its reply from the pool. `listed` are items the source lists beside `source1()`,
/// which commit with the first batch. At each cut the replies are those items, the pools are one
/// per reply, each the one before less a reply, and a reload commits nothing and loses nothing.
fn assert_each_cut_holds(
    cuts: &[Held],
    pool: i64,
    deliveries: &[Vec<(usize, i64)>],
    listed: &[i64],
    identities: impl Fn(i64) -> Vec<i64>,
) {
    let mut expected = Vec::new();
    let mut committed: Vec<i64> = listed.to_vec();
    for (version, batch) in deliveries.iter().enumerate() {
        if version > 0 {
            expected.push(committed.clone());
        }
        committed.extend(batch.iter().flat_map(|&(_, item)| identities(item)));
        expected.push(committed.clone());
    }
    expected.push(committed.clone());
    assert_eq!(
        cuts.len(),
        expected.len(),
        "one cut per batch, reload and close"
    );
    let mut before: Vec<i64> = Vec::new();
    for (at, (held, items)) in cuts.iter().zip(&expected).enumerate() {
        let mut items = items.clone();
        items.sort_unstable();
        assert_eq!(
            held.replies, items,
            "cut {at}: the replies are the items so far: {cuts:?}"
        );
        assert!(
            held.pools.starts_with(&before),
            "cut {at}: no transaction commits again or is lost: {cuts:?}"
        );
        let mut taken: Vec<i64> = std::iter::once(&100)
            .chain(&held.pools)
            .zip(&held.pools)
            .map(|(was, is)| was - is)
            .collect();
        taken.sort_unstable();
        assert_eq!(
            taken, items,
            "cut {at}: each pool is the one before less a reply: {cuts:?}"
        );
        before = held.pools.clone();
    }
    assert_eq!(
        pool,
        100 - committed.iter().sum::<i64>(),
        "`total` settles at the last pool"
    );
}

/// A reload carries the exact items a transaction writer finished, holes included. At every cut,
/// with the source still open, the replies to `out` are the items delivered so far and the pools
/// are one per reply, so a reload commits nothing again and loses nothing
/// ([`assert_each_cut_holds`]). Over a concatenation the items are tagged positions, and the list
/// arm's item commits with the first batch. The rebuilt drive starts at the release of the drive
/// it replaces, `{0, 2}` in the first case, not at the prefix through 2, which would drop item 1.
#[rstest::rstest]
#[case::the_hole_after_the_reload(vec![vec![(0, 1), (2, 4)], vec![(1, 2)]])]
#[case::the_hole_and_items_above_it(vec![vec![(0, 1), (2, 4)], vec![(1, 2), (3, 8)]])]
#[case::a_middle_item_finished(vec![vec![(1, 2)], vec![(0, 1), (2, 4)]])]
#[case::nothing_finished(vec![vec![], vec![(0, 1), (1, 2)]])]
#[case::everything_finished(vec![vec![(0, 1), (1, 2), (2, 4)], vec![]])]
#[case::two_reloads_each_with_a_hole(vec![
    vec![(0, 1), (3, 8)],
    vec![(2, 4)],
    vec![(1, 2), (4, 16)],
])]
fn a_reload_carries_the_items_a_transaction_writer_finished_exactly(
    #[case] deliveries: Vec<Vec<(usize, i64)>>,
    #[values(("source1()", &[][..]), ("source1() ++ [32]", &[32][..]))] source: (&str, &[i64]),
    #[values(1, usize::MAX)] morsel_rows: usize,
) {
    let (source, listed) = source;
    let (cuts, pool) = transactions_across_reloads(source, "x", &deliveries, morsel_rows);
    assert_each_cut_holds(&cuts, pool, &deliveries, listed, |item| vec![item]);
}

/// A writer inside a loop nested under the live source names its items by path, an item and
/// its inner position, and a reload carries those exactly as it does flat positions: at every
/// cut the replies are the identities `10x` and `10x + 1` of the items delivered so far.
#[rstest::rstest]
#[case::the_hole_after_the_reload(vec![vec![(0, 1), (2, 4)], vec![(1, 2)]])]
#[case::two_reloads(vec![vec![(1, 2)], vec![(0, 1)], vec![(2, 4)]])]
fn a_reload_carries_a_nested_writers_items_exactly(
    #[case] deliveries: Vec<Vec<(usize, i64)>>,
    #[values(1, usize::MAX)] morsel_rows: usize,
) {
    let (cuts, pool) = transactions_across_reloads(
        "[x * 10 + y for x in source1() for y in [0, 1]]",
        "x",
        &deliveries,
        morsel_rows,
    );
    assert_each_cut_holds(&cuts, pool, &deliveries, &[], |item| {
        vec![10 * item, 10 * item + 1]
    });
}

/// A transaction writer does not re-attempt the transactions it committed before
/// the swap.
///
/// The regression this pins: the drive named the item it was attempting by its
/// index among the source's *offered columns* and never released a finished one,
/// so the source went on offering every request and the replacement's drive
/// started again from the first. Six commits before the reload were committed a
/// second time after it, under the new rule — visible here because each append
/// leaves a mark, and invisible to a last-write-wins variable however deep the
/// history.
#[test]
fn a_transaction_writer_does_not_replay_what_it_committed() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("running-log", port));

    let before: Vec<String> = exchange(&mut live, move || {
        (1..=6)
            .map(|i| http_post(port, "/set", &i.to_string()))
            .collect()
    });
    assert_eq!(before.len(), 6);
    let logged = exchange(&mut live, move || vec![http_get(port, "/get")]);
    assert_eq!(logged, vec!["123456"]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("running-log-writer-edit", port),
    )
    .expect("editing a transactional writer is a change between existing endpoints");

    let after = exchange(&mut live, move || {
        vec![http_post(port, "/set", "7"), http_get(port, "/get")]
    });
    // Six as they were committed, and the seventh under the new rule — not
    // `123456-1-2-3-4-5-6-7`.
    assert_eq!(after, vec!["ok\n", "123456-7"]);
}

/// Two loops swapping which source they read keep their values and pick up where
/// each source has got to.
///
/// Both variables change domain at once, so neither can resume at its
/// predecessor's frontier — and neither can start at `0` either, because both
/// sources have already delivered and released. Each starts where the source it
/// moved to will next offer a producer.
#[test]
fn two_loops_may_swap_which_source_they_read() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("two-loops", port));

    let before = exchange(&mut live, move || {
        vec![
            http_post(port, "/a", "1"),
            http_post(port, "/a", "2"),
            http_post(port, "/b", "9"),
        ]
    });
    assert_eq!(before, vec!["1\n", "1\n2\n", "9\n"]);

    live.reload_text(&mut ctx, MAIN_BRANCH, &source("two-loops-swapped", port))
        .expect("both variables are still declared, at the same types");

    // `/a` now writes `b` and answers on `a_resps`; `/b` now writes `a`.
    let after = exchange(&mut live, move || {
        vec![http_post(port, "/a", "3"), http_post(port, "/b", "8")]
    });
    assert_eq!(
        after,
        vec!["9\n3\n", "1\n2\n8\n"],
        "each variable kept its value and continued on the source it moved to",
    );
}

/// A route that has been serving statelessly may gain a transactional writer, and
/// the writer commits from the next request rather than replaying the ones the
/// route already answered.
///
/// The transactional counterpart of
/// `a_stateless_loop_may_gain_an_accumulator_over_an_advanced_source`, and the
/// case where a commit drive really is built fresh over an advanced source: `/b`
/// carried no writer before, so no iteration operator exists at that node to take
/// over. The drive starts at `0` while the source is six items past it, which a
/// commit drive tolerates because it attempts the lowest position its source
/// still offers rather than the one it was based at.
#[test]
fn a_stateless_route_may_gain_a_transactional_writer_over_an_advanced_source() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("one-transactional-loop", port));

    let before: Vec<String> = exchange(&mut live, move || {
        (1..=6)
            .map(|i| http_post(port, "/b", &i.to_string()))
            .collect()
    });
    assert_eq!(before, vec!["b\n"; 6], "`/b` answers, and holds nothing");

    let report = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &source("one-transactional-loop-both", port),
        )
        .expect("`x` is unchanged and `y` is new");
    // The writer begins above `/b`, and the report says so: a commit drive is
    // based at `0` and scans up to the first position its source still offers,
    // which is not the same as reading from `0`.
    let rendered: Vec<String> = report.unreadable.iter().map(ToString::to_string).collect();
    assert_eq!(rendered.len(), 1, "`y` begins above `/b`: {rendered:?}");
    assert!(
        rendered[0].contains("`y`") && rendered[0].contains("element 6"),
        "the report names the writer and the six requests it will not see: {rendered:?}",
    );

    let after = exchange(&mut live, move || {
        vec![http_post(port, "/b", "Z"), http_get(port, "/gb")]
    });
    assert_eq!(
        after,
        vec!["ok\n", "Z"],
        "`y` starts at its init and commits the one request that arrived after it existed",
    );
}

/// Two transaction writers swapping which source they read keep their values and
/// pick up on the source each moved to.
///
/// The commit-store counterpart of `two_loops_may_swap_which_source_they_read`,
/// and the position comes from elsewhere. Both stores are rebuilt, but each
/// source term still corresponds — it moved between writers rather than changing
/// — so each drive takes over the iteration operator of the source it moved to
/// and resumes one past what that iteration had released. The iteration follows
/// the source, not the writer reading it. Six items per route, because at one or
/// two a drive that took the wrong iteration would still land on an offered
/// position.
#[test]
fn two_transactions_may_swap_which_source_they_read() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("two-transactions", port));

    let before = exchange(&mut live, move || {
        let mut out = Vec::new();
        for i in 1..=6 {
            out.push(http_post(port, "/a", &i.to_string()));
            out.push(http_post(port, "/b", &(10 - i).to_string()));
        }
        out.push(http_get(port, "/ga"));
        out.push(http_get(port, "/gb"));
        out
    });
    assert_eq!(
        (&before[before.len() - 2], before.last().unwrap()),
        (&"123456".to_string(), &"987654".to_string()),
    );

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("two-transactions-swapped", port),
    )
    .expect("both variables are still declared, at the same types");

    // `/b` now writes `x`, which `/ga` reads, and `/a` now writes `y`.
    let after = exchange(&mut live, move || {
        vec![
            http_post(port, "/a", "A"),
            http_post(port, "/b", "B"),
            http_get(port, "/ga"),
            http_get(port, "/gb"),
        ]
    });
    assert_eq!(
        after,
        vec!["ok\n", "ok\n", "123456B", "987654A"],
        "each variable kept its value and committed on the source it moved to",
    );
}

/// A loop that gains an accumulator over a source the program was already reading
/// starts where that source has got to.
///
/// There is no predecessor to resume from — the variable is new — so this is the
/// case that has nothing carried at all and still cannot start at `0`. `/q` has
/// delivered and released a request, and a store based below that waits for an
/// element the source will not offer again.
#[test]
fn a_stateless_loop_may_gain_an_accumulator_over_an_advanced_source() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("one-stateful-loop", port));

    let before = exchange(&mut live, move || {
        vec![http_post(port, "/p", "x"), http_post(port, "/q", "x")]
    });
    assert_eq!(before, vec!["a\n", "q\n"]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("one-stateful-loop-both", port),
    )
    .expect("`n` is unchanged and `m` is new");

    let after = exchange(&mut live, move || {
        vec![http_post(port, "/q", "x"), http_post(port, "/p", "x")]
    });
    assert_eq!(
        after,
        vec!["b\n", "aa\n"],
        "`m` starts empty at `/q`'s current position, and `n` carries",
    );
}

/// Changing a variable's declared init does not reseed it.
///
/// The init is what a variable reads on a fresh start, and a carried value is not
/// a fresh start. The store is rebuilt — the init is part of its term — and it
/// resumes from the value it held, so the new init is never read. Nothing else
/// covered this: every other fixture pair either leaves the init alone or changes
/// its type, which is refused.
#[test]
fn changing_a_declared_init_leaves_a_carried_value_alone() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("bump-over-source", port));

    let before = exchange(&mut live, move || {
        vec![http_post(port, "/bump", "x"), http_post(port, "/bump", "x")]
    });
    assert_eq!(before, vec!["a\n", "aa\n"]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("bump-over-source-reseeded", port),
    )
    .expect("`n` is still declared, at the same type");

    let after = exchange(&mut live, move || vec![http_post(port, "/bump", "x")]);
    assert_eq!(
        after,
        vec!["aaa\n"],
        "the carried value wins; reading the new init would answer `seeda`",
    );
}

/// A variable that moves to a loop over a fixed collection keeps its value and
/// folds the collection on top of it."""
///
/// The move is the same one a variable makes between any two loops: the value
/// seeds, and the positions restart because they are counted in something else.
/// Nothing about the new sequence being a list rather than a source changes that
/// — `n` holds what the requests built, and the list's elements follow.
#[test]
fn a_variable_that_moves_to_a_fixed_collection_keeps_its_value() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("bump-over-source", port));

    let before = exchange(&mut live, move || {
        vec![http_post(port, "/bump", "x"), http_post(port, "/bump", "x")]
    });
    assert_eq!(before, vec!["a\n", "aa\n"]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("bump-over-a-fixed-list", port),
    )
    .expect("`n` is still declared, at the same type");

    let after = exchange(&mut live, move || vec![http_post(port, "/bump", "x")]);
    assert_eq!(
        after,
        vec!["aayz\n"],
        "the list folds on top of what the requests built",
    );
}

/// A fold over a fixed collection resumes where its predecessor stopped, so an
/// edit inside the loop governs the elements that are left rather than replaying
/// the ones already folded.
///
/// The version installed here appends `"!"` to every element. None is appended,
/// because the fold had already reached the end of the list: an element is
/// decided once, by whichever version was running when it came up.
#[test]
fn a_fold_over_a_fixed_collection_resumes_where_it_stopped() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("bump-over-a-fixed-list", port));

    let before = exchange(&mut live, move || vec![http_post(port, "/bump", "x")]);
    assert_eq!(before, vec!["yz\n"]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("bump-over-a-marked-list", port),
    )
    .expect("`n` is still declared, at the same type");

    let after = exchange(&mut live, move || vec![http_post(port, "/bump", "x")]);
    assert_eq!(
        after,
        vec!["yz\n"],
        "the new rule governs the elements left, and none are",
    );
}

/// Pull the program's value until it settles, and return it.
///
/// A fold's value is final once the tile is terminal, which for an induction
/// store means every position of its extent is decided.
fn drive_main_to_terminal(ctx: &mut GlobalContext, live: &mut LiveProgram) -> String {
    let Value::String(s) = drive_main_to_value(ctx, live) else {
        panic!("a string fold's value is a string");
    };
    s.to_string()
}

/// [`drive_main_to_terminal`] for a fold whose value is an `Int`.
fn drive_main_int(ctx: &mut GlobalContext, live: &mut LiveProgram) -> i64 {
    let Value::Int(n) = drive_main_to_value(ctx, live) else {
        panic!("an integer fold's value is an integer");
    };
    n.to_i64().unwrap()
}

/// [`drive_main_to_terminal`] for a program whose value is a `Map`, as its
/// entries in key order.
fn drive_main_map(ctx: &mut GlobalContext, live: &mut LiveProgram) -> Vec<(String, i64)> {
    let Value::Function(bindings) = drive_main_to_value(ctx, live) else {
        panic!("a map's value is a function from keys to values");
    };
    let mut out: Vec<(String, i64)> = bindings
        .iter()
        .map(|b| match (&b.input, &b.output) {
            (Value::String(k), Value::Int(n)) => (k.to_string(), n.to_i64().unwrap()),
            other => panic!("expected String to Int, got {other:?}"),
        })
        .collect();
    out.sort();
    out
}

/// [`drive_main_map`] for a map whose values are records, as each entry's key
/// and the record's fields in field order.
fn drive_main_record_map(
    ctx: &mut GlobalContext,
    live: &mut LiveProgram,
) -> Vec<(String, Vec<(String, i64)>)> {
    let Value::Function(bindings) = drive_main_to_value(ctx, live) else {
        panic!("a map's value is a function from keys to values");
    };
    let mut out: Vec<(String, Vec<(String, i64)>)> = bindings
        .iter()
        .map(|b| match (&b.input, &b.output) {
            (Value::String(k), Value::Record(fields)) => {
                let mut fields: Vec<(String, i64)> = fields
                    .iter()
                    .map(|(name, value)| match value {
                        Value::Int(n) => (name.to_string(), n.to_i64().unwrap()),
                        other => panic!("expected an Int field, got {other:?}"),
                    })
                    .collect();
                fields.sort();
                (k.to_string(), fields)
            }
            other => panic!("expected String to a record of Ints, got {other:?}"),
        })
        .collect();
    out.sort();
    out
}

/// Run the program through the dispatcher and read its terminal value.
fn drive_main_to_value(_ctx: &mut GlobalContext, live: &mut LiveProgram) -> Value {
    use cambra::interpreter::dispatcher::RunObserver;
    use std::sync::Arc;
    struct StopWhenDrained;
    impl RunObserver for StopWhenDrained {
        fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
            std::ops::ControlFlow::Break(())
        }
    }
    let sink = Arc::new(TestSink::default());
    live.run(1, &|_| sink.clone(), &mut StopWhenDrained)
        .expect("the program is dispatched");
    sink.value().expect("the program settles to a value")
}

/// The elements the two mid-fold cases fold. Twenty because the point is a fold
/// caught partway, and a shorter list finishes inside the notification round that
/// starts it.
const TWENTY: &str = r#"["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q", "r", "s", "t"]"#;

/// A fold of [`TWENTY`] into `n` whose `step` is the loop body, ending in `n` as
/// the program's value. Built rather than inline because the two mid-fold cases
/// and their two edits are one program with one line varying.
fn fold_to_main(step: &str) -> String {
    format!(
        indoc! {r#"
            n := ""
            for x in {items}:
                {step}
            n
        "#},
        items = TWENTY,
        step = step,
    )
}

/// The same fold behind `POST /read`, which replies with `n`.
fn fold_behind_a_route(step: &str, port: u16) -> String {
    format!(
        indoc! {r#"
            import std::http as http_api
            n := ""
            run std::http::serve(port="{port}", method="POST", path="/read") as http_resps
            http_resps_replies: Feed(http_api::Response)
            reqs = [request.body() for request in http_resps::requests]
            for x in {items}:
                {step}
            for r in reqs:
                http_resps_replies << http_api::ok_text(n + "\n")
            http_resps::respond(http_resps_replies)
        "#},
        port = port,
        items = TWENTY,
        step = step,
    )
}

/// Every element of `reply`, with the ones the marking version decided flagged.
///
/// The reply is the fold's whole value, so it says which version decided which
/// element: an element the marking version folded is followed by `!`.
fn decided_by_the_new_version(reply: &str) -> Vec<bool> {
    let mut out = Vec::new();
    for c in reply.trim().chars() {
        if c == '!' {
            *out.last_mut().expect("a marker follows an element") = true;
        } else {
            out.push(false);
        }
    }
    out
}

/// A fold caught partway resumes at the position it had reached, at every cut the
/// fold admits.
///
/// `docs/operational-semantics/semantics.md`, "What a reload computes" gives a
/// reloaded term's terminal tile as each version restricted to the part of the
/// extent it decided.
/// Sweeping the cut pins that equation rather than one instance of it: at every
/// one, each element is folded exactly once, the retired version decided a prefix,
/// and the new version decided the rest.
///
/// Drives the program's value directly rather than through a sink, because that
/// is what makes the position the reload lands on nameable: one pull decides one
/// position, so pulling `k` times and then swapping puts the cut at `k - 1`
/// rather than wherever a socket happened to be serviced.
///
/// The sweep reaches both ends. Below two pulls nothing is decided and the new
/// version governs the whole list; past twenty every position is decided and it
/// governs none. Those two are the only cuts an unsplittable tiling admits on its
/// own, and the ones between are reachable because the cut is taken on the fold's
/// input, whose function tiling denotes a position as a `Domain` guard.
#[test]
fn a_fold_interrupted_partway_resumes_at_the_position_it_reached() {
    let values: Vec<Value> = ('a'..='t')
        .map(|c| Value::String(c.to_string().into()))
        .collect();
    for cut in 0..=values.len() {
        let mut ctx = GlobalContext::default();
        let source = source_prefix(&mut ctx, &values, cut, cambra::ccl::BaseType::String);
        let before = fold_to_main("n := n + x").replace(TWENTY, "source1()");
        let after = fold_to_main(r#"n := n + x + "!""#).replace(TWENTY, "source1()");
        let mut live = LiveProgram::start_text(&mut ctx, &before).expect("compiles");
        super::serving::run_branch_to_idle(&mut live, MAIN_BRANCH);
        live.reload_text(&mut ctx, MAIN_BRANCH, &after)
            .expect("same variable and collection");
        finish_source(&source, &values, cut);
        let value = drive_main_to_terminal(&mut ctx, &mut live);
        let decided = decided_by_the_new_version(&value);
        assert_eq!(
            decided,
            (0..values.len()).map(|i| i >= cut).collect::<Vec<_>>(),
            "cut {cut}: {value}"
        );
    }
}

/// A dispatched fold caught partway answers the request it was serving once the replacement
/// finishes it, with no new request.
///
/// The fold reads a live source delivered in two parts, behind a route whose reply needs the
/// fold's final value. The retired version folds the first part and pauses with the request
/// pending; the reload lands between the parts. The one reply then holds every element once, with
/// the retired version's prefix unmarked and the new version's rest marked from exactly the cut:
/// a replay repeats an element, a lost place drops one, and a request the retired version admitted
/// and the new one did not answer leaves the reply unsent.
///
/// The cut is where the source's first part ends, and the source's second part is what lets the
/// fold finish: a dispatched run pauses only at a drained boundary, and a fold over a fixed
/// collection reaches none before it finishes. So completion needs no new request, and does need
/// that source arrival.
#[test]
fn a_dispatched_fold_caught_partway_answers_its_pending_request_after_a_reload() {
    let values: Vec<Value> = ('a'..='t')
        .map(|c| Value::String(c.to_string().into()))
        .collect();
    let cut = 5;
    let port = reserve_test_port();
    let mut ctx = GlobalContext::default();
    let source = source_prefix(&mut ctx, &values, cut, cambra::ccl::BaseType::String);
    let v1 = fold_behind_a_route("n := n + x", port).replace(TWENTY, "source1()");
    let v2 = fold_behind_a_route(r#"n := n + x + "!""#, port).replace(TWENTY, "source1()");
    let mut live = LiveProgram::start_text(&mut ctx, &v1).expect("v1 compiles");

    let (tx, rx) = mpsc::channel::<Vec<String>>();
    thread::spawn(move || tx.send(vec![http_post(port, "/read", "x")]).unwrap());
    // One pass at a time, each stopped at its first drained boundary, until the route's source
    // has admitted the request.
    let deadline = std::time::Instant::now() + Duration::from_secs(5);
    loop {
        super::serving::dispatch_until_idle(&mut live);
        let admitted = ctx
            .source_registry()
            .sources()
            .filter(|(name, _)| name.starts_with("__http_requests_"))
            .any(|(_, source)| {
                source
                    .read()
                    .unwrap_or_else(PoisonError::into_inner)
                    .get_yield_predicate()
                    .contains(&Value::UInt(0))
            });
        if admitted {
            break;
        }
        assert!(
            std::time::Instant::now() < deadline,
            "the route admits the request"
        );
        thread::sleep(Duration::from_millis(5));
    }
    let state = live.held_state(MAIN_BRANCH).expect("the main branch");
    let folded = match state.iter().find(|(path, _)| path.to_string() == "`n`") {
        Some((_, Value::String(n))) => n.to_string(),
        other => panic!("`n` is a string, got {other:?}"),
    };
    assert_eq!(
        folded, "abcde",
        "the retired version folded the delivered part"
    );
    assert!(
        rx.try_recv().is_err(),
        "the reply waits for the fold's final value"
    );

    live.reload_text(&mut ctx, MAIN_BRANCH, &v2)
        .expect("`n` is still declared, at the same type");
    finish_source(&source, &values, cut);
    let reply = drive_until(&mut live, &rx, Duration::from_secs(5));
    assert_eq!(reply.len(), 1, "one request, one reply");
    assert_eq!(
        decided_by_the_new_version(&reply[0]),
        (0..values.len()).map(|i| i >= cut).collect::<Vec<_>>(),
        "every element once, the retired version's prefix and the new version's rest: {}",
        reply[0]
    );
}

/// A replacement runs over buffered source arrivals without a fresh arrival.
#[test]
fn a_version_installed_before_a_fold_runs_needs_no_new_arrival() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&fold_behind_a_route("n := n + x", port));

    let (tx, rx) = mpsc::channel::<Vec<String>>();
    thread::spawn(move || tx.send(vec![http_post(port, "/read", "x")]).unwrap());
    // Buffer the request without executing its pipelines.
    let deadline = std::time::Instant::now() + Duration::from_secs(5);
    loop {
        let mut buffered = false;
        for (_, source) in ctx
            .source_registry()
            .sources()
            .filter(|(name, _)| name.starts_with("__http_requests_"))
        {
            let mut source = source.write().unwrap_or_else(PoisonError::into_inner);
            if source.check_for_new_data() {
                assert!(
                    source.get_yield_predicate().contains(&Value::UInt(0)),
                    "the request is retained as a yielded source position before reload"
                );
                buffered = true;
            }
        }
        if buffered {
            break;
        }
        assert!(
            std::time::Instant::now() < deadline,
            "the request reaches the source buffer"
        );
        thread::sleep(Duration::from_millis(5));
    }
    assert!(
        rx.try_recv().is_err(),
        "buffering the source executes no pipeline, so the reply is still pending",
    );

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &fold_behind_a_route(r#"n := n + x + "!""#, port),
    )
    .expect("`n` is still declared, at the same type");

    let reply = drive_until(&mut live, &rx, Duration::from_secs(5));
    let value = reply.first().expect("one request, one reply").clone();
    let decided = decided_by_the_new_version(&value);
    assert_eq!(
        decided.len(),
        20,
        "every element is folded exactly once: {value}"
    );
    let resumed_at = decided
        .iter()
        .position(|marked| *marked)
        .expect("the swap lands before the last element");
    assert!(
        decided[resumed_at..].iter().all(|marked| *marked),
        "the new rule governs every element from the frontier on: {value}",
    );
    assert_eq!(
        resumed_at, 0,
        "the replacement handles the buffered request"
    );
}

/// A fold of [`TWENTY`]'s later half into `n`, the elements reaching the loop
/// through a filter. `step` is the loop body, as in [`fold_to_main`].
fn filtered_fold_to_main(step: &str) -> String {
    format!(
        indoc! {r#"
            n := ""
            kept = [x for x in {items} if x > "q"]
            for x in kept:
                {step}
            n
        "#},
        items = TWENTY,
        step = step,
    )
}

/// A fold whose source is filtered resumes at the position it had reached, which
/// is a position of the *unfiltered* extent.
///
/// The elements the filter drops occupy no position in the recurrence, so the
/// positions it does decide are a subset of the collection's and are not
/// contiguous. The resume position is one of those, and the cut has to fall on it:
/// resuming at the position after the last one *decided* would skip an element
/// nothing has folded, and resuming by counting decided elements would land in the
/// wrong place entirely.
#[test]
fn a_filtered_fold_resumes_at_a_position_of_the_collection_it_filters() {
    let values: Vec<Value> = ('a'..='t')
        .map(|c| Value::String(c.to_string().into()))
        .collect();
    let mut ctx = GlobalContext::default();
    let cut = 18;
    let source = source_prefix(&mut ctx, &values, cut, cambra::ccl::BaseType::String);
    let before = filtered_fold_to_main("n := n + x").replace(TWENTY, "source1()");
    let after = filtered_fold_to_main(r#"n := n + x + "!""#).replace(TWENTY, "source1()");
    let mut live = LiveProgram::start_text(&mut ctx, &before).expect("compiles");
    super::serving::run_branch_to_idle(&mut live, MAIN_BRANCH);
    live.reload_text(&mut ctx, MAIN_BRANCH, &after)
        .expect("same variable and collection");
    finish_source(&source, &values, cut);
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "rs!t!");
}

/// Two writers to one root cell each keep their own place across a reload taken at a
/// drained boundary partway through their source.
///
/// Each writer's site has its own iteration, so each rebuilt drive starts where its own
/// predecessor's source release says it stopped. Both writers read one live source, delivered in
/// two parts with the reload between them, so each element is committed exactly twice, once per
/// writer: a replay duplicates one, and a lost place drops one. The second writer's edit marks what
/// the new version commits.
#[test]
fn two_writers_to_one_variable_each_keep_their_place() {
    let values: Vec<Value> = ('a'..='f')
        .map(|c| Value::String(c.to_string().into()))
        .collect();
    let program = |step: &str| {
        format!(
            indoc! {r#"
                log: Cell(String) := ""
                for m in source1():
                    with begin():
                        log := log + m
                for m in source1():
                    with begin():
                        {step}
                await_final(log)
            "#},
            step = step
        )
    };
    let mut ctx = GlobalContext::default();
    let cut = 3;
    let source = source_prefix(&mut ctx, &values, cut, cambra::ccl::BaseType::String);
    let mut live =
        LiveProgram::start_text(&mut ctx, &program("log := log + m")).expect("v1 compiles");
    super::serving::run_branch_to_idle(&mut live, MAIN_BRANCH);
    let state = live.held_state(MAIN_BRANCH).expect("the branch exists");
    let before = match state.iter().find(|(path, _)| path.to_string() == "`log`") {
        Some((_, Value::String(log))) => log.to_string(),
        other => panic!("`log` is a string, got {other:?}"),
    };
    let mut sorted: Vec<char> = before.chars().collect();
    sorted.sort_unstable();
    assert_eq!(
        sorted.iter().collect::<String>(),
        "aabbcc",
        "both writers committed the delivered part before the reload: {before:?}",
    );
    live.reload_text(&mut ctx, MAIN_BRANCH, &program(r#"log := log + m + "!""#))
        .expect("`log` is still declared, at the same type");
    finish_source(&source, &values, cut);
    let value = drive_main_to_terminal(&mut ctx, &mut live);

    let mut committed: Vec<char> = value.chars().filter(|c| *c != '!').collect();
    committed.sort_unstable();
    assert_eq!(
        committed.iter().collect::<String>(),
        "aabbccddeeff",
        "each element is committed once by each writer: {value:?}",
    );
    let marked: Vec<char> = value
        .char_indices()
        .filter(|&(at, _)| value[at..].chars().nth(1) == Some('!'))
        .map(|(_, c)| c)
        .collect();
    assert_eq!(
        marked,
        ['d', 'e', 'f'],
        "the new version commits the second writer's rest, from where it stopped: {value:?}"
    );
}

/// A fold over a *different* fixed collection folds it from its first element.
///
/// `0..3` is the extent of `["y", "z"]` and of `["p", "q"]` alike, so the extent
/// alone would have the second fold resume at the first's frontier and skip both
/// its elements. What rules that out is that the two collections are two nodes:
/// the iteration is rebuilt and offers every position. The value carries the way
/// it does between any two loops.
#[test]
fn a_fold_over_another_fixed_collection_starts_it_from_the_beginning() {
    let port = reserve_test_port();
    let (mut ctx, mut live) = start_sink(&source("bump-over-a-fixed-list", port));

    let before = exchange(&mut live, move || vec![http_post(port, "/bump", "x")]);
    assert_eq!(before, vec!["yz\n"]);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &source("bump-over-another-fixed-list", port),
    )
    .expect("`n` is still declared, at the same type");

    let after = exchange(&mut live, move || vec![http_post(port, "/bump", "x")]);
    assert_eq!(
        after,
        vec!["yzpq\n"],
        "the new list is folded whole, onto the value the old one built",
    );
}

/// A fold whose variable is declared inside a function body, so its store sits
/// under the `Let` that binds the call's result rather than at the top of the
/// binding chain.
///
/// That placement is what the two cases below are about: a store bound directly
/// (every `{PORT}` fixture here) is re-registered by every compilation, and one
/// under another binding is not when that binding is kept.
fn nested_fold(step: &str) -> String {
    format!(
        indoc! {r#"
            def fold_by(items) => String:
                n := ""
                for x in items:
                    n := n {step}
                n

            a = fold_by(["p", "q"])
            a + ""
        "#},
        step = step
    )
}

/// A variable keeps its value across a reload that kept the binding holding
/// its store.
///
/// The regression this pins: keeping a binding does not walk the bound term, so
/// a `Transact` under a kept binding reached no `bind_store` and dropped out of
/// the handover. The version after that one had no value to seed the variable
/// from and reseeded it from the declared init, silently — the one outcome the
/// state guard exists to prevent, arrived at by way of the guard not seeing the
/// variable either (`the_state_guard_survives_a_reload_that_kept_the_binding`).
///
/// The middle reload is the whole point. Without it the same edit resumes
/// correctly, which `a_fold_over_a_fixed_collection_resumes_where_it_stopped`
/// already covers.
#[test]
fn a_variable_survives_a_reload_that_kept_its_binding() {
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &nested_fold("+ \"x\"")).expect("compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "xx");

    live.reload_text(&mut ctx, MAIN_BRANCH, &nested_fold("+ \"x\""))
        .expect("a reload to the running version is a no-op");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "xx");

    live.reload_text(&mut ctx, MAIN_BRANCH, &nested_fold("+ \"y\""))
        .expect("`n` is still declared, at the same type");
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "xx",
        "the fold had reached the end of the list, so the new rule governs nothing",
    );
}

/// The state guard still names a variable whose binding an earlier reload
/// kept.
///
/// The other side of `a_variable_survives_a_reload_that_kept_its_binding`: a
/// variable absent from the handover is one `state_conflicts` does not walk, so
/// dropping it was accepted rather than refused.
#[test]
fn the_state_guard_survives_a_reload_that_kept_the_binding() {
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &nested_fold("+ \"x\"")).expect("compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "xx");

    live.reload_text(&mut ctx, MAIN_BRANCH, &nested_fold("+ \"x\""))
        .expect("a reload to the running version is a no-op");

    let dropped = indoc! {r#"
        def fold_by(items) => String:
            "gone"

        a = fold_by(["p", "q"])
        a + ""
    "#};
    let err = live
        .reload_text(&mut ctx, MAIN_BRANCH, dropped)
        .err()
        .expect("`n` is no longer declared, so its value has nowhere to be seeded");
    assert!(
        format!("{err:?}").contains("`n`"),
        "the refusal names the variable it is about: {err:?}",
    );
}

/// Two named instantiations of one stateful function, in either declaration
/// order, so the cases below can move them and add to them.
///
/// Each declares a variable spelled `n`, which is what makes them the shapes a
/// `VarPath` has to tell apart: the spelling alone does not, and the two are
/// distinguished by the binding whose definition encloses each one.
fn two_instantiations(order: bool, step_a: &str, step_z: &str) -> String {
    let def = indoc! {r#"
        def fold_by(items, step) => String:
            n := ""
            for x in items:
                n := n + step
            n

    "#};
    let a = format!("a = fold_by([\"p\", \"q\"], \"{step_a}\")\n");
    let z = format!("z = fold_by([\"p\", \"q\", \"r\"], \"{step_z}\")\n");
    let body = "a + \"|\" + z\n";
    if order {
        format!("{def}{a}{z}{body}")
    } else {
        format!("{def}{z}{a}{body}")
    }
}

/// A stateful loop the reload adds ahead of an existing one starts at its init,
/// and the existing one keeps its value.
///
/// The regression this pins: state was addressed by the variable's spelling plus
/// its index among same-spelled variables in tree order, so the added `n` took
/// the index the existing one had — and with it that variable's value and its
/// frontier, reporting its predecessor's answer instead of folding its own list.
#[test]
fn a_loop_added_ahead_of_a_same_spelled_one_starts_at_its_init() {
    let only_a = indoc! {r#"
        def fold_by(items, step) => String:
            n := ""
            for x in items:
                n := n + step
            n

        a = fold_by(["p", "q"], "x")
        a
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, only_a).expect("v1 compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "xx");

    live.reload_text(&mut ctx, MAIN_BRANCH, &two_instantiations(false, "x", "z"))
        .expect("`a` is unchanged and `z` is new");
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "xx|zzz",
        "`a` keeps its value and the loop the reload added folds its own list",
    );
}

/// Two stateful functions called in one binding are told apart by their calls, so a third
/// added ahead of them in that binding moves neither one's state.
///
/// Each body is edited too, so the stores are rebuilt and found by identity rather than kept
/// whole. Told apart by position, the added `fold_c` would take `fold_a`'s value and `fold_a`
/// `fold_b`'s.
#[test]
fn a_stateful_call_added_ahead_in_one_binding_moves_no_state() {
    let program = |a: &str, b: &str, r: &str| {
        formatdoc! {r#"
            def fold_a(items) => String:
                n := ""
                for x in items:
                    n := n + "{a}"
                n
            def fold_b(items) => String:
                n := ""
                for x in items:
                    n := n + "{b}"
                n
            def fold_c(items) => String:
                n := ""
                for x in items:
                    n := n + "c"
                n
            r = {r}
            r
        "#}
    };
    let v1 = program(
        "a",
        "b",
        r#"fold_a(["p", "q"]) + "|" + fold_b(["p", "q", "r"])"#,
    );
    let v2 = program(
        "A",
        "B",
        r#"fold_c(["p"]) + "|" + fold_a(["p", "q"]) + "|" + fold_b(["p", "q", "r"])"#,
    );
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &v1).expect("v1 compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "aa|bbb");
    live.reload_text(&mut ctx, MAIN_BRANCH, &v2)
        .expect("each call's state has a store in the new version");
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "c|aa|bbb",
        "the added call folds its own list and the others keep their values",
    );
}

/// Reordering two same-spelled variables leaves each one's state with it.
///
/// The regression this pins: an index in tree order swaps when the two
/// declarations swap, so each variable seeded from the other. Both stores have to
/// be rebuilt for it to show — a reorder alone keeps both operators and looks
/// correct — so this edits both bodies.
#[test]
fn reordering_two_same_spelled_variables_keeps_their_state_apart() {
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &two_instantiations(true, "x", "y"))
        .expect("v1 compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "xx|yyy");

    live.reload_text(&mut ctx, MAIN_BRANCH, &two_instantiations(false, "X", "Y"))
        .expect("both are still declared, at the same type");
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "xx|yyy",
        "both folds had reached the end, so neither new rule governs anything",
    );
}

/// Two instantiations whose arguments are equal keep their accumulators apart.
///
/// The regression this pins: equal arguments make the two `Transact` terms
/// α-equivalent, so they share a [`ContentHash`], and a handover keyed by that
/// alone kept one of the two — the other variable left the handover and reseeded
/// from its init on the next edit. `two_instantiations_of_one_function_keep_their_accumulators_apart`
/// covers the same shape with *unequal* arguments, which is what made this one
/// easy to miss.
#[test]
fn two_instantiations_with_equal_arguments_keep_their_accumulators_apart() {
    let twin = |step: &str| {
        format!(
            indoc! {r#"
                def fold_by(items, step) => String:
                    n := ""
                    for x in items:
                        n := n + step
                    n

                a = fold_by(["p", "q"], "{step}")
                z = fold_by(["p", "q"], "{step}")
                a + "|" + z
            "#},
            step = step
        )
    };
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &twin("x")).expect("v1 compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "xx|xx");

    live.reload_text(&mut ctx, MAIN_BRANCH, &twin("x"))
        .expect("a reload to the running version is a no-op");

    live.reload_text(&mut ctx, MAIN_BRANCH, &twin("y"))
        .expect("both are still declared, at the same type");
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "xx|xx",
        "both folds had reached the end, so the new rule governs nothing",
    );
}

/// The two programs the transaction-boundary cases move a variable between.
///
/// One `log` folded over one collection, written inside a `with begin():` or not.
/// Two lines differ and both follow from the boundary: the write sits in a
/// transaction block, and the terminal read is `await_final`, which lowering
/// refuses on an induction accumulator
/// (`await_final_on_an_induction_accumulator_is_refused`).
fn boundary_pair(transactional: bool, items: &str, mark: &str) -> String {
    if transactional {
        format!(
            indoc! {r#"
                log: Cell(String) := ""
                for m in {items}:
                    with begin():
                        log := log + m + "{mark}"
                await_final(log)
            "#},
            items = items,
            mark = mark,
        )
    } else {
        format!(
            indoc! {r#"
                log := ""
                for m in {items}:
                    log := log + m + "{mark}"
                log
            "#},
            items = items,
            mark = mark,
        )
    }
}

const BOUNDARY_ITEMS: &str = r#"["a", "b", "c"]"#;

/// A variable may move out of a transaction, and the elements left are folded by
/// the new rule.
///
/// A transaction's commit clock hands on no position — it restarts with the store
/// that counts it. What says where the fold resumes is the iteration both sides
/// read: the collection is unchanged, so its operator is kept, and the induction
/// store the variable moves to takes its position off the same fan the
/// transaction's drive was reading. So it resumes at the cut rather than folding
/// an element twice, and the mark shows which rule decided which element.
#[test]
fn a_variable_may_move_out_of_a_transaction() {
    let mut ctx = GlobalContext::default();
    let values: Vec<Value> = ["a", "b", "c"]
        .into_iter()
        .map(|v| Value::String(v.into()))
        .collect();
    let source = source_prefix(&mut ctx, &values, 1, cambra::ccl::BaseType::String);
    let mut live = LiveProgram::start_text(&mut ctx, &boundary_pair(true, "source1()", ""))
        .expect("a transactional fold compiles");
    super::serving::run_branch_to_idle(&mut live, MAIN_BRANCH);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &boundary_pair(false, "source1()", "!"),
    )
    .expect("`log` is still declared, at the same type");
    finish_source(&source, &values, 1);
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "ab!c!",
        "`a` was committed under the transaction and the rest folded by the loop, each once",
    );
}

/// A variable may move into a transaction, on the same terms.
///
/// The mirror of `a_variable_may_move_out_of_a_transaction`, and it needs nothing
/// of its own: the iteration is the same operator either way, so whichever
/// recurrence is built over it reads its position off the same fan.
#[test]
fn a_variable_may_move_into_a_transaction() {
    let mut ctx = GlobalContext::default();
    let values: Vec<Value> = ["a", "b", "c"]
        .into_iter()
        .map(|v| Value::String(v.into()))
        .collect();
    let source = source_prefix(&mut ctx, &values, 1, cambra::ccl::BaseType::String);
    let mut live = LiveProgram::start_text(&mut ctx, &boundary_pair(false, "source1()", ""))
        .expect("an induction fold compiles");
    super::serving::run_branch_to_idle(&mut live, MAIN_BRANCH);

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &boundary_pair(true, "source1()", "!"),
    )
    .expect("`log` is still declared, at the same type");
    finish_source(&source, &values, 1);
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "ab!c!",
        "`a` was folded by the loop and the rest committed under the transaction, each once",
    );
}

/// Crossing the boundary onto a different collection carries the value and folds
/// the new collection whole.
///
/// The position does not carry, because the iteration it belonged to is gone: the
/// edited collection is a different computation, so its operator is rebuilt and
/// offers every position. Resuming at the old frontier would skip elements
/// nothing read. The value is the variable's rather than the iteration's, so it
/// stays.
#[test]
fn a_variable_leaving_a_transaction_for_another_collection_keeps_its_value() {
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &boundary_pair(true, BOUNDARY_ITEMS, ""))
        .expect("a transactional fold compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "abc");

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &boundary_pair(false, r#"["p", "q", "r"]"#, "!"),
    )
    .expect("`log` is still declared, at the same type");
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "abcp!q!r!",
        "the carried value seeds the fold and every element of the new collection is folded",
    );
}

/// `await_final` is refused on an induction accumulator, naming how to read one.
///
/// This is why the two programs a boundary case moves between differ in their
/// terminal read as well as in the write: the read form follows from the domain,
/// so the pair cannot differ by the transaction alone.
#[test]
fn await_final_on_an_induction_accumulator_is_refused() {
    let mut ctx = GlobalContext::default();
    let program = indoc! {r#"
        log := ""
        for m in ["a", "b", "c"]:
            log := log + m
        await_final(log)
    "#};
    let rendered = match LiveProgram::start_text(&mut ctx, program) {
        Ok(_) => panic!("`await_final` applies to a root cell"),
        Err(errors) => format!("{errors:?}"),
    };
    assert!(
        rendered.contains("is not declared as a root cell"),
        "the error names what `await_final` applies to, got {rendered}",
    );
}

/// Two anonymous call sites of one stateful function, and the fold each holds.
///
/// Anonymous is the point: neither call site is bound to a name, so the only
/// thing telling the two `n`s apart is which comes first.
fn anonymous_sites(first: (&str, &str), second: (&str, &str)) -> String {
    format!(
        indoc! {r#"
            def fold_by(items, step) => String:
                n := ""
                for x in items:
                    n := n + step
                n

            fold_by({fi}, "{fs}") + "|" + fold_by({si}, "{ss}")
        "#},
        fi = first.0,
        fs = first.1,
        si = second.0,
        ss = second.1,
    )
}

const TWO_ITEMS: &str = r#"["p", "q"]"#;
const THREE_ITEMS: &str = r#"["p", "q", "r"]"#;

/// Swapping two anonymous call sites is refused, naming the two declarations and
/// how to tell them apart.
///
/// The bug this prevents: the two `n`s are told apart by position alone, so a
/// swap hands each one its neighbour's value and folds its own list on top —
/// `"xxzzz|zzzxx"` where `"zzz|xx"` is right. Both accumulators are wrong and the
/// program goes on answering, which is the one outcome the guard exists to stop.
/// Refused rather than followed because the source says nothing about which
/// declaration the value belongs to; `site_moved` is what notices, and naming the
/// call sites is what makes the same edit carry
/// (`reordering_two_same_spelled_variables_keeps_their_state_apart`).
#[test]
fn swapping_two_anonymous_call_sites_is_refused() {
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(
        &mut ctx,
        &anonymous_sites((TWO_ITEMS, "x"), (THREE_ITEMS, "z")),
    )
    .expect("v1 compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "xx|zzz");
    let held = live.held_state(MAIN_BRANCH).expect("the main branch");

    let rendered = match live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &anonymous_sites((THREE_ITEMS, "z"), (TWO_ITEMS, "x")),
    ) {
        Ok(_) => panic!("neither declaration can be told from the other"),
        Err(errors) => format!("{errors:?}"),
    };
    assert!(
        rendered.contains(
            "`fold_by()`.`n` and `fold_by()#1`.`n` are told apart only by where they appear",
        ),
        "the refusal names both declarations, got {rendered}",
    );
    assert!(
        rendered.contains("Bind each of those declarations to its own name"),
        "and says what to do about it, got {rendered}",
    );

    // Each site edited in place carries its finished fold, where a fresh start folds `XX|ZZZ`
    // (`editing_anonymous_call_sites_in_place_is_accepted`).
    refused_reload_left_v1(
        &mut ctx,
        &mut live,
        &held,
        &anonymous_sites((TWO_ITEMS, "X"), (THREE_ITEMS, "Z")),
        drive_main_to_terminal,
        "xx|zzz".to_string(),
    );
}

/// A `@LoadFrom` inside a stateful function called more than once is refused: the
/// spelling names a declaration per call site, and nothing tells them apart.
///
/// Inlining copies the body into every call site, so one load in the source becomes
/// two sites sharing a chain and a spelling, against two declarations sharing them.
/// Position is the only thing telling either pair apart, and a load is the case
/// where position cannot be confirmed: the content check that catches a declaration
/// moving between positions reads the retired site's body, and a load has edited that
/// body at every site it sits in. [`a_reordered_call_site_under_a_load_is_refused`]
/// is what accepting the positional pairing would carry.
#[test]
fn a_load_inside_a_duplicated_body_is_refused() {
    let v1 = indoc! {r#"
        def count_by(items, step) => Int:
            total := 0
            for x in items:
                total := total + step
            total

        count_by([1, 2], 3) * 1000 + count_by([1, 2, 3], 5)
    "#};
    let v2 = indoc! {r#"
        def count_by(items, step) => Int:
            @LoadFrom(total)
            held: Int
            scaled := held * 10
            for x in items:
                scaled := scaled + step
            scaled

        count_by([1, 2], 3) * 1000 + count_by([1, 2, 3], 5)
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    // 6 at the first site (two steps of 3), 15 at the second (three of 5).
    assert_eq!(drive_main_int(&mut ctx, &mut live), 6015);
    let held = live.held_state(MAIN_BRANCH).expect("the main branch");

    let errors = live
        .reload_text(&mut ctx, MAIN_BRANCH, v2)
        .err()
        .expect("`total` is two declarations, and the load names neither");
    let rendered = format!("{errors:?}");
    assert!(
        rendered.contains(
            "`@LoadFrom(total)` names several declarations that are told apart \
                           only by where they appear"
        ),
        "the refusal names the spelling, got {rendered}",
    );
    assert!(
        rendered.contains("Bind each of those declarations to its own name"),
        "and says what to do about it, got {rendered}",
    );

    // A step edited in place carries each site's finished `total`, where a fresh start answers
    // 8018 (two steps of 4, three of 6).
    refused_reload_left_v1(
        &mut ctx,
        &mut live,
        &held,
        &v1.replace("total + step", "total + step + 1"),
        drive_main_int,
        6015,
    );
}

/// Reordering the call sites under a load is the outcome that refusal prevents.
///
/// Resolving each site to the declaration at its own position hands each one its
/// neighbour's value — 150060 where the site-correct answer is 60150 — and nothing
/// in either version says a swap happened. A declaration moving between anonymous
/// positions is `StateConflict::Moved`; this is the same move with the load's own
/// edit hiding it, so it is refused on the same ground rather than carried wrong.
#[test]
fn a_reordered_call_site_under_a_load_is_refused() {
    let v1 = indoc! {r#"
        def count_by(items, step) => Int:
            total := 0
            for x in items:
                total := total + step
            total

        count_by([1, 2], 3) * 1000 + count_by([1, 2, 3], 5)
    "#};
    // The same two call sites, swapped, with `total` retired and loaded.
    let v2 = indoc! {r#"
        def count_by(items, step) => Int:
            @LoadFrom(total)
            held: Int
            scaled := held * 10
            for x in items:
                scaled := scaled + step
            scaled

        count_by([1, 2, 3], 5) + count_by([1, 2], 3) * 1000
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 6015);
    let held = live.held_state(MAIN_BRANCH).expect("the main branch");

    assert!(
        live.reload_text(&mut ctx, MAIN_BRANCH, v2).is_err(),
        "neither site's value belongs to the position it now sits at",
    );
    // A step edited in place carries each site's finished `total`, where a fresh start answers
    // 8018 (two steps of 4, three of 6).
    refused_reload_left_v1(
        &mut ctx,
        &mut live,
        &held,
        &v1.replace("total + step", "total + step + 1"),
        drive_main_int,
        6015,
    );
}

/// A call site inserted ahead of an anonymous one is refused on the same ground.
///
/// The insertion shifts every later declaration of that spelling onto its
/// neighbour's position. Resolvable in principle — the surviving site's content
/// says where it went — but the value would still be moving between declarations
/// the source does not distinguish, so it is refused with the rest.
#[test]
fn inserting_ahead_of_an_anonymous_call_site_is_refused() {
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(
        &mut ctx,
        &anonymous_sites((TWO_ITEMS, "x"), (THREE_ITEMS, "z")),
    )
    .expect("v1 compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "xx|zzz");

    let with_insertion = format!(
        indoc! {r#"
            def fold_by(items, step) => String:
                n := ""
                for x in items:
                    n := n + step
                n

            fold_by(["m"], "w") + fold_by({two}, "x") + "|" + fold_by({three}, "z")
        "#},
        two = TWO_ITEMS,
        three = THREE_ITEMS,
    );
    assert!(
        live.reload_text(&mut ctx, MAIN_BRANCH, &with_insertion)
            .is_err(),
        "the insertion shifts both existing declarations",
    );
}

/// A reload that leaves the anonymous call sites where they are is accepted.
///
/// The refusal is about the state moving between two indistinguishable
/// declarations, not about a program having them: a version that edits one site's
/// body carries both values, and so does one that changes nothing. A site whose
/// body was edited is gone from the new version rather than sitting under another
/// variable, which is what tells the two apart.
#[rstest]
#[case::unchanged("x", "z")]
#[case::one_site_edited("X", "z")]
#[case::both_sites_edited("X", "Z")]
fn editing_anonymous_call_sites_in_place_is_accepted(#[case] first: &str, #[case] second: &str) {
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(
        &mut ctx,
        &anonymous_sites((TWO_ITEMS, "x"), (THREE_ITEMS, "z")),
    )
    .expect("v1 compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "xx|zzz");

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &anonymous_sites((TWO_ITEMS, first), (THREE_ITEMS, second)),
    )
    .expect("the declarations stay where they are, so both values carry");
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "xx|zzz",
        "each fold had already reached the end of its own collection",
    );
}

/// Two anonymous call sites that compute the same thing may be reordered.
///
/// Sites that hash equal are the same computation over the same inputs, so their
/// accumulators hold the same value at every position and which one holds which
/// does not matter. `site_moved` returns nothing for them and the reload is
/// accepted, which keeps the refusal to the case where it changes an answer.
#[test]
fn reordering_two_identical_anonymous_call_sites_is_accepted() {
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(
        &mut ctx,
        &anonymous_sites((TWO_ITEMS, "x"), (TWO_ITEMS, "x")),
    )
    .expect("v1 compiles");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "xx|xx");

    live.reload_text(
        &mut ctx,
        MAIN_BRANCH,
        &anonymous_sites((TWO_ITEMS, "x"), (TWO_ITEMS, "x")),
    )
    .expect("interchangeable declarations need no telling apart");
    assert_eq!(drive_main_to_terminal(&mut ctx, &mut live), "xx|xx");
}

/// A store this reload builds does not seed an accumulator from a binding the
/// retired version released in full.
///
/// `bind_let` rebuilds a binding whose subscribers released it in full, and this is
/// the case that rebuild is for. `base` is read by the accumulator's init, so a
/// completed fold leaves it done with it and the `Memo` under it drops what it held.
/// `p` is new in the replacement, so its seed is compiled rather than taken from a
/// carried value, and compiling it reaches `base`. Keeping `base` there hands the store a
/// branch that answers empty, and a store opens only once its seed carries a value — so
/// `p`'s store never opens and the loop stops with the accumulator absent instead of
/// folding.
///
/// The iteration input at the same node is kept in the same reload, released in
/// full and correctly so: it is reused for the position it reached, not for what
/// it can still supply. One correspondence, two questions asked of it.
#[test]
fn a_reload_does_not_seed_an_accumulator_from_a_released_in_full_binding() {
    let fold = |extra_decl: &str, extra_write: &str, result: &str| {
        format!(
            indoc! {r#"
                base = ""
                n := base
                {extra_decl}for x in ["a", "b", "c"]:
                    n := n + x
                {extra_write}{result}
            "#},
            extra_decl = extra_decl,
            extra_write = extra_write,
            result = result,
        )
    };
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &fold("", "", "n")).expect("v1 compiles");
    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "abc",
        "the fold runs to the end, so every reader of `base` is done with it"
    );

    let report = live
        .reload_text(
            &mut ctx,
            MAIN_BRANCH,
            &fold(
                "p := base
",
                "    p := p + x
",
                "n + p",
            ),
        )
        .expect("adding an accumulator is accepted, and its init must still resolve");

    assert_eq!(
        drive_main_to_terminal(&mut ctx, &mut live),
        "abc",
        "`p` seeds from its own init and folds nothing, the source being spent"
    );
    // Folding nothing is what the report is for: `n` carries, so the loop resumes
    // past the end of the list, and `p` begins there.
    let rendered: Vec<String> = report.unreadable.iter().map(ToString::to_string).collect();
    assert_eq!(rendered.len(), 1, "`p` begins past the end: {rendered:?}");
    assert!(
        rendered[0].contains("`p`") && rendered[0].contains("element 3"),
        "the report names it and the three elements it will not see: {rendered:?}",
    );
}

/// An exact annotation on a loaded collection transforms as the bounded one does
/// ([`a_loaded_collection_is_transformed_into_its_replacement`]). The comprehension is over
/// the witness `held` carries, and boxing it ranges over that witness, which the exact
/// annotation's kind admits (`docs/chl-spec.md`, "7.4 `box`").
#[test]
fn an_exact_annotation_on_a_loaded_collection_is_transformed() {
    let v1 = indoc! {r#"
        qty: Cell(Map(String, Int)) := box(map([("btc", 2), ("eth", 1)]))
        for c in [1]:
            with begin():
                qty["sol"] := 3
        await_final(qty)
    "#};
    // `a_loaded_collection_is_transformed_into_its_replacement`'s v2, exactly, but for
    // the annotation mode.
    let v2 = indoc! {r#"
        @LoadFrom(qty)
        held: Map(String, Int)
        qty_units: Cell(Map(String, Int)) := box([q * 10000 for q in held])
        await_final(qty_units)
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, v1).expect("v1 compiles");
    let _ = drive_main_map(&mut ctx, &mut live);

    live.reload_text(&mut ctx, MAIN_BRANCH, v2)
        .expect("the migration is a declaration, and the compiler takes it");
    assert_eq!(
        drive_main_map(&mut ctx, &mut live),
        vec![
            ("btc".to_string(), 20000),
            ("eth".to_string(), 10000),
            ("sol".to_string(), 30000),
        ],
        "every quantity the retired version held is scaled",
    );
}

/// A filter edit over a live source offers the replacement only the rows some reader of the
/// retired version still holds (`src/ccl/design/program-evolution.md`, "3. Build the rest and
/// wire it to its input"). `10` and `20` arrive while the filter is `z > 99`, so the loop runs
/// neither, and the reload edits the filter to `z > 5` before `1000` arrives. The drive reads
/// past both rows and releases them, and no other reader holds the source: the trailing read
/// of `x` samples the store. So the replacement folds only `1000`.
#[rstest]
#[case::induction(indoc! {r#"
    x := 0
    for i in [z for z in source1() if z > THRESHOLD]:
        x := x + i
    x
"#}, 1000)]
#[case::transaction(indoc! {r#"
    pool: Cell(Int) := 0
    for r in [z for z in source1() if z > THRESHOLD]:
        with begin():
            pool := pool + r
    await_final(pool)
"#}, 1000)]
fn a_filter_edit_offers_only_the_rows_a_reader_holds(#[case] program: &str, #[case] expected: i64) {
    let value = int_value_across_a_reload_over_a_live_source(
        &program.replace("THRESHOLD", "99"),
        &program.replace("THRESHOLD", "5"),
        &[10, 20],
        &[1000],
    );
    assert_eq!(value, expected);
}

/// A filter edit over a live source folds each row once. `10`, `200` and `20` arrive while the
/// filter is `z > 99`, so the loop folds `200` at position 1. The reload edits the filter to `z >
/// 5`, `1000` arrives, and the value is the carried `200` plus the one row the replacement is
/// offered, `1000`. The replacement starts above position 2, since every reader has released
/// the three rows before it.
#[test]
fn a_filter_edit_over_a_live_source_folds_each_row_once() {
    let program = indoc! {r#"
        x := 0
        for i in [z for z in source1() if z > THRESHOLD]:
            x := x + i
        x
    "#};
    let value = int_value_across_a_reload_over_a_live_source(
        &program.replace("THRESHOLD", "99"),
        &program.replace("THRESHOLD", "5"),
        &[10, 200, 20],
        &[1000],
    );
    assert_eq!(value, 1200);
}

#[test]
fn record_cell_state_is_inherited_and_loaded_as_one_record() {
    let original = indoc! {r#"
        stock: Cell({a: Int, b: Int}) := (a=1, b=2)
        with begin():
            stock.a := 7
        with begin():
            stock.b := 9
        final = await_final(stock)
        final.a * 10 + final.b
    "#};
    let fewer_writers = indoc! {r#"
        stock: Cell({a: Int, b: Int}) := (a=1, b=2)
        with begin():
            stock.a := 7
        final = await_final(stock)
        final.a * 10 + final.b
    "#};
    let load = indoc! {r#"
        @LoadFrom(stock)
        old: {a: Int, b: Int}
        old.a * 10 + old.b
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, original).expect("start the record cell");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 79);
    live.reload_text(&mut ctx, MAIN_BRANCH, fewer_writers)
        .expect("inherit both fields after removing a writer");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 79);
    live.reload_text(&mut ctx, MAIN_BRANCH, load)
        .expect("load the retired cell at its declared record type");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 79);
}

#[test]
fn tuple_cell_state_is_inherited_and_loaded_as_one_tuple() {
    let original = indoc! {r#"
        stock: Cell({Int, Int}) := (1, 2)
        with begin():
            stock.0 := 7
        with begin():
            stock.1 := 9
        final = await_final(stock)
        final.0 * 10 + final.1
    "#};
    let fewer_writers = indoc! {r#"
        stock: Cell({Int, Int}) := (1, 2)
        with begin():
            stock.0 := 7
        final = await_final(stock)
        final.0 * 10 + final.1
    "#};
    let load = indoc! {r#"
        @LoadFrom(stock)
        old: {Int, Int}
        old.0 * 10 + old.1
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, original).expect("start the tuple cell");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 79);
    live.reload_text(&mut ctx, MAIN_BRANCH, fewer_writers)
        .expect("inherit both positions after removing a writer");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 79);
    live.reload_text(&mut ctx, MAIN_BRANCH, load)
        .expect("load the retired cell at its declared tuple type");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 79);
}

/// A map cell whose commits are entry edits hands over the map its edits fold to.
#[test]
fn map_cell_entry_edits_are_inherited_and_loaded_as_one_map() {
    let original = indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(0, 10)]))
        with begin():
            stock[1] := 11
        with begin():
            stock[2] := 22
        sum(await_final(stock))
    "#};
    let fewer_writers = indoc! {r#"
        stock: Cell(Map(Int, Int)) := box(map([(0, 10)]))
        with begin():
            stock[1] := 11
        sum(await_final(stock))
    "#};
    let load = indoc! {r#"
        @LoadFrom(stock)
        old: Map(Int, Int)
        sum(old)
    "#};
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, original).expect("start the map cell");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 43);
    live.reload_text(&mut ctx, MAIN_BRANCH, fewer_writers)
        .expect("inherit the map after removing an entry writer");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 43);
    live.reload_text(&mut ctx, MAIN_BRANCH, load)
        .expect("load the retired map cell");
    assert_eq!(drive_main_int(&mut ctx, &mut live), 43);
}

#[test]
fn a_transactional_reload_keeps_the_exact_sum_of_committed_values() {
    let program = indoc! {r#"
        pool: Cell(Int) := 9223372036854775807
        for r in [z for z in source1() if z > THRESHOLD]:
            with begin():
                pool := pool + r
        await_final(pool)
    "#};
    let value = int_value_across_a_reload_over_a_live_source(
        &program.replace("THRESHOLD", "0"),
        &program.replace("THRESHOLD", "1"),
        &[1],
        &[2],
    );
    assert_eq!(value, cambra::int::Int::from((1_u64 << 63) + 2));
}

#[test]
fn a_reload_waits_for_a_whole_transaction_cell_before_resuming_its_writer() {
    use cambra::ccl::Type;
    use cambra::interpreter::{BaseType, Extent, Predicate, TestDataSource};

    let text = indoc! {"
        out = test_sink()
        stock: Cell({a: Int, b: Int}) := (a=10, b=sum(source1()))
        for x in [1]:
            with begin():
                stock.a := stock.a + x
        last = await_final(stock)
        out << last.a + last.b
    "};
    let mut ctx = GlobalContext::default();
    let out = ctx.register_test_sink("out");
    let seed = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(seed.clone());
    let mut live = LiveProgram::start_text(&mut ctx, text).unwrap();
    run_to_idle(&mut live, 1);
    assert!(
        live.held_state(MAIN_BRANCH).unwrap().is_empty(),
        "a partial initializer supplies no cell to reload"
    );
    live.reload_text(&mut ctx, MAIN_BRANCH, &text.replace("+ x", "+ x + 1"))
        .unwrap();
    {
        let mut seed = seed.write().unwrap_or_else(PoisonError::into_inner);
        seed.add_data(&[(Value::UInt(0), Value::int(20))]);
        seed.set_yield_predicate(Predicate::True);
    }
    run_to_idle(&mut live, 1);
    assert_eq!(
        out.value().unwrap().as_function()[0].output,
        Value::int(32),
        "the edited writer processes the waiting item once"
    );
}

/// A program keeping the materialized view `total` over `qty`, which one transaction writes and
/// reads: a view nothing calls is dropped.
const VIEW_OVER_QTY: &str = indoc! {r#"
    qty: Cell(Map(String, Int)) := box(map([("btc", 2)]))
    @Materialize
    def total() => Int requires Transaction:
        sum([q for q in values(qty)])
    for c in [1]:
        with begin():
            qty["sol"] := 3
            _ = total()
    await_final(qty)
"#};

/// The value the running program holds for the variable whose path renders `path`.
fn held_at(live: &LiveProgram, path: &str) -> Option<Value> {
    live.held_state(MAIN_BRANCH)
        .expect("the main branch")
        .into_iter()
        .find(|(p, _)| p.to_string() == path)
        .map(|(_, v)| v)
}

/// A view's cell carries across a reload that leaves the view's definition unchanged, and a
/// version that drops the view drops its cell without refusing: the cell holds only what its
/// source determines.
#[test]
fn a_view_carries_unchanged_and_may_be_dropped() {
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, VIEW_OVER_QTY).expect("v1 compiles");
    let _ = drive_main_map(&mut ctx, &mut live);
    assert_eq!(held_at(&live, "`total`.`total'0`"), Some(Value::int(5)));

    live.reload_text(&mut ctx, MAIN_BRANCH, VIEW_OVER_QTY)
        .expect("an unchanged view carries");
    let _ = drive_main_map(&mut ctx, &mut live);
    assert_eq!(held_at(&live, "`total`.`total'0`"), Some(Value::int(5)));

    let dropped = VIEW_OVER_QTY.replace("@Materialize\n", "");
    live.reload_text(&mut ctx, MAIN_BRANCH, &dropped)
        .expect("a version may drop a view");
    let _ = drive_main_map(&mut ctx, &mut live);
    assert_eq!(held_at(&live, "`total`.`total'0`"), None);
}

/// A view a version adds, or whose definition it changes, over a cell holding state would
/// start from the definition over the cell's initial value, so the reload is refused. The
/// hidden cell's seed holds the source's initial value, so changing that value changes the
/// view's cells too.
#[rstest]
#[case::added(VIEW_OVER_QTY.replace("@Materialize\n", ""), VIEW_OVER_QTY.to_string())]
#[case::changed(
    VIEW_OVER_QTY.to_string(),
    VIEW_OVER_QTY.replace("sum([q for q in", "sum([q * 10 for q in")
)]
#[case::source_initial_value(
    VIEW_OVER_QTY.to_string(),
    VIEW_OVER_QTY.replace(r#"("btc", 2)"#, r#"("btc", 4)"#)
)]
fn a_view_added_or_changed_over_held_state_is_refused(#[case] v1: String, #[case] v2: String) {
    let mut ctx = GlobalContext::default();
    let mut live = LiveProgram::start_text(&mut ctx, &v1).expect("v1 compiles");
    let _ = drive_main_map(&mut ctx, &mut live);
    let rendered = match live.reload_text(&mut ctx, MAIN_BRANCH, &v2) {
        Ok(_) => panic!("`qty` holds state the view's cells would not start from"),
        Err(errors) => format!("{errors:?}"),
    };
    assert!(
        rendered.contains(
            "this version adds the materialized view `total`, or changes its definition, over \
             `qty`, which holds state"
        ),
        "the refusal names the view and the cell, got {rendered}",
    );
}

/// A successful swap preserves both the state and the last accepted position.
/// The second writer finishes before the first batch, and the source stays open across the swap.
#[rstest::rstest]
#[case::direct("", 1)]
#[case::coordinated("other: Cell(Int) := 0\nwith begin():\n    other += 1\n", 2)]
fn realm_clock_a_resumed_history_continues_after_the_last_commit(
    #[case] other: &str,
    #[case] first: u64,
) {
    use cambra::ccl::Type;
    use cambra::interpreter::{BaseType, Extent, Predicate, TestDataSource};
    let text = format!(
        "{other}{}",
        indoc! {"
        out = test_sink()
        a: Cell(Int) := 10
        for x in source1():
            with begin():
                a += x
        for v in history(a):
            out << v
    "}
    );
    let mut ctx = GlobalContext::default();
    let out = ctx.register_test_sink("out");
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let mut live = LiveProgram::start_text(&mut ctx, &text).unwrap();
    run_to_idle(&mut live, 1);
    let deliver = |i: u64| {
        let mut input = src.write().unwrap_or_else(PoisonError::into_inner);
        input.add_data(&[(Value::UInt(i), Value::int(2))]);
        input.set_yield_predicate(Predicate::at_or_below(Value::UInt(i)));
    };
    let seen = || {
        let Value::Function(entries) = out.written_so_far().unwrap() else {
            panic!("keyed deliveries")
        };
        entries
            .into_iter()
            .map(|entry| (entry.input, entry.output))
            .collect::<Vec<_>>()
    };
    deliver(0);
    run_to_idle(&mut live, 1);
    assert_eq!(seen(), [(Value::UInt(first), Value::int(12))]);
    live.reload_text(&mut ctx, MAIN_BRANCH, &text.replace("a += x", "a += 2 * x"))
        .unwrap();
    run_to_idle(&mut live, 1);
    assert_eq!(seen(), [(Value::UInt(first), Value::int(12))]);
    deliver(1);
    run_to_idle(&mut live, 1);
    assert_eq!(
        seen(),
        [
            (Value::UInt(first), Value::int(12)),
            (Value::UInt(first + 1), Value::int(16))
        ]
    );
}

/// A whole collection sent as one value still needs its first write after the first
/// input batch. A kept clock keeps serving it. An unsafe edit must leave it intact.
#[test]
fn realm_clock_retains_unread_history_on_reload() {
    use cambra::ccl::Type;
    use cambra::interpreter::{BaseType, Extent, Predicate, TestDataSource};
    let code = indoc! {"
        out = test_sink()
        a: Cell(Int) := 10
        b: Cell(Int) := 0
        with begin():
            b += 1
        for x in source1():
            with begin():
                a += x
        out << (history(a), await_final(b))
    "};
    let mut ctx = GlobalContext::default();
    let out = ctx.register_test_sink("out");
    let src = TestDataSource::new(
        "source1",
        Type::Base(BaseType::Int),
        Extent::Base(BaseType::Int),
    );
    ctx.register_source(src.clone());
    let mut live = LiveProgram::start_text(&mut ctx, code).unwrap();
    run_to_idle(&mut live, 1);
    let deliver = |at: u64, complete: Predicate| {
        let mut input = src.write().unwrap_or_else(PoisonError::into_inner);
        input.add_data(&[(Value::UInt(at), Value::int(2))]);
        input.set_yield_predicate(complete);
    };
    deliver(0, Predicate::at_or_below(Value::UInt(0)));
    run_to_idle(&mut live, 1);
    live.reload_text(&mut ctx, MAIN_BRANCH, code)
        .expect("an unchanged clock can be kept");
    run_to_idle(&mut live, 1);
    let err = live
        .reload_text(&mut ctx, MAIN_BRANCH, &code.replace("a += x", "a += 2 * x"))
        .err()
        .expect("the first write is still held");
    assert!(
        format!("{err:?}").contains("unread cell history"),
        "{err:?}"
    );
    deliver(1, Predicate::True);
    run_to_idle(&mut live, 1);
    let Value::Function(entries) = out.value().unwrap() else {
        panic!("one tuple")
    };
    assert_eq!(entries.len(), 1);
    let Value::Record(fields) = &entries[0].output else {
        panic!("a tuple")
    };
    let Value::Function(history) = &fields["_0"] else {
        panic!("a history")
    };
    assert_eq!(
        history
            .iter()
            .map(|row| (row.input.clone(), row.output.clone()))
            .collect::<Vec<_>>(),
        [
            (Value::UInt(2), Value::int(12)),
            (Value::UInt(3), Value::int(14))
        ]
    );
    assert_eq!(fields["_1"], Value::int(1));
}

/// The history is still held when the target has only the seed. An unchanged producer can
/// serve it after handover, but changing the source writer would throw that position away.
#[test]
fn a_deferred_deadline_keeps_the_pending_source_history_on_reload() {
    use cambra::ccl::Type;
    use cambra::interpreter::{BaseType, Extent, Predicate, TestDataSource};
    let code = indoc! {"
        import std::time
        import std::txn
        type Audit = {}
        instance txn::Realm(Audit)
        out = test_sink()
        orders: Cell(Map(Int, Int)) := box(map([(1,4)]))
        @Materialize(realm=Audit, delay=time::days(1))
        def total() => Int requires Transaction:
            sum(values(orders))
        for x in source1():
            with begin():
                orders[1] := x
        for x in source2():
            with begin(Audit):
                out << (total() + x,source_version(total))
    "};
    let mut ctx = GlobalContext::default();
    let out = ctx.register_test_sink("out");
    let input =
        |name| TestDataSource::new(name, Type::Base(BaseType::Int), Extent::Base(BaseType::Int));
    let writes = input("source1");
    let requests = input("source2");
    ctx.register_source(writes.clone());
    ctx.register_source(requests.clone());
    let mut live = LiveProgram::start_text(&mut ctx, code).unwrap();
    {
        let mut send = writes.write().unwrap_or_else(PoisonError::into_inner);
        send.add_data(&[(Value::UInt(0), Value::int(9))]);
        send.set_yield_predicate(Predicate::at_or_below(Value::UInt(0)));
    }
    run_to_idle(&mut live, 1);
    live.reload_text(&mut ctx, MAIN_BRANCH, code)
        .expect("the clock and its publication survive");
    run_to_idle(&mut live, 1);
    let changed = code.replace("orders[1] := x", "orders[1] := 2 * x");
    let error = live
        .reload_text(&mut ctx, MAIN_BRANCH, &changed)
        .err()
        .expect("the writer still has an undelivered change");
    assert!(
        format!("{error:?}").contains("unread cell history"),
        "{error:?}"
    );
    {
        let mut send = requests.write().unwrap_or_else(PoisonError::into_inner);
        send.add_data(&[(Value::UInt(0), Value::int(0))]);
        send.set_yield_predicate(Predicate::True);
    }
    run_to_idle(&mut live, 1);
    let Value::Function(rows) = out.value().unwrap() else {
        panic!("expected an answer")
    };
    assert_eq!(rows.len(), 1);
    let Value::Record(answer) = &rows[0].output else {
        panic!("expected one pair")
    };
    assert_eq!(answer["_0"], Value::int(4));
    assert_eq!(answer["_1"], Value::UInt(0));
}
