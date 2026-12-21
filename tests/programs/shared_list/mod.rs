//! Two editors replace tasks by ID. Compute the front of each lane from the
//! current task rows after every edit, including the losing side of a move.

use super::common::with_port;
use super::serving::{
    assert_port_released, exchange, http_get, http_post, reserve_test_port, start_sink,
};
use std::collections::HashMap;

#[test]
fn the_next_task_tracks_rank_ties_completion_and_moves() {
    let port = reserve_test_port();
    let source = with_port(include_str!("program.cambra"), port);
    let (ctx, mut live) = start_sink(&source);
    let mut tasks = HashMap::new();
    for (id, edit) in [
        ("tea", Some(("home", 2, "ann"))),
        ("milk", Some(("home", 2, "bo"))),
        ("tea", Some(("home", 1, "bo"))),
        ("tea", Some(("work", 3, "ann"))),
        ("milk", Some(("home", 0, "ann"))),
        ("rice", Some(("work", 2, "bo"))),
        ("milk", Some(("work", 2, "bo"))),
        ("milk", None),
        ("milk", None),
        ("rice", Some(("work", 5, "ann"))),
        ("tea", None),
        ("rice", Some(("work", -1, "bo"))),
    ] {
        let (form, detail) = match edit {
            Some((lane, rank, editor)) => {
                tasks.insert(id, (lane, rank));
                (
                    format!("id={id}&lane={lane}&rank={rank}&by={editor}"),
                    format!("{lane} {rank} {editor}\n"),
                )
            }
            None => {
                tasks.remove(id);
                (format!("id={id}&op=remove"), "- 0 -\n".to_owned())
            }
        };
        let heads = ["home", "work"].map(|lane| {
            let next = tasks
                .iter()
                .filter(|(_, (at, rank))| *at == lane && *rank > 0)
                .map(|(key, (_, rank))| (*rank, *key))
                .min();
            let expected = next.map_or_else(
                || "0 -\n".to_owned(),
                |(rank, key)| format!("{rank} {key}\n"),
            );
            (lane, expected)
        });
        exchange(&mut live, move || {
            assert_eq!(http_post(port, "/edit", &form), "ok\n");
            assert_eq!(http_get(port, &format!("/task?id={id}")), detail, "{form}");
            for (lane, expected) in heads {
                assert_eq!(
                    http_get(port, &format!("/next?lane={lane}")),
                    expected,
                    "{form} in {lane}"
                );
            }
        });
    }
    drop((live, ctx));
    assert_port_released(port);
}
