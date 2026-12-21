//! A move transfers one player between zones. Recompute all zone totals
//! independently, including the difference between an empty zone and zero power.

use super::common::with_port;
use super::serving::{
    assert_port_released, exchange, http_get, http_post, reserve_test_port, start_sink,
};
use std::collections::HashMap;

#[test]
fn power_moves_with_the_player_and_the_last_departure_removes_the_zone() {
    let port = reserve_test_port();
    let source = with_port(include_str!("program.cambra"), port);
    let (ctx, mut live) = start_sink(&source);
    let mut players = HashMap::new();
    for (id, edit) in [
        ("fox", Some(("lake", 4))),
        ("owl", Some(("lake", 3))),
        ("cat", Some(("hill", 0))),
        ("fox", Some(("hill", 4))),
        ("fox", Some(("hill", 7))),
        ("owl", Some(("hill", 3))),
        ("fox", Some(("lake", 2))),
        ("owl", None),
        ("owl", None),
        ("cat", None),
        ("fox", None),
        ("owl", Some(("hill", 8))),
    ] {
        let (form, position) = match edit {
            Some((zone, power)) => {
                players.insert(id, (zone, power));
                (
                    format!("player={id}&zone={zone}&power={power}"),
                    format!("{zone} {power}\n"),
                )
            }
            None => {
                players.remove(id);
                (format!("player={id}&op=leave"), "- 0\n".to_owned())
            }
        };
        let mut power_by_zone = HashMap::<_, i32>::new();
        for &(zone, power) in players.values() {
            *power_by_zone.entry(zone).or_default() += power;
        }
        exchange(&mut live, move || {
            assert_eq!(http_post(port, "/move", &form), "ok\n");
            assert_eq!(
                http_get(port, &format!("/player?id={id}")),
                position,
                "{form}"
            );
            for zone in ["lake", "hill"] {
                let expected = power_by_zone
                    .get(zone)
                    .map_or_else(|| "empty\n".to_owned(), |n| format!("{n}\n"));
                assert_eq!(
                    http_get(port, &format!("/zone?name={zone}")),
                    expected,
                    "{form} in {zone}"
                );
            }
        });
    }
    drop((live, ctx));
    assert_port_released(port);
}
