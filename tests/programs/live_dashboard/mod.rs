//! A meter reading replaces the previous reading of that meter. Observe every
//! update while the next line of input is still undecided.

use super::common::with_port;
use super::serving::{EventStream, assert_port_released, dispatch_until_idle, reserve_test_port};
use cambra::{
    ccl::{
        context::{CompileResultExt, GlobalContext},
        load::LoadedProgram,
    },
    interpreter::{StdinDataSource, StdinMessage},
    live_program::LiveProgram,
};
use std::{
    collections::HashMap,
    sync::{Arc, RwLock, mpsc},
};

#[test]
fn every_reading_publishes_the_current_positive_load() {
    let port = reserve_test_port();
    let source = with_port(include_str!("program.cambra"), port);
    let loaded = LoadedProgram::test(source);
    let (sender, receiver) = mpsc::channel();
    let mut ctx = GlobalContext::for_sinks();
    ctx.register_source(Arc::new(RwLock::new(StdinDataSource::reading(receiver))));
    let mut live = LiveProgram::start(&mut ctx, &loaded).unwrap_or_render(&loaded);
    let mut stream = EventStream::at(port, "/load");
    let mut readings = HashMap::new();
    for (i, (id, value)) in [
        ("hall", Some(10)),
        ("lab", Some(7)),
        ("hall", Some(12)),
        ("shed", Some(-3)),
        ("hall", Some(0)),
        ("shed", Some(4)),
        ("shed", Some(4)),
        ("lab", None),
        ("absent", None),
        ("shed", None),
        ("hall", Some(5)),
    ]
    .into_iter()
    .enumerate()
    {
        let line = match value {
            Some(watts) => {
                readings.insert(id, watts);
                format!("meter={id}&watts={watts}")
            }
            None => {
                readings.remove(id);
                format!("meter={id}&op=remove")
            }
        };
        sender.send(StdinMessage::Line(line.into())).unwrap();
        dispatch_until_idle(&mut live);
        let positive = readings.values().copied().filter(|w| *w > 0);
        let row = format!(
            "data: {} {} {}\n\n",
            i + 1,
            positive.clone().count(),
            positive.sum::<i32>()
        );
        assert_eq!(stream.next(), Some(row), "after edit {}", i + 1);
    }
    sender.send(StdinMessage::Eof).unwrap();
    dispatch_until_idle(&mut live);
    drop((live, ctx));
    assert_port_released(port);
    assert_eq!(stream.next(), None);
}
