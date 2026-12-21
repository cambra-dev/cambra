//! Running a program a test talks to, and talking to it.
//!
//! HTTP clients shared by executable and in-process tests. The in-process tests also
//! use a scheduler pump and a live program for direct control and state assertions.

use std::sync::PoisonError;
use std::{
    io::{BufRead, BufReader, Read, Write},
    net::TcpStream,
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

use cambra::ccl::load::LoadedProgram;
use cambra::{
    ccl::context::{CompileResultExt, GlobalContext},
    live_program::LiveProgram,
};

// ---------------------------------------------------------------------------
// Sink programs (HTTP, etc.)
// ---------------------------------------------------------------------------

/// Start `source` as a [`LiveProgram`], for a test that replaces it with
/// another version.
///
/// The program and its context must live together for [`LiveProgram::reload`].
pub fn start_sink(source: &str) -> (GlobalContext, LiveProgram) {
    let mut ctx = GlobalContext::default();
    let loaded = LoadedProgram::test(source);
    let program = LiveProgram::start(&mut ctx, &loaded).unwrap_or_render(&loaded);
    (ctx, program)
}

/// Port allocation for the `{PORT}` placeholder in sink programs.  Lives in the
/// library, under `cfg(test)`, so this module and `tests/it/http_server.rs`
/// share one implementation — see [`reserve_test_port`] for why the naive
/// "bind `:0` and close" allocator is not safe here.
pub use cambra::interpreter::http_server::reserve_test_port;

/// Wait for `port` to stop accepting connections.
///
/// Releasing a port is not synchronous with the reload that stopped serving it:
/// dropping the last handle unblocks the dispatcher thread, and the socket closes
/// when that thread notices. The contract is that the port *is* released, not that
/// it is released before `reload` returns.
pub(crate) fn assert_port_released(port: u16) {
    let deadline = Instant::now() + Duration::from_secs(5);
    while TcpStream::connect(("127.0.0.1", port)).is_ok() {
        assert!(
            Instant::now() < deadline,
            "port {port} is still accepting connections after its last route went",
        );
        thread::sleep(Duration::from_millis(20));
    }
}

pub fn http_socket(port: u16) -> TcpStream {
    let timeout = Duration::from_secs(5);
    let stream = TcpStream::connect_timeout(&([127, 0, 0, 1], port).into(), timeout).unwrap();
    stream.set_read_timeout(Some(timeout)).unwrap();
    stream.set_write_timeout(Some(timeout)).unwrap();
    stream
}

/// Read a chunk before sending the next request. Reading through EOF instead
/// would let a server buffering the entire response pass this test.
pub struct EventStream(BufReader<TcpStream>);
impl EventStream {
    pub fn at(port: u16, path: &str) -> Self {
        let mut socket = http_socket(port);
        write!(
            socket,
            "GET {path} HTTP/1.1\r\nHost: localhost\r\n\
             Accept: text/event-stream\r\nConnection: close\r\n\r\n"
        )
        .unwrap();
        let mut input = BufReader::new(socket);
        let mut head = String::new();
        while !head.ends_with("\r\n\r\n") {
            assert_ne!(input.read_line(&mut head).unwrap(), 0, "{head}");
        }
        assert!(head.starts_with("HTTP/1.1 200 OK\r\n"), "{head}");
        assert!(
            head.to_lowercase()
                .contains("content-type: text/event-stream; charset=utf-8\r\n"),
            "{head}"
        );
        assert!(!head.to_lowercase().contains("access-control-allow-origin:"));
        assert!(
            head.to_lowercase()
                .contains("transfer-encoding: chunked\r\n")
        );
        assert!(!head.to_lowercase().contains("content-length:"));
        Self(input)
    }
}

impl Iterator for EventStream {
    type Item = String;

    fn next(&mut self) -> Option<String> {
        loop {
            let mut size = String::new();
            self.0.read_line(&mut size).unwrap();
            let n = usize::from_str_radix(size.trim(), 16).unwrap();
            let mut bytes = vec![0; n + 2];
            self.0.read_exact(&mut bytes).unwrap();
            assert_eq!(&bytes[n..], b"\r\n");
            if n == 0 {
                return None;
            }
            let event = std::str::from_utf8(&bytes[..n]).unwrap();
            if !event.starts_with(':') {
                return Some(event.to_owned());
            }
        }
    }
}

/// Send a raw HTTP/1.1 GET request and return the response body.  Uses a
/// plain `TcpStream` so we don't need an HTTP-client crate as a dev
/// dependency.
pub fn http_get(port: u16, path: &str) -> String {
    let request =
        format!("GET {path} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nConnection: close\r\n\r\n");
    raw_http(port, &request)
}

/// Send a raw HTTP/1.1 POST with `body` and return the response body.
pub fn http_post(port: u16, path: &str, body: &str) -> String {
    let request = format!(
        "POST {path} HTTP/1.1\r\n\
         Host: 127.0.0.1:{port}\r\n\
         Content-Length: {len}\r\n\
         Connection: close\r\n\
         \r\n\
         {body}",
        len = body.len(),
    );
    raw_http(port, &request)
}

pub fn raw_http(port: u16, request: &str) -> String {
    raw_http_response(port, request)
        .split_once("\r\n\r\n")
        .map(|(_, body)| body.to_string())
        .unwrap_or_default()
}

/// Send `request` and return the response, including its status line and headers.
/// The body has its HTTP transfer framing removed.
///
/// [`raw_http`] answers with the body, which is what a test about a program's
/// output wants. Use this one where the status code is the contract — the control
/// port distinguishes an accepted request from a rejected one by status, and a
/// body-only reading cannot tell them apart.
pub fn raw_http_response(port: u16, request: &str) -> String {
    let timeout = Duration::from_secs(20);
    let mut stream = TcpStream::connect_timeout(&([127, 0, 0, 1], port).into(), timeout)
        .expect("failed to connect to test server");
    stream
        .set_read_timeout(Some(timeout))
        .expect("bounded HTTP read");
    stream
        .set_write_timeout(Some(timeout))
        .expect("bounded HTTP write");
    stream
        .write_all(request.as_bytes())
        .expect("failed to write HTTP request");
    stream.flush().unwrap();
    let mut raw = Vec::new();
    stream
        .read_to_end(&mut raw)
        .expect("failed to read HTTP response");
    decode_response(raw)
}

/// Large inspector snapshots use chunked transfer encoding. Decode before converting to UTF-8:
/// a chunk boundary may lie inside a character.
fn decode_response(raw: Vec<u8>) -> String {
    let body_at = raw
        .windows(4)
        .position(|bytes| bytes == b"\r\n\r\n")
        .expect("HTTP response headers")
        + 4;
    let head = std::str::from_utf8(&raw[..body_at]).expect("HTTP headers are text");
    let chunked = head.lines().any(|line| {
        line.split_once(':').is_some_and(|(name, value)| {
            name.eq_ignore_ascii_case("Transfer-Encoding")
                && value.trim().eq_ignore_ascii_case("chunked")
        })
    });
    if !chunked {
        return String::from_utf8(raw).expect("HTTP response is text");
    }
    let mut decoded = raw[..body_at].to_vec();
    let mut chunks = &raw[body_at..];
    loop {
        let end = chunks
            .windows(2)
            .position(|bytes| bytes == b"\r\n")
            .expect("chunk size line");
        let line = std::str::from_utf8(&chunks[..end]).expect("chunk size is text");
        let size = usize::from_str_radix(line.split(';').next().unwrap().trim(), 16)
            .expect("hexadecimal chunk size");
        if size == 0 {
            break;
        }
        let (data, rest) = chunks[end + 2..].split_at(size);
        decoded.extend_from_slice(data);
        chunks = rest.strip_prefix(b"\r\n").expect("chunk terminator");
    }
    String::from_utf8(decoded).expect("HTTP response is text")
}

#[test]
fn chunked_response_can_split_a_utf8_character() {
    let encoded =
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\n\xc3\r\n1\r\n\xa9\r\n0\r\n\r\n";
    assert_eq!(
        decode_response(encoded.to_vec()),
        "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\né",
    );
}

/// Run `program` until `rx` delivers a value or `timeout` elapses.
/// The observer checks the response channel at drained dispatcher boundaries.
pub fn drive_until<T>(
    program: &mut impl DispatchProgram,
    rx: &mpsc::Receiver<T>,
    timeout: Duration,
) -> T {
    drive_until_named(program, rx, timeout, "sink response")
}

pub fn drive_until_named<T>(
    program: &mut impl DispatchProgram,
    rx: &mpsc::Receiver<T>,
    timeout: Duration,
    what: &'static str,
) -> T {
    let mut response = Response {
        rx,
        deadline: Instant::now() + timeout,
        timeout,
        what,
        value: None,
    };
    program.dispatch(&mut response);
    response
        .value
        .expect("the program stays live until its response")
}

/// Run available work and pause at the first drained boundary.
pub fn dispatch_until_idle(program: &mut impl DispatchProgram) {
    struct Pause;
    impl cambra::interpreter::dispatcher::RunObserver for Pause {
        fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
            std::ops::ControlFlow::Break(())
        }
    }
    program.dispatch(&mut Pause);
}

pub trait DispatchProgram {
    fn dispatch(&mut self, observer: &mut dyn cambra::interpreter::dispatcher::RunObserver);
}

impl DispatchProgram for cambra::ccl::context::CompiledProgram {
    fn dispatch(&mut self, observer: &mut dyn cambra::interpreter::dispatcher::RunObserver) {
        let mut targets = cambra::interpreter::dispatcher::Targets::default();
        targets.add_sinks(self);
        targets
            .run(1, observer)
            .unwrap_or_else(|why| panic!("sink program dispatches: {why}"));
    }
}

struct IgnoreMain;
impl cambra::interpreter::DataSink for IgnoreMain {
    fn process(&self, _: &cambra::interpreter::Tile) {}
}

impl DispatchProgram for LiveProgram {
    fn dispatch(&mut self, observer: &mut dyn cambra::interpreter::dispatcher::RunObserver) {
        self.run(1, &|_| std::sync::Arc::new(IgnoreMain), observer)
            .unwrap_or_else(|why| panic!("live program dispatches: {why}"));
    }
}

struct Response<'a, T> {
    rx: &'a mpsc::Receiver<T>,
    deadline: Instant,
    timeout: Duration,
    what: &'static str,
    value: Option<T>,
}

impl<T> cambra::interpreter::dispatcher::RunObserver for Response<'_, T> {
    fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
        match self.rx.recv_timeout(Duration::from_millis(10)) {
            Ok(value) => {
                self.value = Some(value);
                std::ops::ControlFlow::Break(())
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {
                assert!(
                    Instant::now() < self.deadline,
                    "timed out after {:?} waiting for {}",
                    self.timeout,
                    self.what
                );
                std::ops::ControlFlow::Continue(())
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                panic!("request thread dropped the channel without sending a response")
            }
        }
    }
}

/// Run `requests` on a client thread and pump the scheduler until they finish.
///
/// [`drive_until`] with the channel and the thread it always comes with: a
/// request blocks on a response the scheduler has not computed yet, so the
/// requests have to run somewhere other than the thread doing the driving.
pub fn exchange<T, F>(program: &mut impl DispatchProgram, requests: F) -> T
where
    T: Send + 'static,
    F: FnOnce() -> T + Send + 'static,
{
    let (tx, rx) = mpsc::channel::<T>();
    thread::spawn(move || tx.send(requests()).unwrap());
    drive_until(program, &rx, Duration::from_secs(5))
}

/// A compiled program driven to a drained boundary, with its observed main output retained.
/// Releasing the observation drops it from the test's view; the dispatcher owns graph releases.
pub struct ProgramRunner {
    program: cambra::ccl::context::CompiledProgram,
    root: std::sync::Arc<
        std::sync::RwLock<Option<Box<dyn cambra::interpreter::tile_operators::TileProducer>>>,
    >,
    tiling: cambra::interpreter::Tiling,
    output: std::sync::Arc<ObservedMain>,
}

struct ObservedMain(std::sync::Mutex<Option<cambra::interpreter::Tile>>);
impl cambra::interpreter::DataSink for ObservedMain {
    fn process(&self, tile: &cambra::interpreter::Tile) {
        let mut held = self.0.lock().unwrap();
        match held.as_mut() {
            Some(held) => held.merge(tile.clone()),
            None => *held = Some(tile.clone()),
        }
    }
}

impl ProgramRunner {
    pub fn new(mut program: cambra::ccl::context::CompiledProgram) -> Self {
        let producer = program
            .main_mut()
            .expect("a main output")
            .producer
            .take()
            .expect("an unrun main");
        let tiling = producer.tiling().clone();
        Self {
            program,
            root: std::sync::Arc::new(std::sync::RwLock::new(Some(producer))),
            tiling,
            output: std::sync::Arc::new(ObservedMain(std::sync::Mutex::new(None))),
        }
    }

    /// Inspect available values without advancing a pipeline breaker.
    pub fn tiling(&self) -> &cambra::interpreter::Tiling {
        &self.tiling
    }

    pub fn discard_observed(&mut self, guard: cambra::interpreter::TileGuard) {
        if let Some(tile) = self.output.0.lock().unwrap().as_mut() {
            tile.remove_guarded(guard);
        }
    }

    pub fn inspect(&self) -> cambra::pretty_tree::InspectNode {
        self.root
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .unwrap()
            .inspect(&cambra::pretty_graph::VizOptions::default())
    }

    pub fn run(&mut self) -> cambra::interpreter::Tile {
        struct Pause;
        impl cambra::interpreter::dispatcher::RunObserver for Pause {
            fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
                std::ops::ControlFlow::Break(())
            }
        }
        if !self
            .root
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .unwrap()
            .obsolete_guard()
            .is_universal()
        {
            let mut targets = cambra::interpreter::dispatcher::Targets::default();
            targets.add_sinks(&self.program);
            targets.add_main(&self.program, self.root.clone(), self.output.clone());
            targets.run(1, &mut Pause).expect("the program dispatches");
        }
        self.output
            .0
            .lock()
            .unwrap()
            .clone()
            .unwrap_or_else(|| self.tiling.empty_tile())
    }
}

/// Run a selected branch to a drained boundary and observe this run's emitted main tiles.
pub fn run_branch_to_idle(live: &mut LiveProgram, name: &str) -> cambra::interpreter::Tile {
    struct Pause;
    impl cambra::interpreter::dispatcher::RunObserver for Pause {
        fn drained(&mut self, _: bool) -> std::ops::ControlFlow<()> {
            std::ops::ControlFlow::Break(())
        }
    }
    let tiling = live
        .main_producer_mut(name)
        .expect("the branch has main")
        .tiling()
        .clone();
    let output = std::sync::Arc::new(ObservedMain(std::sync::Mutex::new(None)));
    live.run_branch(name, 1, &|_| output.clone(), &mut Pause)
        .expect("the branch dispatches");
    output
        .0
        .lock()
        .unwrap()
        .clone()
        .unwrap_or_else(|| tiling.empty_tile())
}

/// Deliver a decided source prefix while leaving the stream open for later batches.
pub trait PublishRows {
    fn publish_rows(&mut self, rows: &[(cambra::interpreter::Value, cambra::interpreter::Value)]);
}
impl PublishRows for cambra::interpreter::TestDataSource {
    fn publish_rows(&mut self, rows: &[(cambra::interpreter::Value, cambra::interpreter::Value)]) {
        use cambra::interpreter::{DataSourceDomainExtentImpl, Predicate, Value};
        self.add_data(rows);
        if let Some(last) = rows
            .iter()
            .filter_map(|(key, _)| match key {
                Value::UInt(n) => Some(*n),
                _ => None,
            })
            .max()
        {
            self.set_yield_predicate(
                self.get_yield_predicate()
                    .union(&Predicate::at_or_below(Value::UInt(last))),
            );
        }
    }
}
