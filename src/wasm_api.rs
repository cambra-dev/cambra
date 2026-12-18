//! The compiler and runtime as a WebAssembly module (`wasm32-unknown-unknown`).
//!
//! The module is [`crate::embed`] behind one exported function. The host calls
//! [`cambra_call`] with a JSON request and reads back a JSON response; a request names an
//! operation of `embed` and a response carries its answer. `guide/wasm/cambra.mjs` is the host
//! side, and `guide/wasm/README.md` states the request and response of each operation.
//!
//! # Memory
//!
//! Text crosses the boundary as UTF-8 bytes in the module's memory. The host writes a request
//! into a buffer from [`cambra_alloc`] and frees it with [`cambra_free`]. A response is a
//! 4-byte little-endian length and that many bytes, which the host frees with `cambra_free` at
//! the length plus four.
//!
//! # The solver
//!
//! Z3 is C++, and this target links none, so the module imports its solver. The host holds a
//! Z3 built for WebAssembly and gives the module three functions over it: `cambra_z3_new`
//! makes a context and answers its handle, `cambra_z3_eval` evaluates SMT-LIB text on one and
//! `cambra_z3_drop` deletes one. The scripts are the ones the native build hands its linked Z3
//! (`src/ccl/infer/solver/smt.rs`, "The solver"), so a host that links the same Z3 release
//! decides every query as the native compiler does.
//!
//! A host with no solver answers handle 0 from `cambra_z3_new`. Every query is then undecided,
//! and the type checker refuses a refinement edge that only the solver would prove.
//!
//! The `solverAnswers` request hands the module Z3's recorded output for a set of scripts,
//! and the module answers a recorded script itself. The guide ships the records of its own
//! programs (`guide/wasm/solver-answers.json`), so a page compiles them before any solver has
//! loaded, and in a host with none.
//!
//! `cambra_z3_eval` answers through [`cambra_host_text`]: the host asks it for a buffer, writes
//! Z3's output or its error message there, and returns 0 for output and 1 for an error.
//!
//! # Panics
//!
//! This target aborts on a panic, which the host sees as a trap. The panic hook keeps the
//! message, and [`cambra_panic_message`] answers it after the trap. The module's state is then
//! whatever the panic left, so the host instantiates the module again before its next call.

use std::cell::RefCell;
use std::collections::HashMap;

use serde::Deserialize;
use serde_json::{Value as Json, json};

use crate::embed::{self, Failure, Session};

#[link(wasm_import_module = "env")]
unsafe extern "C" {
    fn cambra_z3_new() -> u32;
    fn cambra_z3_eval(handle: u32, script: *const u8, len: usize) -> u32;
    fn cambra_z3_drop(handle: u32);
    /// Milliseconds since the Unix epoch.
    fn cambra_now() -> f64;
}

thread_local! {
    /// The text the host last wrote through [`cambra_host_text`].
    static HOST_TEXT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static SESSIONS: RefCell<HashMap<u32, Session>> = RefCell::new(HashMap::new());
    static NEXT_SESSION: RefCell<u32> = const { RefCell::new(1) };
    static PANIC: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

/// A new solver context in the host.
pub(crate) fn z3_new() -> u32 {
    // SAFETY: the import takes no pointer.
    unsafe { cambra_z3_new() }
}

/// Z3's output for `script` on the host's context `handle`, or its error message.
pub(crate) fn z3_eval(handle: u32, script: &str) -> Result<String, String> {
    // A host that answers without writing leaves no text, in place of the last query's.
    HOST_TEXT.with(|text| text.borrow_mut().clear());
    // SAFETY: the host reads `len` bytes at `script` during the call and keeps no pointer.
    let failed = unsafe { cambra_z3_eval(handle, script.as_ptr(), script.len()) } != 0;
    let text = HOST_TEXT.with(|text| String::from_utf8_lossy(&text.borrow()).into_owned());
    match failed {
        false => Ok(text),
        true => Err(text),
    }
}

/// Delete the host's context `handle`.
pub(crate) fn z3_drop(handle: u32) {
    // SAFETY: the import takes no pointer.
    unsafe { cambra_z3_drop(handle) }
}

/// The host's wall clock, in nanoseconds since the Unix epoch.
pub(crate) fn now_nanoseconds() -> i64 {
    // SAFETY: the import takes no pointer.
    (unsafe { cambra_now() } * 1e6) as i64
}

/// A buffer of `len` bytes for the host to write a request into.
#[unsafe(no_mangle)]
pub extern "C" fn cambra_alloc(len: usize) -> *mut u8 {
    let mut buffer = vec![0u8; len].into_boxed_slice();
    let pointer = buffer.as_mut_ptr();
    std::mem::forget(buffer);
    pointer
}

/// Free a buffer [`cambra_alloc`] or [`cambra_call`] answered.
///
/// # Safety
///
/// `pointer` and `len` are those of one such buffer, freed once.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cambra_free(pointer: *mut u8, len: usize) {
    // SAFETY: the caller passes a buffer this module allocated as a boxed slice of `len` bytes.
    drop(unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(pointer, len)) });
}

/// A buffer of `len` bytes the host fills with the text an import answers.
#[unsafe(no_mangle)]
pub extern "C" fn cambra_host_text(len: usize) -> *mut u8 {
    HOST_TEXT.with(|text| {
        let mut text = text.borrow_mut();
        text.clear();
        text.resize(len, 0);
        text.as_mut_ptr()
    })
}

/// The message of the panic that trapped the module, as a response buffer, or one of length 0.
#[unsafe(no_mangle)]
pub extern "C" fn cambra_panic_message() -> *mut u8 {
    PANIC.with(|message| respond(&message.borrow()))
}

/// A response buffer holding `bytes`: their length, then the bytes.
fn respond(bytes: &[u8]) -> *mut u8 {
    let mut buffer = Vec::with_capacity(bytes.len() + 4);
    buffer.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    buffer.extend_from_slice(bytes);
    let mut buffer = buffer.into_boxed_slice();
    let pointer = buffer.as_mut_ptr();
    std::mem::forget(buffer);
    pointer
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "camelCase")]
enum Call {
    Run {
        files: HashMap<String, String>,
        root: String,
        #[serde(default)]
        stdin: String,
    },
    Check {
        files: HashMap<String, String>,
        root: String,
    },
    Start {
        files: HashMap<String, String>,
        root: String,
    },
    Request {
        session: u32,
        method: String,
        target: String,
        /// The header fields, in order, each a `[name, value]` pair.
        #[serde(default)]
        headers: Vec<(String, String)>,
        #[serde(default)]
        body: String,
    },
    /// One standard input line, or its end where `line` is absent.
    Stdin {
        session: u32,
        line: Option<String>,
    },
    Reload {
        session: u32,
        files: HashMap<String, String>,
        root: String,
    },
    Stop {
        session: u32,
    },
    /// Z3's recorded answers (`src/ccl/infer/solver/smt.rs`, `answers`), which the module
    /// replays before it asks the host's solver.
    SolverAnswers {
        answers: std::collections::BTreeMap<String, String>,
    },
}

fn files(files: HashMap<String, String>) -> Vec<(String, String)> {
    let mut files: Vec<_> = files.into_iter().collect();
    files.sort();
    files
}

fn failure(failure: Failure) -> Json {
    json!({ "ok": false, "rendered": failure.rendered, "diagnostics": failure.diagnostics })
}

fn with_session(id: u32, f: impl FnOnce(&mut Session) -> Json) -> Json {
    SESSIONS.with(|sessions| match sessions.borrow_mut().get_mut(&id) {
        Some(session) => f(session),
        None => json!({ "ok": false, "rendered": format!("no session {id}"), "diagnostics": [] }),
    })
}

fn answer(call: Call) -> Json {
    match call {
        Call::Run {
            files: f,
            root,
            stdin,
        } => match embed::run(&files(f), &root, &stdin) {
            Ok(outputs) => json!({ "ok": true, "outputs": outputs }),
            Err(e) => failure(e),
        },
        Call::Check { files: f, root } => match embed::check(&files(f), &root) {
            Ok(interface) => json!({ "ok": true, "interface": interface }),
            Err(e) => failure(e),
        },
        Call::Start { files: f, root } => match Session::start(&files(f), &root) {
            Ok(mut session) => {
                let routes: Vec<Json> = session
                    .routes()
                    .into_iter()
                    .map(|(method, path)| json!({ "method": method, "path": path }))
                    .collect();
                let outputs = session.take_printed();
                let id = NEXT_SESSION.with(|next| {
                    let mut next = next.borrow_mut();
                    *next += 1;
                    *next - 1
                });
                SESSIONS.with(|sessions| sessions.borrow_mut().insert(id, session));
                json!({ "ok": true, "session": id, "routes": routes, "outputs": outputs })
            }
            Err(e) => failure(e),
        },
        Call::Request {
            session,
            method,
            target,
            headers,
            body,
        } => with_session(session, |s| {
            let response = s.request(&method, &target, &headers, &body);
            json!({
                "ok": true,
                "status": response.status,
                "body": response.body,
                "outputs": s.take_printed(),
            })
        }),
        Call::Stdin { session, line } => with_session(session, |s| {
            match &line {
                Some(line) => s.send_line(line),
                None => s.close_stdin(),
            }
            s.advance();
            json!({ "ok": true, "outputs": s.take_printed(), "done": s.finished() })
        }),
        Call::Reload {
            session,
            files: f,
            root,
        } => with_session(session, |s| match s.reload(&files(f), &root) {
            Ok(summary) => {
                json!({ "ok": true, "summary": summary, "outputs": s.take_printed() })
            }
            Err(e) => failure(e),
        }),
        Call::SolverAnswers { answers } => {
            crate::ccl::infer::solver::smt::answers::load(answers);
            json!({ "ok": true })
        }
        Call::Stop { session } => {
            SESSIONS.with(|sessions| sessions.borrow_mut().remove(&session));
            json!({ "ok": true })
        }
    }
}

/// Answer the JSON request of `len` bytes at `pointer` with a response buffer.
///
/// # Safety
///
/// `pointer` addresses `len` readable bytes for the length of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cambra_call(pointer: *const u8, len: usize) -> *mut u8 {
    // SAFETY: the caller passes `len` readable bytes.
    unsafe { answer_request(pointer, len, answer) }
}

/// Answer the JSON request of `len` bytes at `pointer` with `answer`'s response, as a response
/// buffer. A request that does not parse as a `C` is answered as a failure.
///
/// An export of another crate that links this one answers through here
/// (`guide/check/src/wasm.rs`), so its requests, responses and panics reach the host as
/// [`cambra_call`]'s do.
///
/// # Safety
///
/// `pointer` addresses `len` readable bytes for the length of the call.
pub unsafe fn answer_request<C: serde::de::DeserializeOwned>(
    pointer: *const u8,
    len: usize,
    answer: impl FnOnce(C) -> Json,
) -> *mut u8 {
    static HOOK: std::sync::Once = std::sync::Once::new();
    HOOK.call_once(|| {
        std::panic::set_hook(Box::new(|info| {
            PANIC.with(|message| *message.borrow_mut() = info.to_string().into_bytes());
        }));
    });
    // SAFETY: the caller passes `len` readable bytes.
    let bytes = unsafe { std::slice::from_raw_parts(pointer, len) };
    let response = match serde_json::from_slice::<C>(bytes) {
        Ok(call) => answer(call),
        Err(e) => {
            json!({ "ok": false, "rendered": format!("malformed request: {e}"), "diagnostics": [] })
        }
    };
    respond(response.to_string().as_bytes())
}
