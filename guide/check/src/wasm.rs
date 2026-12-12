//! The export `guide/wasm/test.mjs` plays a chapter through.
//!
//! Built as a WebAssembly module, this crate holds every export of the compiler's module
//! (`cambra::wasm_api`) and this one. The host calls it as it calls `cambra_call`: one JSON
//! request in, one response buffer out.

use serde::Deserialize;
use serde_json::json;

#[derive(Deserialize)]
struct CheckChapter {
    name: String,
    markdown: String,
}

/// Check the chapter in the JSON request of `len` bytes at `pointer`
/// ([`check_chapter`](crate::check_chapter)), and answer `{ "ok": true }` or the first
/// difference as `rendered`.
///
/// # Safety
///
/// `pointer` addresses `len` readable bytes for the length of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn cambra_check_chapter(pointer: *const u8, len: usize) -> *mut u8 {
    // SAFETY: the caller passes `len` readable bytes.
    unsafe {
        cambra::wasm_api::answer_request(pointer, len, |call: CheckChapter| {
            match crate::check_chapter(&call.name, &call.markdown) {
                Ok(()) => json!({ "ok": true }),
                Err(differs) => json!({ "ok": false, "rendered": differs, "diagnostics": [] }),
            }
        })
    }
}
