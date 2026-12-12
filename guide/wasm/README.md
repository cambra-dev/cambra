# The compiler in the browser

The guide's pages run the Cambra compiler as a WebAssembly module. This directory holds the
JavaScript around that module, the recorded solver answers it replays, and the script that
builds it. The Rust side is `src/wasm_api.rs` (the module's exports) and `src/embed.rs` (the
compile-and-run interface the exports and the native guide test share). The crate
`guide/check/` plays a chapter's blocks through that interface.

| File | Role |
| --- | --- |
| `build.sh` | Builds `cambra.wasm` and copies it, with the files below, to `guide/site/public/cambra/`. |
| `cambra.mjs` | Loads the module and exposes `call(request)`. Runs in a browser, a worker, or Node. |
| `cambra-worker.js` | A Web Worker that holds the module, so a compile does not block the page. |
| `cambra-host.js` | `createHost()`: the `CambraHost` of `guide/site/src/host.ts`, over the worker. |
| `z3.mjs` | A solver for the module over the `z3-solver` npm package. |
| `solver-answers.json` | Z3's answer to every query the guide's programs raise. Generated. |
| `test.mjs` | Plays every chapter through the checker's module under Node. |

## Building

```bash
rustup target add wasm32-unknown-unknown   # once
(cd guide/site && npm ci)                  # once: the site's packages hold Z3
guide/wasm/build.sh
node guide/wasm/test.mjs
```

The build is the `wasm` profile in `Cargo.toml`: the release profile at `opt-level = "s"` with
fat LTO and no debug info. The module is about 12 MB, and about 3.5 MB compressed. It targets
`wasm32-unknown-unknown` with no JavaScript glue generator: the exports are a C ABI that passes
JSON, and `cambra.mjs` is the whole binding.

## Calls

`call` takes one JSON request and answers one JSON response. Every response has `ok`. A failed
one has `rendered`, the diagnostic as the command line prints it without colour, and
`diagnostics`, each a `file`, a `from` and `to` offset in UTF-16 units, and a `message`.

| `op` | Request fields | Successful response |
| --- | --- | --- |
| `run` | `files`, `root`, `stdin` | `outputs`: what the program printed, a line per entry |
| `check` | `files`, `root` | `interface`: what `cambra check` prints |
| `start` | `files`, `root` | `session`, `routes`, `outputs` |
| `request` | `session`, `method`, `target`, `headers` (optional, a list of `[name, value]` pairs), `body` | `status`, `body`, `outputs` |
| `stdin` | `session`, `line` (absent ends the input) | `outputs`, `done` |
| `reload` | `session`, `files`, `root` | `summary`, `outputs` |
| `stop` | `session` | |
| `solverAnswers` | `answers` | |

`files` maps a file name to its text, and `root` names the file that runs. A session is a
running program: `start` compiles it and runs it until it waits for input, and each `request` or
`stdin` call delivers one input and runs it until it waits again. HTTP routes are served through
`request`, with no socket.

A trap in the module is a compiler panic. `cambra.mjs` reports it as a failed response with
`panicked: true`, then loads a fresh module, so one panic does not end the page.

## The solver

The type checker decides refinement types with Z3, which the native build links as a C++
library. The WebAssembly module does not contain Z3. It imports three functions from its host,
`cambra_z3_new`, `cambra_z3_eval` and `cambra_z3_drop`, and sends each query to them as an
SMT-LIB script (`src/ccl/infer/solver/smt.rs`). A query is decided in one of two ways.

**Recorded answers.** The native guide test records Z3's output for each query a guide program
raises, keyed by the SHA-256 of the query's script, and checks `solver-answers.json` against
the recording. `CAMBRA_BLESS=1 cargo test guide` rewrites the file. The worker loads the file
into the module with `solverAnswers`, and the module answers a recorded query itself. The
guide's own programs therefore compile before any solver has loaded.

**Z3 for WebAssembly.** `z3.mjs` is a solver over the `z3-solver` npm package, which
`guide/site/package.json` pins at the Z3 release `Cargo.toml` pins. `build.sh` copies the
package's `z3-built.js` and `z3-built.wasm` to `guide/site/public/cambra/z3/`. A host passes
the solver to `instantiate(wasm, { solver })` as an object with `newContext()`,
`evaluate(handle, script)` and `drop(handle)`. `evaluate` is synchronous: it calls the
package's `Z3_eval_smtlib2_string` export directly, because the package's own wrapper answers a
promise and the module's import cannot wait for one.

Z3 is 37 MB, so the worker loads it only when needed. A compile that raises an unrecorded query
before Z3 has loaded is refused as undecided. The worker then loads Z3 and compiles the same
request again, and the page sees only the second answer. The page's status line shows the load.

The package's build uses threads, so Z3 loads only in a page with `SharedArrayBuffer`
(`guide/site/README.md` describes how the site gets it). Where Z3 does not load, an unrecorded
query stays undecided. That is sound: the checker refuses what it cannot decide, so the browser
build never accepts a program the native compiler refuses. `cambra-host.js` adds a note to that
refusal saying so.

`build.sh` builds a second module for `test.mjs`: the crate `guide/check/` with the compiler,
at the same profile and flags. It holds the exports above and `cambra_check_chapter`, which
takes a chapter's `name` and `markdown` and answers the first block the compiler disagrees
with. The module the pages load does not hold the checker. `test.mjs` compiles and runs one
program through the pages' module, and plays the chapters through the checker's.

`test.mjs` plays every chapter twice: with the recorded answers and no solver, and with Z3 and
no recorded answers. The second pass fails when the two builds of Z3 decide a guide query
differently.

## What the browser build leaves out

The module has no sockets, threads, files, or process. `stdin::lines()` is fed by `stdin` calls,
what the program writes to `std::io::stdout` is returned in `outputs`, a line per entry,
`time::now()` reads the host's clock through the `cambra_now` import, and a program's modules
are the `files` of the call. The control port and the inspector are native only, so a branch
(`guide/07-reload.md`, "Branches") has no browser form.
