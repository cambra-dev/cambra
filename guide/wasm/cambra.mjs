// The host side of the Cambra WebAssembly module (`src/wasm_api.rs`).
//
// `instantiate` takes the module's bytes and an optional solver, and answers `call`, which
// sends one JSON request and returns its JSON response. It runs anywhere WebAssembly does:
// Node for the tests, a Web Worker for the guide's pages.

const encoder = new TextEncoder();
const decoder = new TextDecoder();

/**
 * A solver the module imports. `z3.mjs` builds one over the `z3-solver` package.
 * @typedef {object} Solver
 * @property {() => number} newContext A new context's handle, which is not 0.
 * @property {(handle: number, script: string) => { ok: boolean, text: string }} evaluate
 *   Z3's output for SMT-LIB text, or its error message.
 * @property {(handle: number) => void} drop
 */

/**
 * @param {BufferSource | WebAssembly.Module} wasm
 * @param {{ solver?: Solver, now?: () => number }} [options]
 */
export async function instantiate(wasm, options = {}) {
  const module = wasm instanceof WebAssembly.Module ? wasm : await WebAssembly.compile(wasm);
  const solver = options.solver;
  const now = options.now ?? (() => Date.now());
  let exports;

  const bytes = (pointer, length) => new Uint8Array(exports.memory.buffer, pointer, length);
  const imports = {
    env: {
      // Handle 0 tells the module that this host has no solver.
      cambra_z3_new: () => (solver ? solver.newContext() : 0),
      cambra_z3_eval: (handle, pointer, length) => {
        const script = decoder.decode(bytes(pointer, length));
        const { ok, text } = solver.evaluate(handle, script);
        const encoded = encoder.encode(text);
        bytes(exports.cambra_host_text(encoded.length), encoded.length).set(encoded);
        return ok ? 0 : 1;
      },
      cambra_z3_drop: (handle) => solver.drop(handle),
      cambra_now: now,
    },
  };

  const start = async () => {
    exports = (await WebAssembly.instantiate(module, imports)).exports;
  };
  await start();

  // A response buffer: a 4-byte little-endian length, then that many bytes.
  const takeResponse = (pointer) => {
    const length = new DataView(exports.memory.buffer).getUint32(pointer, true);
    const text = decoder.decode(bytes(pointer + 4, length));
    exports.cambra_free(pointer, length + 4);
    return text;
  };

  return {
    hasSolver: Boolean(solver),

    /**
     * Send one request (`guide/wasm/README.md`, "Requests") and return its response.
     *
     * A panic in the module is a compiler defect. It answers `{ ok: false, panicked: true }`
     * with the panic's message, and the module is instantiated again, which ends every session.
     */
    call(request) {
      return this.callExport('cambra_call', request);
    },

    /**
     * Send one request to the export `name`, which takes and answers what `cambra_call` does.
     * The guide's checker adds one such export to its own build of the module
     * (`guide/check/src/wasm.rs`).
     */
    async callExport(name, request) {
      const encoded = encoder.encode(JSON.stringify(request));
      const pointer = exports.cambra_alloc(encoded.length);
      bytes(pointer, encoded.length).set(encoded);
      try {
        const response = exports[name](pointer, encoded.length);
        exports.cambra_free(pointer, encoded.length);
        return JSON.parse(takeResponse(response));
      } catch (trap) {
        let message = String(trap);
        try {
          message = takeResponse(exports.cambra_panic_message()) || message;
        } catch {
          // The module is past answering; the trap's own text stands.
        }
        await start();
        return {
          ok: false,
          panicked: true,
          rendered: `internal compiler error: ${message}\n`,
          diagnostics: [],
        };
      }
    },
  };
}
