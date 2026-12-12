// A solver for the Cambra module (`cambra.mjs`, `Solver`) over Z3 built for WebAssembly: the
// `z3-solver` npm package at the Z3 release `Cargo.toml` pins.
//
// The package's own interface evaluates SMT-LIB text on another thread and answers a promise.
// The module's solver import is synchronous, so this file calls the Emscripten module's
// `Z3_eval_smtlib2_string` export directly, which blocks the calling thread. That thread is a
// Web Worker or Node, where blocking is allowed.

/**
 * A solver that answers handle 0, "no solver", until `load` has loaded Z3.
 *
 * The module asks for a context at the first query of each compile, so a compile that began
 * before `load` finished is decided without Z3, and the next one with it.
 */
export function lazySolver() {
  let z3 = null;
  let loading = null;
  const evaluate = (context, script) => {
    const text = z3.ccall('Z3_eval_smtlib2_string', 'string', ['number', 'string'], [context, script]);
    const code = z3._Z3_get_error_code(context);
    if (code === 0) return { ok: true, text };
    const message = z3.ccall('Z3_get_error_msg', 'string', ['number', 'number'], [context, code]);
    return { ok: false, text: `${message} ${text}` };
  };
  return {
    solver: {
      newContext() {
        if (!z3) return 0;
        const config = z3._Z3_mk_config();
        const context = z3._Z3_mk_context_rc(config);
        z3._Z3_del_config(config);
        // Z3's default handler ends the program on an error. This one leaves the error code
        // for `evaluate` to read.
        z3._set_noop_error_handler(context);
        return context;
      },
      evaluate,
      drop: (context) => z3._Z3_del_context(context),
    },

    get loaded() {
      return z3 !== null;
    },

    /**
     * Load Z3 once. `initZ3` is the function `z3-built.js` defines, and `options` are its
     * Emscripten module options. Answers whether Z3 is loaded; a failed load is not retried.
     */
    load(initZ3, options = {}) {
      loading ??= (async () => {
        try {
          z3 = await initZ3(options);
        } catch (error) {
          console.warn(`Z3 did not load: ${error}`);
        }
        return z3 !== null;
      })();
      return loading;
    },
  };
}

/**
 * Load `z3-built.js` from `base` in a browser worker and answer its `initZ3` with the options
 * that locate its files.
 *
 * `z3-built.js` is a classic script, which a module worker cannot `importScripts`, so its
 * text is evaluated here. Z3's threads are classic workers that load the same file by URL.
 */
export async function browserZ3(base) {
  const script = new URL('z3-built.js', base).href;
  const response = await fetch(script);
  if (!response.ok) throw new Error(`${script}: ${response.status}`);
  const initZ3 = new Function(`${await response.text()}\nreturn initZ3;`)();
  const options = {
    mainScriptUrlOrBlob: script,
    locateFile: (file) => new URL(file, base).href,
  };
  return { initZ3, options };
}
