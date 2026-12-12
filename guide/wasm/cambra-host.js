// The guide site's live host: `createHost()` answers the `CambraHost` of `guide/site/src/host.ts`
// over the compiler running in a Web Worker (`cambra-worker.js`).

//
// The worker loads Z3 when a compile first needs it and reports that as `{ solver }` messages.
// This module passes each one on as a `cambra-solver` event on `window`, whose `detail` is
// `'loading'`, `'ready'` or `'unavailable'`.

/** The reason the type checker gives for a query that no solver decided. */
const NO_SOLVER = 'this host loaded no SMT solver';

const NO_SOLVER_NOTE =
  '\nnote: Z3 did not load in this page, so only the solver answers recorded for the guide\'s ' +
  'own programs are available, and this edit raises a query with no recorded answer. The ' +
  'native compiler decides it: save the program to a file and run `cambra <file>`.\n';

export async function createHost() {
  const worker = new Worker(new URL('./cambra-worker.js', import.meta.url), { type: 'module' });
  const waiting = new Map();
  let next = 1;
  worker.onmessage = ({ data: { id, response, failed, solver } }) => {
    if (solver) {
      globalThis.dispatchEvent?.(new CustomEvent('cambra-solver', { detail: solver }));
      return;
    }
    const { resolve, reject } = waiting.get(id);
    waiting.delete(id);
    if (failed) reject(new Error(failed));
    else resolve(response);
  };
  worker.onerror = (event) => {
    for (const { reject } of waiting.values()) reject(new Error(event.message));
    waiting.clear();
  };
  const call = async (request) => {
    const response = await new Promise((resolve, reject) => {
      const id = next++;
      waiting.set(id, { resolve, reject });
      worker.postMessage({ id, request });
    });
    if (!response.ok && response.rendered?.includes(NO_SOLVER)) {
      response.rendered += NO_SOLVER_NOTE;
    }
    return response;
  };

  // The first call waits for the module to load, so a host that cannot load it fails here.
  const probe = await call({ op: 'check', files: { 'probe.cambra': '' }, root: 'probe.cambra' });
  if (probe.panicked) throw new Error(probe.rendered);

  return {
    run: (files, root, opts = {}) => call({ op: 'run', files, root, stdin: opts.stdin ?? '' }),
    check: (files, root) => call({ op: 'check', files, root }),
    start: (files, root) => call({ op: 'start', files, root }),
    request: (session, method, target, body) =>
      call({ op: 'request', session, method, target, body }),
    stdin: (session, line) => call({ op: 'stdin', session, line: line ?? undefined }),
    reload: (session, files, root) => call({ op: 'reload', session, files, root }),
    stop: async (session) => {
      await call({ op: 'stop', session });
    },
  };
}
