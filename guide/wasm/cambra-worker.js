// The Web Worker the guide's pages run the compiler in (`cambra-host.js` starts it).
//
// The page posts `{ id, request }` and the worker posts back `{ id, response }`, where request
// and response are those of `cambra.mjs`'s `call`. Compiling blocks the thread it runs on, which
// is why it is not the page's.
//
// The worker starts without Z3, which is 37 MB. The recorded answers decide the guide's own
// programs. The first compile that raises an unrecorded query is refused as undecided; the
// worker then loads Z3 and compiles it again. While Z3 loads the worker posts
// `{ solver: 'loading' }`, and afterwards `{ solver: 'ready' }` or `{ solver: 'unavailable' }`.

import { instantiate } from './cambra.mjs';
import { browserZ3, lazySolver } from './z3.mjs';

/** The reason the type checker gives for a query that no solver decided. */
const NO_SOLVER = 'this host loaded no SMT solver';

const z3 = lazySolver();
let z3Unavailable = false;

/** Load Z3, once. It needs shared memory, which a page has only when cross-origin isolated. */
async function loadZ3() {
  if (z3.loaded) return true;
  if (z3Unavailable) return false;
  self.postMessage({ solver: 'loading' });
  let loaded = false;
  if (self.crossOriginIsolated) {
    try {
      const { initZ3, options } = await browserZ3(new URL('./z3/', import.meta.url));
      loaded = await z3.load(initZ3, options);
    } catch (error) {
      console.warn(`Z3 did not load: ${error}`);
    }
  }
  z3Unavailable = !loaded;
  self.postMessage({ solver: loaded ? 'ready' : 'unavailable' });
  return loaded;
}

const ready = (async () => {
  const [wasm, answers] = await Promise.all([
    WebAssembly.compileStreaming(fetch(new URL('./cambra.wasm', import.meta.url))),
    fetch(new URL('./solver-answers.json', import.meta.url)).then((r) => r.json()),
  ]);
  const cambra = await instantiate(wasm, { solver: z3.solver });
  await cambra.call({ op: 'solverAnswers', answers });
  return { cambra, answers };
})();

self.onmessage = async ({ data: { id, request } }) => {
  try {
    const { cambra, answers } = await ready;
    let response = await cambra.call(request);
    // A refused compile changes nothing in the module, so it is safe to send again.
    const undecided = !response.ok && response.rendered?.includes(NO_SOLVER);
    if (undecided && (await loadZ3())) response = await cambra.call(request);
    // A panic replaced the module, and the new one holds no recorded answers yet.
    if (response.panicked) await cambra.call({ op: 'solverAnswers', answers });
    self.postMessage({ id, response });
  } catch (error) {
    self.postMessage({ id, failed: String(error) });
  }
};
