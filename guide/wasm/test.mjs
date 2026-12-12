// Check every guide chapter against the WebAssembly build, under Node.
//
// The checker's module (`guide/check/`, built by `build.sh`) plays each chapter as the native
// test does, twice:
//
// - With Z3's answers replayed from `solver-answers.json` and no solver, as a page starts. A
//   block the native compiler accepts and this build does not is a difference between the two
//   builds, or a stale recording.
// - With Z3 for WebAssembly (`z3.mjs`) and no recorded answers. A block that differs here is a
//   query the two builds of Z3 decide differently.
//
// It then compiles a program no chapter holds, which only a live solver decides.
//
// It then compiles that program through the module the pages load, `cambra.wasm`, which holds
// the compiler without the checker.
//
// Usage: node guide/wasm/test.mjs [path/to/cambra_guide_check.wasm] [path/to/cambra.wasm]

import { readdir, readFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

import { instantiate } from './cambra.mjs';
import { lazySolver } from './z3.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const guide = join(here, '..');
const wasm = await WebAssembly.compile(
  await readFile(
    process.argv[2] ??
      join(guide, '../target/wasm/wasm32-unknown-unknown/wasm/cambra_guide_check.wasm'),
  ),
);
const pageWasm = await WebAssembly.compile(
  await readFile(process.argv[3] ?? join(guide, 'site/public/cambra/cambra.wasm')),
);
const answers = JSON.parse(await readFile(join(here, 'solver-answers.json'), 'utf8'));

const names = (await readdir(guide))
  .filter((name) => name === 'README.md' || /^\d.*\.md$/.test(name))
  .sort();
const chapters = await Promise.all(
  names.map(async (name) => ({ name, markdown: await readFile(join(guide, name), 'utf8') })),
);

let failed = 0;
const fail = (what, detail) => {
  failed += 1;
  console.log(`FAIL ${what}\n${detail}`);
};

/** Play every chapter through `cambra`, which decides queries as `how` says. */
async function playChapters(cambra, how, afterPanic = async () => {}) {
  for (const { name, markdown } of chapters) {
    const started = Date.now();
    const result = await cambra.callExport('cambra_check_chapter', { name, markdown });
    if (result.panicked) await afterPanic();
    if (result.ok) console.log(`ok   ${name}, ${how} (${Date.now() - started} ms)`);
    else fail(`${name}, ${how}`, result.rendered);
  }
}

const replaying = await instantiate(wasm);
const loadAnswers = () => replaying.call({ op: 'solverAnswers', answers });
await loadAnswers();
await playChapters(replaying, 'recorded answers', loadAnswers);

const z3 = lazySolver();
const initZ3 = createRequire(join(guide, 'site/package.json'))('z3-solver/build/z3-built.js');
if (!(await z3.load(initZ3))) {
  console.error('Z3 for WebAssembly did not load');
  process.exit(1);
}
const solving = await instantiate(wasm, { solver: z3.solver });
await playChapters(solving, 'Z3');

// The first call is proven and the second is refuted, and neither query is recorded.
const unrecorded = (qty) => ({
  op: 'run',
  root: 'main.cambra',
  stdin: '',
  files: {
    'main.cambra': [
      'import std::io::stdout',
      'import std::string',
      '',
      'def left(on_hand: {Int where _ >= 7}, qty: {Int where _ >= 0 and _ <= on_hand}) => {Int where _ >= 0}:',
      '    on_hand ^- qty',
      '',
      `stdout::writeln(string::from_int(left(41, ${qty})))`,
      '',
    ].join('\n'),
  },
});
const without = await replaying.call(unrecorded(12));
if (without.ok || !without.rendered.includes('this host loaded no SMT solver')) {
  fail('an unrecorded query with no solver is undecided', JSON.stringify(without));
}
const page = await instantiate(pageWasm, { solver: z3.solver });
const onPage = await page.call(unrecorded(12));
if (!onPage.ok || onPage.outputs.join() !== '29') {
  fail("the pages' module compiles and runs a program", JSON.stringify(onPage));
}
const proven = await solving.call(unrecorded(12));
if (!proven.ok || proven.outputs.join() !== '29') {
  fail('Z3 proves an unrecorded query', JSON.stringify(proven));
}
const refuted = await solving.call(unrecorded(42));
if (refuted.ok || !refuted.rendered.includes('found {Int where _ == 42}')) {
  fail('Z3 refutes an unrecorded query', JSON.stringify(refuted));
}
if (failed === 0) console.log('ok   an unrecorded query is decided by Z3 alone');

if (failed > 0) {
  console.error(`${failed} checks failed under the WebAssembly build`);
  process.exit(1);
}
console.log(`${chapters.length} chapters agree with the WebAssembly build`);
// Z3's thread pool keeps Node alive.
process.exit(0);
