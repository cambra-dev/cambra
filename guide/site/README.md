# The guide site

This package builds the guide's chapters (`guide/*.md`) into a static site. Each program block
becomes an editor that runs the Cambra compiler in the browser. The chapters are the only source:
[`../AUTHORING.md`](../AUTHORING.md) defines the blocks, and this file covers the site's side.

## Commands

Run each from `guide/site/`.

```bash
npm install
npm run dev              # dev server; a page renders per request, and a chapter change reloads it
npm run build            # type-check, then write the static site to dist/
npm run preview          # serve dist/
npm test                 # vitest
npm run typecheck        # tsc --noEmit
npm run dev:fixtures     # the same as dev and build, over fixtures/ instead of guide/
npm run build:fixtures
```

`GUIDE_DIR` names the chapter directory; the default is `guide/`. A relative path resolves against
the current directory. `GUIDE_REPO_URL` is the prefix for links to repository files outside the
guide; the default is `https://github.com/cambra-dev/cambra/blob/main/`.

The dev server and `preview` send `Cross-Origin-Opener-Policy: same-origin` and
`Cross-Origin-Embedder-Policy: require-corp`. Z3 needs both for `SharedArrayBuffer`. A
host that cannot set headers gets them from `coi-serviceworker.js`, which every page loads first;
it installs a service worker and reloads the page once. Every asset is same-origin, so
`require-corp` blocks nothing the site loads.

`dist/` uses relative URLs and can be served from any path.

`.github/workflows/guide.yml` publishes `dist/` to GitHub Pages on every push to `main`. It runs
`./ci.sh guide` first, so a chapter that no longer matches its recorded output is not published.

## Layout

| Path | Contents |
| --- | --- |
| `src/model.ts` | Info strings, sessions, `try` and widget directives, the page data. Shared by the build and the page. |
| `src/build/` | The Vite plugin, chapter rendering, link rewriting. Runs in Node. |
| `src/client/` | The page: editors, run panels, session consoles, widgets, styles. |
| `src/host.ts` | The interface to the in-browser compiler. |
| `src/recordedHost.ts` | The host used when the compiler does not load. |
| `src/mockHost.ts` | A scriptable host for tests. |
| `public/cambra/` | The compiler. `guide/wasm/build.sh` writes it; this package does not build it. |
| `fixtures/` | Sample chapters that use every block kind and widget. |

Editors highlight with `web/src/cambraSyntax.ts`, the inspector's highlighter, imported in place.

The colours in `src/client/style.css` are Cambra's brand palette, copied from the `cambra-site`
repository. The comment at the top of the file lists the values that are derived from it.

## First paint

Every page links `src/client/style.css` from its `<head>` and loads the page script with
`blocking="render"`. The stylesheet link makes the dev server serve the styles as a stylesheet,
which the browser waits for. An `import` of the file from the script would make the dev server
add the styles from JavaScript, after the browser has painted the page without them.
`blocking="render"` holds the first paint until the script has turned the program blocks into
editors and added their controls, so the page does not change height after it appears. A browser
that does not implement the attribute may paint the plain code blocks first.

The typefaces are Montserrat, Fredoka and Space Mono, which `cambra-dev/cambra-site` uses. They
come from the `@fontsource` packages, so `dist/` holds the font files and a page loads nothing
from another origin. The head preloads the three files that the first screen draws with
(`PRELOADED_FONTS` in `src/build/site.ts`), so text is laid out once, in its final font.

## Pages

`README.md` becomes `index.html`, and a chapter such as `03-state.md` becomes `03-state.html`. A
missing `README.md` produces a generated index that lists the chapters. The sidebar lists the
chapters in file-name order and takes each title from the first `#` heading.

A relative link to a chapter becomes a link to its page, with the fragment kept. A relative link
to any other repository file becomes `GUIDE_REPO_URL` followed by the file's path. A relative
image inside the guide directory is copied into the site.

A malformed block, session, or directive fails the build with `file:line: message`. A fenced
block whose second word is not a block kind is shown as code, with a build warning.

## How the page shows a program

The controls of a program follow its last block. Each attached block (`text output`,
`text error`, `text stdin`, `text session`) is replaced by its live part: an output pane, a stdin
box, or a console. A part whose block directly follows the program joins the program's panel. A
part whose block follows prose stays in that position, in a box of its own. The block of a `try`'s
expected result is removed; the result appears when the button runs.

Before a run, the pane shows the chapter's expected result, labelled "Expected output", "Expected
error", or "Expected interface". A run replaces it with what the program produced. A `try` edits
the text the chapter wrote, not the reader's edits, and runs the result.

A console has one button for each distinct request of its `text session` block, in the order the
session first sends it. Two exchanges are the same request when their `> ` lines are equal. A
button sends its request each time it is pressed, and the `×50` beside it sends it 50 times at
once. Before the program starts, the log shows the block, labelled "Example session". After that
the log shows what the program answers. The page does not compare an answer with the session,
because the reader may send the requests in any order; `./ci.sh guide` checks the sessions. "Run
all" on a serve or reload program starts the serve program again and replays every session up to
and including its own, in the order written.

A refused reload leaves the previous version running. The session after a refused reload talks to
that version, and "Run all" plays it. The first console of the program logs each reload and each
refusal.

Prose keeps a measure of about 70 characters. Code blocks, programs, tables and widgets widen into
the space to the right of the prose when the window has room.

## The host

`src/host.ts` is the contract. The page imports `cambra/cambra-host.js`, relative to the page, on
the first run. That module exports `createHost(): Promise<CambraHost>`. Vite does not bundle it:
the build copies `public/cambra/` to `dist/cambra/` unchanged.

When the import fails or `createHost` rejects, the page uses the recorded host. The recorded host
answers a program only when the files and root are exactly the ones the chapter wrote, or the ones
a `try` with an expected result produces. It answers with the chapter's expected output, error,
interface, or session. Any other text shows the expected result with the notice "The in-browser
compiler is unavailable here; showing recorded output." A request outside the session's script
gets a `503` reply.

The indicator in the header shows the host: "Compiler loads on first run", "Loading the
compiler…", "Live compiler", or "Recorded output". Its tooltip gives the reason for a fallback.

## Widgets

A widget is written as a comment pair around Markdown that GitHub shows. The build renders the
Markdown inside `<div class="cb-widget" data-widget="name" data-attrs="{json}">`. The page calls
the widget's function, which reads its data from that Markdown and replaces it. When the Markdown
does not have the shape the widget reads, the page keeps it and logs a console warning. A widget
with no registered name also keeps its Markdown.

### `stack-map`

A conventional stack's components beside the Cambra program that replaces them.

The Markdown is one code block and one table. The code block is either a `fragment` or a program
block (`run`, `serve`) followed by its attached blocks:

````markdown
<!-- widget: stack-map -->

```python serve
...the program...
```

```text session
> POST /reserve pen
reserved pen
```

| Component | Lines | In Cambra |
| --- | --- | --- |
| Postgres | 4 | A root cell holds durable state. |
| Transactions | 9-18 | `with begin():` is one serializable transaction. |
| API server | 1-2, 7-8, 20 | A route is a source of requests. |

<!-- /widget -->
````

- The header row is exactly `Component | Lines | In Cambra`, compared case-insensitively.
- `Lines` is a comma-separated list of line numbers and ranges `a-b` (an en dash also works),
  counted from 1 in the code block. A line past the end of the block is a shape error.
- `In Cambra` may hold inline Markdown.
- Text outside the code block, its attached blocks and the table is not shown.

Pointing at or focusing a component lights its lines and shows its `In Cambra` text. A click, or
Enter on a focused component, pins the selection, and Escape clears it. Pointing at a line lights
the components that own it.

The figure shows a program block's text read-only, because the table's line numbers refer to the
text as written. The program's controls and its attached blocks' live parts appear under the
figure: a `serve` program gets Start, Stop, Run all and its session console. The program runs the
text the chapter wrote and has no Reset button.

### `tabs`

Alternatives shown one at a time.

```markdown
<!-- widget: tabs -->

Text shown above the tabs.

#### Conventional stack

...

#### Cambra

...

<!-- /widget -->
```

Each `####` heading becomes a tab, and the content up to the next `####` heading becomes its
panel. Content before the first heading stays above the tabs. A panel takes its heading's anchor,
so a link to the heading opens that tab. Program blocks inside a panel are live. With no `####`
heading, the Markdown is a shape error.

### Adding a widget

1. Write `src/client/widgets/<name>.ts` exporting `(root: HTMLElement, attrs) => void`. `attrs`
   holds the `key=value` words after the widget's name in the opening comment.
2. Read everything from `root` first, and throw `WidgetShapeError` (`./shape`) on a shape the
   widget cannot read. A function that throws before changing `root` leaves the Markdown
   intact.
3. Register the function in `WIDGETS` in `src/client/widgets/registry.ts`.
4. Describe the Markdown shape it reads in this file, and add an example to `fixtures/`.
5. Add a case to `src/client/page.dom.test.ts`.

Program blocks inside a widget's Markdown become editors after the widget runs. A widget that
keeps a program block in the DOM (as `tabs` does) keeps it live. A widget that shows the program
itself keeps the block hidden and marks it `data-static`, and the program then runs its written
text with no editor (as `stack-map` does). A widget that removes the block also removes its
program's controls.
