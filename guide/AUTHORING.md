# Authoring the guide

The guide is the Markdown files in this directory. GitHub renders them as they are. The site
under [`site/`](site/) builds the same files into pages where each program is an editor that runs
the Cambra compiler in the browser.

A change to the language that changes what a guide program prints, or whether it compiles, fails
the guide's test. Update the chapter in the same commit as the compiler change.

## Chapters

`README.md` is the index. A chapter is a file named by two digits, a dash and a name, such as
`03-state.md`. The site orders chapters by file name and
takes each title from the first `#` heading.

## Code blocks

Every fenced block starts with a language GitHub highlights, then one word that says what the
block is. GitHub ignores everything after the language, so the page reads the same there.

| Info string | Meaning |
| --- | --- |
| `python run` | A complete program. The test compiles and runs it. The site makes it an editor with a Run button. |
| `python serve` | A complete program that serves HTTP routes or reads `stdin::lines()`. The test starts it and plays the session block that follows. |
| `python reload` | The next version of the `serve` program above it. The test reloads the running program with it and goes on playing the session block that follows. |
| `python check` | A module checked on its own, as `cambra check` does. The output block is its interface. |
| `python direction` | Syntax that is decided and not implemented yet. Nothing runs it. The site labels it. |
| `python fragment` | Part of a program, shown for discussion. Nothing runs it. |
| `text output` | What the program above prints. The test compares it exactly. |
| `text error` | A diagnostic the program above is refused with. The test checks that the compiler's report contains every line of the block. |
| `text stdin` | Lines fed to the `run` program above, before it runs. |
| `text session` | A conversation with the `serve` program above. See [Sessions](#sessions). |

Attributes follow the kind as `key=value` words:

- `name=orders.cambra` names the block's file. Blocks in one chapter that share a `group=` value
  form one program of several files, and the block marked `root` is the file that runs.
- `id=inventory` names a block so a later `try` or widget can point at it. A block with no `id`
  is addressed by the nearest one above the directive.

A program's output is what it writes to standard output (`std::io::stdout`), a line per
`stdout::writeln`. Rows from separate writes have no order, so the test compares a block's lines
in any order. A program that writes nothing is refused, as the `cambra` executable refuses it.

## Sessions

A `text session` block is a list of exchanges. A line starting with `> ` is sent, and the lines
after it, up to the next `> ` line, are the expected reply.

```text
> POST /reserve pen
reserved pen
> GET /last
pen
> stdin inc
> stdin-close
= 2
```

- `> METHOD /path body` sends an HTTP request. The reply is the response body. A status other
  than 200 is written first, as `404 Not Found`.
- `> stdin text` feeds one line to `stdin::lines()`. `> stdin-close` ends the input.
- A line starting with `= ` is a line the program wrote to `std::io::stdout` since the last
  exchange.

The site turns a session into a console: each exchange is a button, and the reader can also type
a request.

## Try buttons

A comment after a `run` or `serve` block offers an edit. The site shows a button that applies it
to the editor and runs the result. GitHub shows nothing.

```html
<!-- try: Delete the guard | if stock[sku] > 0: => if true: -->
```

The text before `|` is the button's label. The text between `|` and `=>` must occur exactly once
in the block, and the test checks that. `\n` in either side is a line break, so an edit can
span lines. The edit splits at its first `=>`, so the search text cannot contain one: pick text
that stops before a function's return arrow. A `try` followed by a `text error` or
`text output` block marked `try` states what the edit produces, and the test checks that too:

````markdown
```text error try
refinement
```
````

## Widgets

A widget is an interactive figure. It is written as a comment pair around a fallback that GitHub
shows, and the site replaces the fallback with the figure:

```html
<!-- widget: stack-map -->
...Markdown that says the same thing statically: a code block and a table...
<!-- /widget -->
```

A widget takes its data from the fallback, so the Markdown stays the one source. `site/README.md`
lists the widgets and the fallback shape each one reads.

## Checking

```bash
cargo test guide               # every block, natively
CAMBRA_BLESS=1 cargo test guide  # also rewrite each `text output` block and the solver answers
./ci.sh guide                  # the same blocks through the WebAssembly build, under Node
cd guide/site && npm run dev   # the site, rebuilding as chapters change
```

`CAMBRA_BLESS=1` fills in what a program prints, so a new program is written with a placeholder
in its `text output` block. It rewrites no `text error` and no `text session` block: a refusal
and a conversation are claims an author checks by reading. It also rewrites
`wasm/solver-answers.json`, which the browser build replays ([wasm/README.md](wasm/README.md),
"The solver"). Commit that file with the chapter.

A program that panics the compiler, never answers, or answers wrongly is a compiler bug. Pin it
as a test and pick a different example. A chapter states the language, not the defect.

## Tone

The reader is an engineer who has run a conventional backend and has not seen Cambra. Each
chapter names the component it replaces, shows the code, and says plainly what runs today and
what is direction. Claims are specific and backed by a mechanism the reader can run. A chapter
ends with "Where this is heading", which links the specification for each feature it names.

The last chapter, `09-future.md`, holds the direction that belongs to no single component. It has
no programs, and it links the design for each item that has one.
