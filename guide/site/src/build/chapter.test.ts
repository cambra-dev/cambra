import { describe, expect, it } from "vitest";

import { AuthoringError } from "../model";
import { DIRECTION_LABEL, renderChapter, slugger } from "./chapter";

const identity = { link: (h: string) => h, image: (s: string) => s };
const render = (...lines: string[]) => renderChapter(lines.join("\n"), identity);
const fence = (info: string, ...body: string[]) => ["```" + info, ...body, "```", ""];

describe("blocks", () => {
  it("makes a run block a program with its output and stdin", () => {
    const r = render(
      "# Title",
      "",
      ...fence("python run", "x = 1", "x"),
      "Some prose between.",
      "",
      ...fence("text stdin", "a", "b"),
      ...fence("text output", "1"),
    );
    expect(r.title).toBe("Title");
    expect(r.page.blocks).toEqual([{ id: 0, file: "main.cambra", named: false, source: "x = 1\nx" }]);
    expect(r.page.programs).toEqual([
      {
        id: 0,
        kind: "run",
        files: [0],
        root: 0,
        after: 0,
        tries: [],
        stdin: "a\nb",
        expected: { kind: "output", text: "1" },
      },
    ]);
    expect(r.html).toContain('<div class="cb-block" data-block="0"><pre class="cb-code"><code>x = 1\nx</code></pre></div>');
    expect(r.html).toContain(
      '<pre class="cb-attached cb-attached-stdin" data-part-of="0" data-kind="stdin"><code>a\nb</code></pre>',
    );
  });

  it("labels a direction block and highlights fragments and plain Cambra code", () => {
    const r = render(...fence("python direction", "while x:"), ...fence("python fragment", "y"), ...fence("python", "z"));
    expect(r.html).toContain(`<div class="cb-direction-label">${DIRECTION_LABEL}</div>`);
    expect(r.html.match(/data-highlight/g)).toHaveLength(3);
    expect(r.page.programs).toEqual([]);
  });

  it("shows other languages and unknown kinds as code, warning about the unknown kind", () => {
    const r = render(...fence("bash", "cargo test"), ...fence("python rnu", "x"));
    expect(r.html).toContain('<pre><code class="language-bash">cargo test</code></pre>');
    expect(r.warnings).toEqual(["line 5: `rnu` is not a block kind; shown as code"]);
    expect(r.page.programs).toEqual([]);
  });

  it("escapes code", () => {
    expect(render(...fence("python run", 'x = "<b>"')).html).toContain("x = &quot;&lt;b&gt;&quot;");
  });

  it("parses a serve block's session and names the session's line in errors", () => {
    const r = render(...fence("python serve", "s"), ...fence("text session", "> GET /a", "b"));
    expect(r.page.programs[0].session?.exchanges[0].reply).toEqual({ status: 200, body: "b" });
    try {
      render(...fence("python serve", "s"), ...fence("text session", "> GET /a", "> stdin x", "oops"));
      expect.unreachable();
    } catch (e) {
      expect(e).toBeInstanceOf(AuthoringError);
      expect((e as AuthoringError).line).toBe(6);
    }
  });

  it("refuses attached blocks that do not fit the program above", () => {
    expect(() => render(...fence("text output", "1"))).toThrow(/needs a program block above/);
    expect(() => render(...fence("python run", "x"), ...fence("text session", "> GET /"))).toThrow(
      /follows a `serve` or `reload`/,
    );
    expect(() => render(...fence("python serve", "x"), ...fence("text output", "1"))).toThrow(
      /text session/,
    );
    expect(() => render(...fence("python serve", "x"), ...fence("text stdin", "1"))).toThrow(/follows a `run`/);
    expect(() =>
      render(...fence("python run", "x"), ...fence("text output", "1"), ...fence("text error", "e")),
    ).toThrow(/already has its result/);
  });
});

describe("groups", () => {
  it("makes one program of a group, with its own program for a checked member", () => {
    const r = render(
      ...fence("python check name=lib.cambra group=shop", "pub def f(): 1"),
      ...fence("text output", "pub f: () => Int"),
      ...fence("python run name=main.cambra group=shop root", "import lib", "lib::f()"),
      ...fence("text output", "1"),
    );
    expect(r.page.blocks.map((b) => [b.file, b.named])).toEqual([
      ["lib.cambra", true],
      ["main.cambra", true],
    ]);
    expect(r.page.programs).toEqual([
      expect.objectContaining({ kind: "check", files: [0, 1], root: 0, after: 0, expected: { kind: "output", text: "pub f: () => Int" } }),
      expect.objectContaining({ kind: "run", files: [0, 1], root: 1, after: 1, expected: { kind: "output", text: "1" } }),
    ]);
    expect(r.html).toContain('<div class="cb-file">lib.cambra</div>');
  });

  it("attaches output after a non-root member to the group's program", () => {
    const r = render(
      ...fence("python run name=main.cambra group=g root", "import lib"),
      ...fence("python run name=lib.cambra group=g", "pub x = 1"),
      ...fence("text output", "1"),
    );
    expect(r.page.programs).toEqual([
      expect.objectContaining({ kind: "run", files: [0, 1], root: 0, after: 1, expected: { kind: "output", text: "1" } }),
    ]);
  });

  it("refuses a group without one root, an unnamed member, and repeated names", () => {
    expect(() => render(...fence("python run name=a.cambra group=g", "x"))).toThrow(/exactly one/);
    expect(() => render(...fence("python run group=g root", "x"))).toThrow(/needs a `name=`/);
    expect(() =>
      render(...fence("python run name=a.cambra group=g root", "x"), ...fence("python run name=a.cambra group=g", "y")),
    ).toThrow(/two files named/);
  });
});

describe("reload", () => {
  it("is a program of its serve program's files with its own file replacing the root", () => {
    const r = render(
      ...fence("python serve", "v1"),
      ...fence("text session", "> GET /a", "1"),
      ...fence("python reload", "v2"),
      ...fence("text output", "summary"),
      ...fence("text session", "> GET /a", "2"),
      ...fence("python reload", "v3"),
      ...fence("text error", "refused"),
    );
    const [serve, r1, r2] = r.page.programs;
    expect(serve).toMatchObject({ kind: "serve", files: [0] });
    expect(r1).toMatchObject({ kind: "reload", base: 0, files: [1], root: 1, after: 1, expected: { kind: "output", text: "summary" } });
    expect(r1.session?.exchanges).toHaveLength(1);
    expect(r2).toMatchObject({ kind: "reload", base: 0, files: [2], expected: { kind: "error", text: "refused" } });
    expect(r.page.blocks[1].file).toBe("main.cambra");
  });

  it("needs a serve block above", () => {
    expect(() => render(...fence("python run", "x"), ...fence("python reload", "y"))).toThrow(/needs a `serve` block/);
  });
});

describe("try directives", () => {
  it("attach to the nearest block above, with the result block marked try", () => {
    const r = render(
      ...fence("python run", "if stock[sku] > 0:", "    1"),
      "<!-- try: Delete the guard | if stock[sku] > 0: => if true: -->",
      "",
      ...fence("text error try", "refinement"),
      "<!-- try: Other | 1 => 2 -->",
      "",
    );
    expect(r.page.programs[0].tries).toEqual([
      {
        label: "Delete the guard",
        block: 0,
        search: "if stock[sku] > 0:",
        replace: "if true:",
        expected: { kind: "error", text: "refinement" },
      },
      { label: "Other", block: 0, search: "1", replace: "2" },
    ]);
    expect(r.html).not.toContain("try:");
    expect(r.html).toContain('data-part-of="0" data-kind="error" data-try><code>refinement');
  });

  it("address a block by id", () => {
    const r = render(
      ...fence("python run id=first", "a"),
      ...fence("python run", "b"),
      "<!-- try id=first: Change a | a => c -->",
      "",
    );
    expect(r.page.programs[0].tries).toHaveLength(1);
    expect(r.page.programs[1].tries).toHaveLength(0);
  });

  it("refuse a search text that does not occur exactly once, an unknown id, and a stray result", () => {
    expect(() => render(...fence("python run", "a a"), "<!-- try: X | a => b -->")).toThrow(/occurs 2 times/);
    expect(() => render(...fence("python run", "a"), "<!-- try: X | z => b -->")).toThrow(/occurs 0 times/);
    expect(() => render(...fence("python run", "a"), "<!-- try id=nope: X | a => b -->")).toThrow(/no block above/);
    expect(() => render(...fence("python run", "a"), ...fence("text output try", "1"))).toThrow(/no try directive/);
  });
});

describe("widgets", () => {
  it("wraps the fallback in an element naming the widget", () => {
    const r = render("<!-- widget: tabs id=x -->", "", "#### One", "", "body", "", "<!-- /widget -->", "");
    expect(r.html).toContain(
      `<div class="cb-widget" data-widget="tabs" data-attrs="{&quot;id&quot;:&quot;x&quot;}">\n<h4 id="one">One</h4>\n<p>body</p>\n</div>`,
    );
  });

  it("refuses unclosed, unopened and nested widgets", () => {
    expect(() => render("<!-- widget: tabs -->", "", "x")).toThrow(/never closed/);
    expect(() => render("<!-- /widget -->")).toThrow(/closes no widget/);
    expect(() => render("<!-- widget: a -->", "", "<!-- widget: b -->")).toThrow(/do not nest/);
  });
});

describe("headings and links", () => {
  it("gives headings GitHub's anchors and takes the title from the first h1", () => {
    const r = render("## Sessions", "", "# Real `title`", "", "## Sessions", "", "### Try buttons!", "");
    expect(r.title).toBe("Real title");
    expect(r.html).toContain('<h2 id="sessions">');
    expect(r.html).toContain('<h2 id="sessions-1">');
    expect(r.html).toContain('<h3 id="try-buttons">');
  });

  it("numbers repeated slugs as github-slugger does", () => {
    const slug = slugger();
    expect(["a", "a", "a-1", "A"].map(slug)).toEqual(["a", "a-1", "a-1-1", "a-2"]);
  });

  it("passes every link and image through the rewriters", () => {
    const r = renderChapter("[x](01-a.md) ![i](img/a.png)", {
      link: (h) => `L:${h}`,
      image: (s) => `I:${s}`,
    });
    expect(r.html).toContain('href="L:01-a.md"');
    expect(r.html).toContain('src="I:img/a.png"');
  });
});
