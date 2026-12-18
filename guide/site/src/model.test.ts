import { describe, expect, it } from "vitest";

import {
  AuthoringError,
  applyEdit,
  formatReply,
  formatSend,
  occurrences,
  parseDirective,
  parseInfo,
  parseSession,
} from "./model";

describe("parseInfo", () => {
  it("splits the language, the kind, attributes and flags", () => {
    expect(parseInfo("python run name=orders.cambra group=shop root")).toEqual({
      lang: "python",
      word: "run",
      attrs: { name: "orders.cambra", group: "shop" },
      flags: ["root"],
    });
  });

  it("reads a bare language and an empty info string", () => {
    expect(parseInfo("bash")).toEqual({ lang: "bash", word: null, attrs: {}, flags: [] });
    expect(parseInfo("")).toEqual({ lang: "", word: null, attrs: {}, flags: [] });
  });

  it("reads `try` after an attached kind as a flag", () => {
    expect(parseInfo("text error try")).toMatchObject({ word: "error", flags: ["try"] });
  });
});

describe("parseSession", () => {
  it("reads the example in AUTHORING.md", () => {
    const s = parseSession(
      ["> POST /reserve pen", "reserved pen", "> GET /last", "pen", "> stdin inc", "> stdin-close", "= 2"].join(
        "\n",
      ),
    );
    expect(s.printed).toEqual([]);
    expect(s.exchanges).toEqual([
      {
        send: { kind: "http", method: "POST", target: "/reserve", body: "pen" },
        reply: { status: 200, body: "reserved pen" },
        printed: [],
      },
      {
        send: { kind: "http", method: "GET", target: "/last", body: "" },
        reply: { status: 200, body: "pen" },
        printed: [],
      },
      { send: { kind: "stdin", line: "inc" }, reply: null, printed: [] },
      { send: { kind: "stdin-close" }, reply: null, printed: ["2"] },
    ]);
  });

  it("reads a status other than 200 from the reply's first line", () => {
    const [e] = parseSession("> GET /missing\n404 not found").exchanges;
    expect(e.reply).toEqual({ status: 404, body: "not found" });
    const [bare] = parseSession("> GET /missing\n404").exchanges;
    expect(bare.reply).toEqual({ status: 404, body: "" });
    const [ok] = parseSession("> GET /code\n200 lines").exchanges;
    expect(ok.reply).toEqual({ status: 200, body: "200 lines" });
  });

  it("keeps a body of several lines and a body with spaces", () => {
    const [e] = parseSession("> POST /note a b  c\nline one\nline two").exchanges;
    expect(e.send).toEqual({ kind: "http", method: "POST", target: "/note", body: "a b  c" });
    expect(e.reply).toEqual({ status: 200, body: "line one\nline two" });
  });

  it("collects printed values before the first exchange and between reply lines", () => {
    const s = parseSession("= started\n> GET /x\n= 1\nreply\n= 2");
    expect(s.printed).toEqual(["started"]);
    expect(s.exchanges[0].printed).toEqual(["1", "2"]);
    expect(s.exchanges[0].reply).toEqual({ status: 200, body: "reply" });
  });

  it("reads `> stdin` alone as an empty line", () => {
    expect(parseSession("> stdin").exchanges[0].send).toEqual({ kind: "stdin", line: "" });
  });

  it("refuses text before the first exchange and replies to stdin, naming the line", () => {
    expect(() => parseSession("hello", 10)).toThrow(AuthoringError);
    try {
      parseSession("> stdin a\nreply", 10);
    } catch (e) {
      expect((e as AuthoringError).line).toBe(10);
    }
    expect(() => parseSession("> stdin a\nreply")).toThrow(/stdin exchange has no reply/);
    expect(() => parseSession("> get /x")).toThrow(/cannot read/);
  });

  it("round-trips sends and replies through their formats", () => {
    for (const line of ["POST /reserve pen", "GET /last", "stdin inc", "stdin", "stdin-close"]) {
      expect(formatSend(parseSession(`> ${line}`).exchanges[0].send)).toBe(line);
    }
    expect(formatReply({ status: 404, body: "not found" })).toBe("404 not found");
    expect(formatReply({ status: 500, body: "" })).toBe("500");
    expect(formatReply({ status: 200, body: "ok" })).toBe("ok");
  });
});

describe("parseDirective", () => {
  it("reads the try example in AUTHORING.md", () => {
    expect(parseDirective("<!-- try: Delete the guard | if stock[sku] > 0: => if true: -->\n")).toEqual({
      kind: "try",
      attrs: {},
      label: "Delete the guard",
      search: "if stock[sku] > 0:",
      replace: "if true:",
    });
  });

  it("reads an id that addresses a block, and an empty replacement", () => {
    expect(parseDirective("<!-- try id=inventory: Drop it | x + 1 => -->")).toEqual({
      kind: "try",
      attrs: { id: "inventory" },
      label: "Drop it",
      search: "x + 1",
      replace: "",
    });
  });

  it("reads `\\n` in the search and the replacement as a line break", () => {
    const d = parseDirective("<!-- try: Forget it | p * qty\\n    case none:\\n        0 => p * qty -->");
    expect(d).toMatchObject({ search: "p * qty\n    case none:\n        0", replace: "p * qty" });
  });

  it("splits at the first `|` and the first `=>` after it", () => {
    const d = parseDirective("<!-- try: Union | a | b => c -->");
    expect(d).toMatchObject({ label: "Union", search: "a | b", replace: "c" });
  });

  it("reads widget open and close comments", () => {
    expect(parseDirective("<!-- widget: stack-map -->")).toEqual({
      kind: "widget",
      name: "stack-map",
      attrs: {},
    });
    expect(parseDirective("<!-- widget: tabs id=compare -->")).toEqual({
      kind: "widget",
      name: "tabs",
      attrs: { id: "compare" },
    });
    expect(parseDirective("<!-- /widget -->")).toEqual({ kind: "widget-end" });
  });

  it("leaves other comments and HTML alone", () => {
    expect(parseDirective("<!-- a note -->")).toBeNull();
    expect(parseDirective("<div>try: x | a => b</div>")).toBeNull();
  });

  it("refuses a try without its parts", () => {
    expect(() => parseDirective("<!-- try: no separators -->", 4)).toThrow(AuthoringError);
    expect(() => parseDirective("<!-- try: | a => b -->")).toThrow(/label/);
  });
});

describe("edits", () => {
  it("replaces the first occurrence literally", () => {
    expect(applyEdit("a $1 b", "$1", "$&")).toBe("a $& b");
    expect(applyEdit("abc", "x", "y")).toBeNull();
    expect(occurrences("aaa", "aa")).toBe(2);
    expect(occurrences("if n > 0:", "if n > 0:")).toBe(1);
  });
});
