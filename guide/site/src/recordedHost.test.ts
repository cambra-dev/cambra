import { describe, expect, it } from "vitest";

import { renderChapter } from "./build/chapter";
import type { PageData } from "./model";
import {
  NO_RECORDED_REPLY,
  RECORDED_MISS,
  UNAVAILABLE,
  createRecordedHost,
  recordingsFromPage,
} from "./recordedHost";

const fence = (info: string, ...body: string[]) => ["```" + info, ...body, "```", ""];
const page = (...lines: string[]): PageData =>
  renderChapter(lines.join("\n"), { link: (h) => h, image: (s) => s }).page;
const hostFor = (p: PageData) => createRecordedHost(recordingsFromPage(p));

describe("run and check", () => {
  const p = page(
    ...fence("python run", "x = 1", "x + 1"),
    ...fence("text stdin", "a", "b"),
    ...fence("text output", "2", "3"),
    "<!-- try: Break it | x + 1 => x + true -->",
    "",
    ...fence("text error try", "type mismatch"),
    "<!-- try: Unrecorded | x = 1 => x = 2 -->",
    "",
    ...fence("python check name=lib.cambra", "pub def f(): 1"),
    ...fence("text output", "pub f: () => Int"),
  );
  const host = hostFor(p);

  it("answers the program as written with its recorded output", async () => {
    const r = await host.run({ "main.cambra": "x = 1\nx + 1" }, "main.cambra", { stdin: "a\nb\n" });
    expect(r).toEqual({ ok: true, outputs: ["2", "3"] });
  });

  it("answers a try with its recorded result", async () => {
    const r = await host.run({ "main.cambra": "x = 1\nx + true" }, "main.cambra", { stdin: "a\nb" });
    expect(r).toEqual({ ok: false, rendered: "type mismatch", diagnostics: [] });
  });

  it("answers any other text, stdin or root with the shared miss", async () => {
    const files = { "main.cambra": "x = 1\nx + 1" };
    expect(await host.run({ "main.cambra": "x = 2\nx + 1" }, "main.cambra", { stdin: "a\nb" })).toBe(
      RECORDED_MISS,
    );
    expect(await host.run(files, "main.cambra", { stdin: "c" })).toBe(RECORDED_MISS);
    expect(await host.run(files, "other.cambra", { stdin: "a\nb" })).toBe(RECORDED_MISS);
    expect(RECORDED_MISS).toEqual({ ok: false, rendered: UNAVAILABLE, diagnostics: [] });
    expect(Object.isFrozen(RECORDED_MISS)).toBe(true);
  });

  it("answers a check with the recorded interface", async () => {
    expect(await host.check({ "lib.cambra": "pub def f(): 1" }, "lib.cambra")).toEqual({
      ok: true,
      interface: "pub f: () => Int",
    });
    expect(await host.check({ "lib.cambra": "pub def f(): 2" }, "lib.cambra")).toBe(RECORDED_MISS);
  });
});

describe("serve and reload", () => {
  const p = page(
    ...fence("python serve", "v1"),
    ...fence(
      "text session",
      "= booted",
      "> POST /reserve pen",
      "reserved pen",
      "> POST /reserve pen",
      "sold out: pen",
      "= 1",
      "> GET /missing?x=1",
      "404 not found",
    ),
    ...fence("python reload", "v2"),
    ...fence("text output", "added GET /stock"),
    ...fence("text session", "> GET /stock", "0"),
    ...fence("python reload", "v3"),
    ...fence("text error", "refused: cell type changed"),
    ...fence("text session", "> GET /stock", "0"),
    ...fence("python serve", "counter"),
    ...fence("text session", "> stdin inc", "> stdin inc", "> stdin-close", "= 2"),
  );
  const files = (text: string) => ({ "main.cambra": text });

  it("starts the program as written with its script's routes and first printed values", async () => {
    const host = hostFor(p);
    const r = await host.start(files("v1"), "main.cambra");
    expect(r).toEqual({
      ok: true,
      session: 1,
      routes: [
        { method: "POST", path: "/reserve" },
        { method: "GET", path: "/missing" },
      ],
      outputs: ["booted"],
    });
    expect(await host.start(files("v1 edited"), "main.cambra")).toBe(RECORDED_MISS);
  });

  it("plays the script in order, and answers what it does not record with 503", async () => {
    const host = hostFor(p);
    const r = await host.start(files("v1"), "main.cambra");
    if (!r.ok) throw new Error("did not start");
    const s = r.session;
    expect(await host.request(s, "POST", "/reserve", "pen")).toEqual({ status: 200, body: "reserved pen", outputs: [] });
    expect(await host.request(s, "POST", "/reserve", "pen")).toEqual({
      status: 200,
      body: "sold out: pen",
      outputs: ["1"],
    });
    expect(await host.request(s, "POST", "/reserve", "pen")).toEqual({
      status: 503,
      body: NO_RECORDED_REPLY,
      outputs: [],
    });
    expect(await host.request(s, "GET", "/missing?x=1", "")).toEqual({ status: 404, body: "not found", outputs: [] });
  });

  it("skips ahead to an exchange later in the script", async () => {
    const host = hostFor(p);
    const r = await host.start(files("v1"), "main.cambra");
    if (!r.ok) throw new Error("did not start");
    expect((await host.request(r.session, "GET", "/missing?x=1", "")).status).toBe(404);
    expect((await host.request(r.session, "POST", "/reserve", "pen")).status).toBe(503);
  });

  it("reloads to the next version's script, and refuses what the chapter refuses", async () => {
    const host = hostFor(p);
    const r = await host.start(files("v1"), "main.cambra");
    if (!r.ok) throw new Error("did not start");
    expect(await host.reload(r.session, files("v2"), "main.cambra")).toEqual({
      ok: true,
      summary: "added GET /stock",
      outputs: [],
    });
    expect(await host.request(r.session, "GET", "/stock", "")).toEqual({ status: 200, body: "0", outputs: [] });
    expect(await host.reload(r.session, files("v3"), "main.cambra")).toEqual({
      ok: false,
      rendered: "refused: cell type changed",
      diagnostics: [],
    });
    expect(await host.reload(r.session, files("v4"), "main.cambra")).toBe(RECORDED_MISS);
  });

  it("plays the session recorded after a refused reload", async () => {
    const host = hostFor(p);
    const r = await host.start(files("v1"), "main.cambra");
    if (!r.ok) throw new Error("did not start");
    await host.reload(r.session, files("v2"), "main.cambra");
    expect(await host.request(r.session, "GET", "/stock", "")).toMatchObject({ status: 200, body: "0" });
    expect((await host.reload(r.session, files("v3"), "main.cambra")).ok).toBe(false);
    expect(await host.request(r.session, "GET", "/stock", "")).toMatchObject({ status: 200, body: "0" });
  });

  it("feeds stdin and ends a program with no routes when its input closes", async () => {
    const host = hostFor(p);
    const r = await host.start(files("counter"), "main.cambra");
    if (!r.ok) throw new Error("did not start");
    expect(r.routes).toEqual([]);
    expect(await host.stdin(r.session, "inc")).toEqual({ outputs: [], done: false });
    expect(await host.stdin(r.session, "inc")).toEqual({ outputs: [], done: false });
    expect(await host.stdin(r.session, null)).toEqual({ outputs: ["2"], done: true });
    await expect(host.stdin(r.session, "inc")).rejects.toThrow(/no running session/);
  });

  it("forgets a stopped session", async () => {
    const host = hostFor(p);
    const r = await host.start(files("v1"), "main.cambra");
    if (!r.ok) throw new Error("did not start");
    await host.stop(r.session);
    await expect(host.request(r.session, "GET", "/", "")).rejects.toThrow(/no running session/);
  });
});

describe("groups", () => {
  it("records a group's program under all its files", async () => {
    const p = page(
      ...fence("python run name=lib.cambra group=g", "pub x = 1"),
      ...fence("python run name=main.cambra group=g root", "import lib", "lib::x"),
      ...fence("text output", "1"),
    );
    const host = hostFor(p);
    const files = { "lib.cambra": "pub x = 1", "main.cambra": "import lib\nlib::x" };
    expect(await host.run(files, "main.cambra")).toEqual({ ok: true, outputs: ["1"] });
    expect(await host.run({ "main.cambra": "import lib\nlib::x" }, "main.cambra")).toBe(RECORDED_MISS);
  });
});
