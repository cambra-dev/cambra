// @vitest-environment jsdom

import { beforeEach, describe, expect, it, vi } from "vitest";

import { renderChapter } from "../build/chapter";
import { createMockHost } from "../mockHost";
import { RECORDED_MISS, UNAVAILABLE, createRecordedHost, recordingsFromPage } from "../recordedHost";
import type { ActiveHost } from "./hostLoader";
import { hydratePage } from "./page";

// jsdom lays nothing out; CodeMirror measures text through ranges.
Range.prototype.getClientRects = () => [] as unknown as DOMRectList;
Range.prototype.getBoundingClientRect = () => new DOMRect();

const fence = (info: string, ...body: string[]) => ["```" + info, ...body, "```", ""];

function mount(lines: string[], active: ActiveHost | ((page: ReturnType<typeof renderChapter>["page"]) => ActiveHost)) {
  const r = renderChapter(lines.join("\n"), { link: (h) => h, image: (s) => s });
  document.body.innerHTML = `<article>${r.html}</article>`;
  const article = document.querySelector("article")!;
  const host = typeof active === "function" ? active(r.page) : active;
  const ctx = hydratePage(article, r.page, async () => host);
  return { article, ctx, page: r.page };
}

const click = (root: ParentNode, label: string) => {
  const b = [...root.querySelectorAll("button")].find((b) => b.textContent === label);
  if (!b) throw new Error(`no button ${label}`);
  b.click();
};
const outputOf = (root: ParentNode) => ({
  label: root.querySelector(".cb-output-label")?.textContent,
  notice: root.querySelector<HTMLElement>(".cb-output-notice")!,
  text: root.querySelector(".cb-output-text")?.textContent,
});

beforeEach(() => {
  document.body.innerHTML = "";
});

describe("run", () => {
  const chapter = [
    ...fence("python run", "x = 1", "x"),
    ...fence("text stdin", "a"),
    ...fence("text output", "1"),
    "<!-- try: Two | x = 1 => x = 2 -->",
    "",
  ];

  it("shows the expected output, then the host's output, and passes stdin", async () => {
    const host = createMockHost({ run: async () => ({ ok: true, outputs: ["1", "2"] }) });
    const { article } = mount(chapter, { kind: "live", host });
    expect(article.querySelector("[data-part-of]")).toBeNull();
    expect(outputOf(article)).toMatchObject({ label: "Expected output", text: "1" });
    click(article, "Run");
    await vi.waitFor(() => expect(outputOf(article).label).toBe("Output"));
    expect(outputOf(article).text).toBe("1\n2");
    expect(host.calls[0]).toEqual({
      method: "run",
      args: [{ "main.cambra": "x = 1\nx" }, "main.cambra", { stdin: "a\n" }],
    });
  });

  it("shows a refusal and underlines its spans", async () => {
    const host = createMockHost({
      run: async () => ({
        ok: false,
        rendered: "error: bad\n --> main.cambra:1:1",
        diagnostics: [{ file: "main.cambra", from: 0, to: 1, message: "bad" }],
      }),
    });
    const { article, ctx } = mount(chapter, { kind: "live", host });
    click(article, "Run");
    await vi.waitFor(() => expect(outputOf(article).label).toBe("Error"));
    expect(outputOf(article).text).toBe("error: bad\n --> main.cambra:1:1");
    await vi.waitFor(() => expect(ctx.editors.get(0)!.view!.dom.querySelector(".cm-lintRange")).not.toBeNull());
  });

  it("applies a try to the editor and runs it, and Reset restores the text", async () => {
    const host = createMockHost();
    const { article, ctx } = mount(chapter, { kind: "live", host });
    click(article, "Two");
    await vi.waitFor(() => expect(host.calls).toHaveLength(1));
    expect(ctx.editors.get(0)!.text()).toBe("x = 2\nx");
    expect(host.calls[0].args[0]).toEqual({ "main.cambra": "x = 2\nx" });
    click(article, "Reset");
    expect(ctx.editors.get(0)!.text()).toBe("x = 1\nx");
    expect(outputOf(article)).toMatchObject({ label: "Expected output", text: "1" });
  });

  it("with the recorded host, answers the text as written and keeps the expected output otherwise", async () => {
    const { article, ctx } = mount(chapter, (page) => ({
      kind: "recorded",
      host: createRecordedHost(recordingsFromPage(page)),
      reason: "test",
    }));
    click(article, "Run");
    await vi.waitFor(() => expect(outputOf(article).label).toBe("Recorded output"));
    expect(outputOf(article).text).toBe("1");
    ctx.editors.get(0)!.setText("x = 3\nx");
    click(article, "Run");
    await vi.waitFor(() => expect(outputOf(article).notice.hidden).toBe(false));
    expect(outputOf(article)).toMatchObject({ label: "Expected output", text: "1" });
    expect(outputOf(article).notice.textContent).toBe(UNAVAILABLE);
    expect(RECORDED_MISS.rendered).toBe(UNAVAILABLE);
  });
});

describe("parts set apart by prose", () => {
  it("stay where the chapter put them, and a part right after the program joins its panel", async () => {
    const host = createMockHost({ run: async () => ({ ok: true, outputs: ["7"] }) });
    const { article } = mount(
      [...fence("python run", "x"), ...fence("text stdin", "a"), "It prints:", "", ...fence("text output", "7")],
      { kind: "live", host },
    );
    const panel = article.querySelector('[data-program="0"]')!;
    expect(panel.querySelector(".cb-stdin-input")).not.toBeNull();
    expect(panel.querySelector(".cb-output")).toBeNull();
    const part = article.querySelector(".cb-part")!;
    expect(part.previousElementSibling?.textContent).toBe("It prints:");
    click(panel, "Run");
    await vi.waitFor(() => expect(outputOf(part).label).toBe("Output"));
    expect(outputOf(part).text).toBe("7");
  });
});

describe("serve", () => {
  const chapter = [
    ...fence("python serve", "v1"),
    ...fence("text session", "> POST /reserve pen", "reserved pen", "= 1", "> GET /last", "pen"),
    ...fence("python reload", "v2"),
    ...fence("text session", "> GET /last", "pen"),
  ];

  it("shows the example session, then starts on the first request and logs the reply", async () => {
    const host = createMockHost({
      start: async () => ({ ok: true, session: 7, routes: [{ method: "POST", path: "/reserve" }], outputs: [] }),
      request: async () => ({ status: 200, body: "reserved pen", outputs: ["1"] }),
    });
    const { article } = mount(chapter, { kind: "live", host });
    const log = article.querySelector(".cb-log-lines")!;
    expect(log.textContent).toBe("> POST /reserve pen\nreserved pen\n= 1\n> GET /last\npen");
    click(article.querySelector('[data-program="0"]')!, "POST /reserve pen");
    await vi.waitFor(() => expect(log.textContent).toMatch(/^Started[\s\S]*= 1$/));
    expect(log.textContent).toBe("Started. Routes: POST /reserve.\n> POST /reserve pen\nreserved pen\n= 1");
    expect(host.calls.map((c) => c.method)).toEqual(["start", "request"]);
    expect(host.calls[1].args).toEqual([7, "POST", "/reserve", "pen"]);
  });

  it("labels the chapter's session as an example until the program starts", async () => {
    const { article } = mount(chapter, { kind: "live", host: createMockHost() });
    const labels = () => [...article.querySelectorAll(".cb-log-label")].map((l) => l.textContent);
    expect(labels()).toEqual(["Example session", "Example session"]);
    click(article.querySelector('[data-program="0"]')!, "Start");
    await vi.waitFor(() => expect(labels()).toEqual(["Session", "Example session"]));
  });

  it("logs a reply that differs from the chapter's session as it is, with no comparison", async () => {
    const host = createMockHost({ request: async () => ({ status: 404, body: "no", outputs: ["9"] }) });
    const { article } = mount(chapter, { kind: "live", host });
    click(article.querySelector('[data-program="0"]')!, "GET /last");
    const log = article.querySelector(".cb-log-lines")!;
    await vi.waitFor(() => expect(log.textContent).toContain("404 no"));
    expect(log.textContent).toBe("Started.\n> GET /last\n404 no\n= 9");
    expect(article.textContent).not.toMatch(/expected/i);
  });

  it("offers one button per distinct request, and each sends as often as it is pressed", async () => {
    const host = createMockHost({ request: async () => ({ status: 200, body: "ok", outputs: [] }) });
    const { article } = mount(
      [
        ...fence("python serve", "v1"),
        ...fence(
          "text session",
          "> POST /reserve pen",
          "reserved pen",
          "> POST /reserve pen",
          "reserved pen",
          "> POST /reserve cap",
          "reserved cap",
          "> POST /reserve pen",
          "sold out",
          "> GET /status",
          "2 pen, 1 cap",
        ),
      ],
      { kind: "live", host },
    );
    const panel = article.querySelector('[data-program="0"]')!;
    expect([...panel.querySelectorAll(".cb-exchange")].map((b) => b.textContent)).toEqual([
      "POST /reserve pen",
      "POST /reserve cap",
      "GET /status",
    ]);
    const requests = () => host.calls.filter((c) => c.method === "request").map((c) => c.args.slice(1));
    click(panel, "POST /reserve cap");
    await vi.waitFor(() => expect(requests()).toHaveLength(1));
    click(panel, "POST /reserve cap");
    await vi.waitFor(() => expect(requests()).toHaveLength(2));
    expect(requests()).toEqual([
      ["POST", "/reserve", "cap"],
      ["POST", "/reserve", "cap"],
    ]);
    // Run all starts afresh and plays the session as written, repeats included.
    click(panel, "Run all");
    await vi.waitFor(() => expect(requests()).toHaveLength(7));
    expect(requests().slice(2).map((r) => r.join(" ").trim())).toEqual([
      "POST /reserve pen",
      "POST /reserve pen",
      "POST /reserve cap",
      "POST /reserve pen",
      "GET /status",
    ]);
  });

  it("reloads the running session with the next version, starting it first", async () => {
    const host = createMockHost({ reload: async () => ({ ok: true, summary: "kept state", outputs: [] }) });
    const { article } = mount(chapter, { kind: "live", host });
    click(article, "Reload with this version");
    const reload = article.querySelector('[data-program="1"]')!;
    await vi.waitFor(() => expect(outputOf(reload).label).toBe("Reloaded"));
    expect(outputOf(reload).text).toBe("kept state");
    expect(host.calls.map((c) => c.method)).toEqual(["start", "reload"]);
    expect(host.calls[1].args).toEqual([1, { "main.cambra": "v2" }, "main.cambra"]);
  });

  it("plays everything up to a reload's session with Run all", async () => {
    const host = createMockHost();
    const { article } = mount(chapter, { kind: "live", host });
    click(article.querySelector('[data-program="1"]')!, "Run all");
    await vi.waitFor(() => expect(host.calls.length).toBe(5));
    expect(host.calls.map((c) => [c.method, ...(c.method === "request" ? [c.args[2]] : [])])).toEqual([
      ["start"],
      ["request", "/reserve"],
      ["request", "/last"],
      ["reload"],
      ["request", "/last"],
    ]);
  });
});

describe("a refused reload", () => {
  it("leaves the previous version running, and Run all plays the session after it", async () => {
    const host = createMockHost({
      reload: async () => ({ ok: false, rendered: "error: refused", diagnostics: [] }),
      request: async () => ({ status: 200, body: "pen", outputs: [] }),
    });
    const { article } = mount(
      [
        ...fence("python serve", "v1"),
        ...fence("text session", "> GET /last", "pen"),
        ...fence("python reload", "v2"),
        ...fence("text error", "refused"),
        ...fence("text session", "> GET /last", "pen"),
      ],
      { kind: "live", host },
    );
    const reload = article.querySelector('[data-program="1"]')!;
    click(reload, "Run all");
    await vi.waitFor(() => expect(host.calls.length).toBe(4));
    expect(host.calls.map((c) => c.method)).toEqual(["start", "request", "reload", "request"]);
    expect(outputOf(reload).label).toBe("Error");
    await vi.waitFor(() => expect(reload.querySelector(".cb-log-lines")!.textContent).toBe("> GET /last\npen"));
    expect(article.querySelector(".cb-log-lines")!.textContent).toContain(
      "Reload refused. The previous version keeps running.",
    );
    // Talking to the refused version's console does not offer the reload again.
    click(reload, "GET /last");
    await vi.waitFor(() => expect(host.calls.length).toBe(5));
    expect(host.calls[4].method).toBe("request");
  });
});

describe("widgets", () => {
  it("turns #### sections into tabs and leaves programs inside them live", () => {
    const { article } = mount(
      [
        "<!-- widget: tabs -->",
        "",
        "Intro.",
        "",
        "#### One",
        "",
        "First.",
        "",
        "#### Two",
        "",
        ...fence("python run", "1"),
        "<!-- /widget -->",
        "",
      ],
      { kind: "live", host: createMockHost() },
    );
    const tabs = [...article.querySelectorAll<HTMLElement>("[role=tab]")];
    expect(tabs.map((t) => t.textContent)).toEqual(["One", "Two"]);
    const panels = [...article.querySelectorAll<HTMLElement>("[role=tabpanel]")];
    expect(panels.map((p) => p.hidden)).toEqual([false, true]);
    expect(article.querySelector(".cb-widget > p")?.textContent).toBe("Intro.");
    tabs[1].click();
    expect(panels.map((p) => p.hidden)).toEqual([true, false]);
    expect(panels[1].querySelector(".cb-editor .cm-editor")).not.toBeNull();
  });

  it("maps stack components to the lines that replace them", () => {
    const { article } = mount(
      [
        "<!-- widget: stack-map -->",
        "",
        ...fence("python fragment", "a = 1", "b = 2", "c = 3"),
        "| Component | Lines | In Cambra |",
        "| --- | --- | --- |",
        "| Postgres | 1 | A `Cell`. |",
        "| Queue | 2-3 | A feed. |",
        "",
        "<!-- /widget -->",
        "",
      ],
      { kind: "live", host: createMockHost() },
    );
    const boxes = [...article.querySelectorAll<HTMLButtonElement>(".sm-box")];
    const lines = [...article.querySelectorAll<HTMLElement>(".sm-line")];
    expect(boxes.map((b) => b.textContent)).toEqual(["Postgres", "Queue"]);
    expect(lines).toHaveLength(3);
    boxes[1].click();
    expect(lines.map((l) => l.classList.contains("is-lit"))).toEqual([false, true, true]);
    expect(boxes[1].getAttribute("aria-pressed")).toBe("true");
    expect(article.querySelector(".sm-note")?.textContent).toContain("A feed.");
    lines[0].dispatchEvent(new MouseEvent("mouseenter"));
    expect(boxes.map((b) => b.classList.contains("is-active"))).toEqual([true, false]);
    expect(article.querySelector(".sm-note code")?.textContent).toBe("Cell");
    expect(article.querySelector("table")).toBeNull();
  });

  it("keeps a stack map's program live below the figure, running the text as written", async () => {
    const host = createMockHost({
      start: async () => ({ ok: true, session: 3, routes: [{ method: "GET", path: "/n" }], outputs: [] }),
      request: async () => ({ status: 200, body: "1", outputs: [] }),
    });
    const { article } = mount(
      [
        "<!-- widget: stack-map -->",
        "",
        ...fence("python serve", "a = 1", "b = 2"),
        ...fence("text session", "> GET /n", "1"),
        "| Component | Lines | In Cambra |",
        "| --- | --- | --- |",
        "| API server | 1-2 | A route. |",
        "",
        "<!-- /widget -->",
        "",
      ],
      { kind: "live", host },
    );
    const widget = article.querySelector(".cb-widget")!;
    expect(widget.querySelectorAll(".sm-line")).toHaveLength(2);
    expect(widget.querySelector(".cm-editor")).toBeNull();
    expect(widget.querySelector("table")).toBeNull();
    const panel = widget.querySelector<HTMLElement>('[data-program="0"]')!;
    expect(panel.previousElementSibling?.matches("[data-block][data-static][hidden]")).toBe(true);
    expect([...panel.querySelectorAll(".cb-actions button")].map((b) => b.textContent)).toEqual([
      "Start",
      "Stop",
      "Run all",
    ]);
    expect(widget.querySelector("[data-part-of]")).toBeNull();
    click(panel, "Run all");
    const log = panel.querySelector(".cb-log-lines")!;
    await vi.waitFor(() => expect(log.textContent).toBe("Started. Routes: GET /n.\n> GET /n\n1"));
    expect(host.calls[0].args).toEqual([{ "main.cambra": "a = 1\nb = 2" }, "main.cambra"]);
  });

  it("keeps the fallback of a stack map whose table it cannot read", () => {
    const warn = vi.spyOn(console, "warn").mockImplementation(() => {});
    const { article } = mount(
      [
        "<!-- widget: stack-map -->",
        "",
        ...fence("python fragment", "a = 1"),
        "| Component | Lines | In Cambra |",
        "| --- | --- | --- |",
        "| Postgres | 4 | out of range |",
        "",
        "<!-- /widget -->",
        "",
      ],
      { kind: "live", host: createMockHost() },
    );
    expect(article.querySelector("table")).not.toBeNull();
    expect(warn).toHaveBeenCalledWith(expect.stringContaining("the program has 1 lines"));
    warn.mockRestore();
  });
});
