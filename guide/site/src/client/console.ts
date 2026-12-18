// The console of a `serve` program and of each `reload` after it: a button for
// each distinct request of the chapter's session, a request line, a stdin
// line, and a log that reads like a `text session` block.
//
// The log records what the running program answers and never compares it with
// the chapter's session: the reader may send the requests in any order and any
// number of times, so a reply that differs from the session's is not a fault.
// The guide's tests check the session against the compiler.

import type { CompileFailure, HttpReply } from "../host";
import {
  type Reply,
  type Send,
  type Session,
  formatReply,
  formatSend,
} from "../model";
import { NO_RECORDED_SESSION, RECORDED_MISS } from "../recordedHost";
import { button, h } from "./dom";
import type { ActiveHost } from "./hostLoader";

/** How many requests the concurrency button sends at once. */
export const CONCURRENT = 50;

/** The label of a log that shows the chapter's session, before the program has started. */
export const EXAMPLE_SESSION = "Example session";

/**
 * The requests a session's buttons send: each distinct `> ` line once, in the
 * order the session first sends it. Two sends are the same request when they
 * format to the same line, which is the same method, target and body.
 */
export function distinctSends(script: Session | undefined): Send[] {
  const seen = new Map<string, Send>();
  for (const e of script?.exchanges ?? []) {
    const line = formatSend(e.send);
    if (!seen.has(line)) seen.set(line, e.send);
  }
  return [...seen.values()];
}

export class SessionLog {
  readonly el = h("div", { class: "cb-log", role: "log", "aria-live": "polite" });
  private readonly label = h("div", { class: "cb-log-label" });
  private readonly lines = h("pre", { class: "cb-log-lines" });

  constructor() {
    this.el.append(this.label, this.lines);
  }

  reset(label: string): void {
    this.label.textContent = label;
    this.lines.replaceChildren();
  }

  private line(cls: string, text: string): void {
    if (this.lines.childNodes.length > 0) this.lines.append("\n");
    this.lines.append(h("span", { class: cls }, text));
    this.el.scrollTop = this.el.scrollHeight;
  }

  sent(text: string): void {
    this.line("cb-log-sent", `> ${text}`);
  }

  reply(reply: Reply): void {
    this.line("cb-log-reply", formatReply(reply));
  }

  printed(values: string[]): void {
    for (const v of values) this.line("cb-log-printed", `= ${v}`);
  }

  note(text: string): void {
    this.line("cb-log-note", text);
  }

  error(text: string): void {
    this.line("cb-log-error", text);
  }

  /** The script as the chapter writes it, before the reader starts the program. */
  showScript(script: Session | undefined): void {
    this.reset(EXAMPLE_SESSION);
    if (script === undefined) return;
    this.printed(script.printed);
    for (const e of script.exchanges) {
      this.sent(formatSend(e.send));
      if (e.reply !== null) this.reply(e.reply);
      this.printed(e.printed);
    }
  }
}

export interface ServeHooks {
  files(): { files: Record<string, string>; root: string };
  diagnostics(failure: CompileFailure | null): void;
  host(): Promise<ActiveHost>;
}

/**
 * What offering a stage's version to the running program did. A refused
 * reload leaves the previous version running, and the stage's session talks to
 * it; a failure leaves nothing to talk to.
 */
export type ReloadOutcome = "reloaded" | "refused" | "failed";

/** A stage of a serve program: its first version (0), or the reload at that index. */
export interface Stage {
  console: SessionConsole;
  /** Offers this stage's version to the running program; absent for stage 0. */
  reload?: () => Promise<ReloadOutcome>;
}

/**
 * The running session of one serve program, shared by its console and the
 * consoles of the reloads after it.
 */
export class ServeController {
  session: number | null = null;
  active: ActiveHost | null = null;
  routes: { method: string; path: string }[] = [];
  /** The last stage the running program has been offered, whether it took the version or refused it. */
  version = 0;
  readonly stages: Stage[] = [];
  private readonly listeners = new Set<() => void>();

  constructor(private readonly hooks: ServeHooks) {}

  onChange(fn: () => void): void {
    this.listeners.add(fn);
  }

  private changed(): void {
    for (const fn of this.listeners) fn();
  }

  private get log(): SessionLog {
    return this.stages[0].console.log;
  }

  /** Starts the program from its editors, stopping a running one first. */
  async start(): Promise<boolean> {
    await this.stop(false);
    const { files, root } = this.hooks.files();
    this.hooks.diagnostics(null);
    this.log.reset("Session");
    this.log.note("Starting…");
    try {
      this.active = await this.hooks.host();
      const result = await this.active.host.start(files, root);
      this.log.reset("Session");
      if (!result.ok) {
        if (result === RECORDED_MISS) this.log.note(NO_RECORDED_SESSION);
        else this.log.error(result.rendered);
        this.hooks.diagnostics(result);
        return false;
      }
      this.session = result.session;
      this.routes = result.routes;
      this.version = 0;
      const routes = result.routes.map((r) => `${r.method} ${r.path}`).join(", ");
      this.log.note(routes ? `Started. Routes: ${routes}.` : "Started.");
      this.log.printed(result.outputs);
      return true;
    } catch (e) {
      this.log.error(`The host failed: ${e instanceof Error ? e.message : String(e)}`);
      return false;
    } finally {
      this.changed();
    }
  }

  async stop(say = true): Promise<void> {
    if (this.session === null || this.active === null) return;
    const session = this.session;
    this.session = null;
    try {
      await this.active.host.stop(session);
    } finally {
      if (say) this.log.note("Stopped.");
      this.changed();
    }
  }

  /** The running session, started first if there is none; null when it cannot start. */
  async ensure(): Promise<number | null> {
    if (this.session !== null) return this.session;
    return (await this.start()) ? this.session : null;
  }

  /** Marks the session ended by the program itself. */
  ended(): void {
    this.session = null;
    this.changed();
  }

  /**
   * Plays the chapter's scripts as the guide's test does: a fresh start,
   * the first session, then each reload and its session up to `stage`.
   */
  async replayThrough(stage: number): Promise<void> {
    if (!(await this.start())) return;
    for (let i = 0; i <= stage; i++) {
      const s = this.stages[i];
      if (s.reload !== undefined && (await s.reload()) === "failed") return;
      if (!(await s.console.playAll())) return;
    }
  }
}

/**
 * One stage's console. Its request buttons and request lines talk to the
 * controller's session; a reload's console reloads to its version first.
 */
export class SessionConsole {
  readonly el: HTMLElement;
  readonly log = new SessionLog();
  /** This console's index in `ctl.stages`. */
  readonly stage: number;
  private fresh = true;

  constructor(
    private readonly ctl: ServeController,
    private readonly script: Session | undefined,
    reload?: () => Promise<ReloadOutcome>,
  ) {
    this.stage = ctl.stages.length;
    ctl.stages.push({ console: this, reload });
    const exchanges = script?.exchanges ?? [];
    const hasHttp = exchanges.some((e) => e.send.kind === "http");
    const hasStdin = exchanges.some((e) => e.send.kind !== "http");

    const buttons = h(
      "div",
      { class: "cb-exchanges", role: "group", "aria-label": "Requests of the example session" },
      ...distinctSends(script).map((send) => this.sendButton(send)),
    );
    const request = this.requestLine();
    const stdin = this.stdinLine();
    const update = () => {
      const running = ctl.session !== null;
      request.hidden = !(hasHttp || (running ? ctl.routes.length > 0 : !hasStdin));
      stdin.hidden = !(hasStdin || (running ? ctl.routes.length === 0 : !hasHttp));
      const list = request.querySelector("datalist")!;
      list.replaceChildren(...ctl.routes.map((r) => h("option", { value: r.path })));
    };
    ctl.onChange(update);
    update();

    this.el = h(
      "div",
      { class: "cb-console" },
      exchanges.length ? buttons : null,
      request,
      stdin,
      this.log.el,
    );
    this.log.showScript(script);
  }

  /** The session running this stage's version, started and reloaded as needed. */
  private async session(): Promise<{ host: ActiveHost; session: number } | null> {
    const session = await this.ctl.ensure();
    if (session === null || this.ctl.active === null) return null;
    if (this.ctl.version !== this.stage) {
      const reload = this.ctl.stages[this.stage].reload;
      if (reload !== undefined && (await reload()) === "failed") return null;
    }
    return this.ctl.session === null ? null : { host: this.ctl.active, session: this.ctl.session };
  }

  /** Replaces the example session with the live log the first time this console sends. */
  private begin(): void {
    if (this.fresh && this.stage > 0) this.log.reset("Session");
    this.fresh = false;
  }

  async send(send: Send): Promise<boolean> {
    const s = await this.session();
    if (s === null) return false;
    this.begin();
    this.log.sent(formatSend(send));
    try {
      if (send.kind === "http") {
        const r = await s.host.host.request(s.session, send.method, send.target, send.body);
        this.log.reply(r);
        this.log.printed(r.outputs);
      } else {
        const line = send.kind === "stdin" ? send.line : null;
        const r = await s.host.host.stdin(s.session, line);
        this.log.printed(r.outputs);
        if (r.done) {
          this.log.note("The program finished.");
          this.ctl.ended();
        }
      }
      return true;
    } catch (e) {
      this.log.error(`The host failed: ${e instanceof Error ? e.message : String(e)}`);
      return false;
    }
  }

  /** Sends every exchange of the script in order, stopping at the first failure. */
  async playAll(): Promise<boolean> {
    if (this.stage > 0) {
      this.fresh = true;
      this.begin();
    }
    for (const e of this.script?.exchanges ?? []) {
      if (!(await this.send(e.send))) return false;
    }
    return true;
  }

  /** A button that sends one request each time it is pressed. */
  private sendButton(send: Send): HTMLElement {
    const label = formatSend(send);
    const once = button(label, () => void this.send(send), { class: "cb-exchange" });
    if (send.kind !== "http") return once;
    const http = send;
    const many = button(`×${CONCURRENT}`, () => void this.concurrently(http), {
      class: "cb-exchange-many",
      title: `Send ${label} ${CONCURRENT} times at once`,
      "aria-label": `Send ${label} ${CONCURRENT} times at once`,
    });
    return h("span", { class: "cb-exchange-pair" }, once, many);
  }

  private async concurrently(send: Extract<Send, { kind: "http" }>): Promise<void> {
    const s = await this.session();
    if (s === null) return;
    this.begin();
    this.log.sent(`${formatSend(send)}   ×${CONCURRENT} at once`);
    let replies: HttpReply[];
    try {
      replies = await Promise.all(
        Array.from({ length: CONCURRENT }, () =>
          s.host.host.request(s.session, send.method, send.target, send.body),
        ),
      );
    } catch (e) {
      this.log.error(`The host failed: ${e instanceof Error ? e.message : String(e)}`);
      return;
    }
    const tally = new Map<string, number>();
    for (const r of replies) {
      const key = formatReply(r);
      tally.set(key, (tally.get(key) ?? 0) + 1);
    }
    for (const [reply, n] of tally) this.log.note(`${n} × ${reply === "" ? "(empty)" : reply}`);
    this.log.printed(replies.flatMap((r) => r.outputs));
  }

  private requestLine(): HTMLFormElement {
    const listId = `cb-routes-${Math.random().toString(36).slice(2)}`;
    const method = h(
      "select",
      { "aria-label": "Method" },
      ...["GET", "POST", "PUT", "PATCH", "DELETE"].map((m) => h("option", { value: m }, m)),
    );
    const firstHttp = this.script?.exchanges.find((e) => e.send.kind === "http")?.send;
    if (firstHttp?.kind === "http") method.value = firstHttp.method;
    const path = h("input", {
      type: "text",
      "aria-label": "Path",
      placeholder: "/path",
      list: listId,
      value: firstHttp?.kind === "http" ? firstHttp.target : "/",
      spellcheck: "false",
    });
    const body = h("input", { type: "text", "aria-label": "Body", placeholder: "body", spellcheck: "false" });
    const form = h(
      "form",
      { class: "cb-request" },
      method,
      path,
      body,
      h("button", { type: "submit" }, "Send"),
      h("datalist", { id: listId }),
    );
    form.addEventListener("submit", (ev) => {
      ev.preventDefault();
      void this.send({ kind: "http", method: method.value, target: path.value || "/", body: body.value });
    });
    return form;
  }

  private stdinLine(): HTMLFormElement {
    const line = h("input", {
      type: "text",
      "aria-label": "Line of standard input",
      placeholder: "a line of input",
      spellcheck: "false",
    });
    const form = h(
      "form",
      { class: "cb-stdin" },
      h("span", { class: "cb-stdin-label" }, "stdin"),
      line,
      h("button", { type: "submit" }, "Send line"),
      button("End input", () => void this.send({ kind: "stdin-close" })),
    );
    form.addEventListener("submit", (ev) => {
      ev.preventDefault();
      void this.send({ kind: "stdin", line: line.value }).then((ok) => {
        if (ok) line.value = "";
      });
    });
    return form;
  }
}
