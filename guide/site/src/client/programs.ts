// Hydrates a page's program blocks: each block becomes an editor, and each
// program gets its controls and its output after its last block.

import type { CompileFailure } from "../host";
import {
  type AttachedKind,
  type Expected,
  type PageData,
  type ProgramData,
  type TryData,
  applyEdit,
  programFiles,
} from "../model";
import { RECORDED_MISS } from "../recordedHost";
import { type ReloadOutcome, ServeController, SessionConsole } from "./console";
import { button, h } from "./dom";
import { type Editor, createEditor, createStaticEditor } from "./editor";
import type { ActiveHost } from "./hostLoader";

export interface PageContext {
  page: PageData;
  editors: Map<number, Editor>;
  host(): Promise<ActiveHost>;
  /** Each serve program's controller, by program id, for the reloads after it. */
  serves: Map<number, ServeController>;
}

const NOUN: Record<ProgramData["kind"], string> = {
  run: "output",
  check: "interface",
  serve: "output",
  reload: "summary",
};

const ACTION: Record<ProgramData["kind"], string> = {
  run: "Run",
  check: "Check",
  serve: "Start",
  reload: "Reload with this version",
};

export function hydratePrograms(root: ParentNode, ctx: PageContext): void {
  const elements = new Map<number, HTMLElement>();
  for (const el of root.querySelectorAll<HTMLElement>("[data-block]")) {
    elements.set(Number(el.dataset.block), el);
  }
  // A widget may have taken a block over, which leaves its programs out.
  const programs = ctx.page.programs.filter((p) => p.files.every((id) => elements.has(id)));

  for (const program of programs) {
    for (const id of program.files) {
      if (!ctx.editors.has(id)) ctx.editors.set(id, mountEditor(ctx, id, elements.get(id)!));
    }
  }
  for (const program of programs) {
    const { panel, parts } = buildPanel(ctx, program);
    elements.get(program.after)!.after(panel);
    placeParts(root, program, panel, parts);
  }
}

/** A program's live parts, by the kind of block each replaces. */
type Parts = Partial<Record<AttachedKind, HTMLElement>>;

/**
 * Puts each part where the chapter put the block it replaces. A part whose
 * block follows the panel directly joins the panel; one the chapter set apart,
 * after prose, stays there in a box of its own. A part with no block joins the
 * panel. A try's result block and a block with no live part are removed.
 */
function placeParts(root: ParentNode, program: ProgramData, panel: HTMLElement, parts: Parts): void {
  const fallbacks = [...root.querySelectorAll<HTMLElement>(`[data-part-of="${program.id}"]`)];
  const placed = new Set<HTMLElement>();
  for (const f of fallbacks) {
    const part = f.dataset.try === undefined ? parts[f.dataset.kind as AttachedKind] : undefined;
    if (part === undefined || placed.has(part)) {
      f.remove();
    } else if (f.previousElementSibling === panel) {
      panel.append(part);
      f.remove();
    } else {
      f.replaceWith(h("div", { class: "cb-panel cb-part", "data-part-for": program.id }, part));
    }
    if (part !== undefined) placed.add(part);
  }
  for (const part of Object.values(parts)) if (!placed.has(part)) panel.append(part);
}

/** The program whose controls act for a block: its own check or reload, else its program's. */
function controlsOf(page: PageData, block: number): ProgramData | undefined {
  return (
    page.programs.find((p) => p.after === block && (p.kind === "check" || p.kind === "reload")) ??
    page.programs.find((p) => (p.kind === "run" || p.kind === "serve") && p.files.includes(block))
  );
}

function mountEditor(ctx: PageContext, id: number, el: HTMLElement): Editor {
  const block = ctx.page.blocks[id];
  // A widget shows this block itself (see `widgets/stackMap.ts`).
  if (el.dataset.static !== undefined) return createStaticEditor(block.source);
  const program = controlsOf(ctx.page, id);
  const holder = h("div", { class: "cb-editor" });
  el.querySelector("pre")!.replaceWith(holder);
  el.classList.add("is-live");
  if (program?.kind === "reload") {
    const base = ctx.page.programs[program.base!];
    const label = el.querySelector(".cb-file") ?? h("div", { class: "cb-file" });
    label.textContent = `Next version of ${ctx.page.blocks[base.root].file}`;
    el.prepend(label);
  }
  return createEditor(holder, block.source, {
    label: block.named ? `Program ${block.file}` : "Program",
    onSubmit: () =>
      document
        .querySelector<HTMLButtonElement>(`[data-program="${program?.id}"] .cb-primary`)
        ?.click(),
  });
}

/** The blocks a program's Reset restores: a check's and a reload's own, a run's or serve's all. */
const ownBlocks = (p: ProgramData): number[] =>
  p.kind === "check" || p.kind === "reload" ? [p.after] : p.files;

const filesNow = (ctx: PageContext, program: ProgramData) =>
  programFiles(ctx.page, program, (b) => ctx.editors.get(b.id)!.text());

/** Underlines a failure's spans in the editors of the files they name; null clears them. */
function showDiagnostics(ctx: PageContext, program: ProgramData, failure: CompileFailure | null) {
  for (const id of program.files) {
    const file = ctx.page.blocks[id].file;
    const spans = failure?.diagnostics.filter((d) => d.file === file) ?? [];
    ctx.editors.get(id)!.showDiagnostics(spans);
  }
}

const errorText = (e: unknown) => (e instanceof Error ? e.message : String(e));

type Tone = "expected" | "ok" | "error" | "running";

class OutputPane {
  readonly el = h("div", { class: "cb-output", "aria-live": "polite" });
  private readonly label = h("div", { class: "cb-output-label" });
  private readonly notice = h("p", { class: "cb-output-notice" });
  private readonly text = h("pre", { class: "cb-output-text" });

  constructor(private readonly kind: ProgramData["kind"]) {
    this.el.append(this.label, this.notice, this.text);
    this.el.hidden = true;
  }

  show(tone: Tone, label: string, text: string, notice = ""): void {
    this.el.hidden = false;
    this.el.dataset.tone = tone;
    this.label.textContent = label;
    this.notice.textContent = notice;
    this.notice.hidden = notice === "";
    this.text.textContent = text;
    this.text.hidden = text === "";
  }

  /** What the chapter says the program produces, or nothing when it says nothing. */
  expected(expected: Expected | undefined, notice = ""): void {
    if (expected === undefined) {
      if (notice === "") this.el.hidden = true;
      else this.show("expected", "", "", notice);
      return;
    }
    const label = expected.kind === "error" ? "Expected error" : `Expected ${NOUN[this.kind]}`;
    this.show("expected", label, expected.text, notice);
  }

  /**
   * A run, check or reload result: the output, the refusal, or, from the
   * recorded host, the notice that it records nothing for this text.
   */
  result(
    active: ActiveHost,
    result: { ok: true; text: string } | CompileFailure,
    expected: Expected | undefined,
  ): void {
    const recorded = active.kind === "recorded";
    if (result === RECORDED_MISS) {
      this.expected(expected, result.rendered);
    } else if (result.ok) {
      const label = recorded ? `Recorded ${NOUN[this.kind]}` : NOUN[this.kind];
      this.show("ok", label.charAt(0).toUpperCase() + label.slice(1), result.text || "(nothing)");
    } else {
      this.show("error", recorded ? "Recorded error" : "Error", result.rendered);
    }
  }
}

function buildPanel(ctx: PageContext, program: ProgramData): { panel: HTMLElement; parts: Parts } {
  const pane = new OutputPane(program.kind);
  /** The result the chapter states for the text in the editors: the program's, or the last try's. */
  let expected = program.expected;
  let busy = false;
  let consoleEl: HTMLElement | null = null;
  let extra: HTMLElement[] = [];
  let primary: () => Promise<void>;
  let resetSession = () => {};
  let status: HTMLElement | null = null;

  const panel = h("div", { class: `cb-panel cb-panel-${program.kind}`, "data-program": program.id });
  const guarded = (fn: () => Promise<void>) => async () => {
    if (busy) return;
    busy = true;
    panel.classList.add("is-busy");
    try {
      await fn();
    } catch (e) {
      pane.show("error", "Host error", errorText(e));
    } finally {
      busy = false;
      panel.classList.remove("is-busy");
    }
  };

  const stdin =
    program.stdin === undefined
      ? null
      : h("textarea", {
          class: "cb-stdin-input",
          rows: Math.min(8, program.stdin.split("\n").length),
          spellcheck: "false",
          "aria-label": "Standard input",
        });
  if (stdin !== null) stdin.value = program.stdin!;

  /** Compiles and runs the editors' text with `act`, then shows its result. */
  const compile = (running: string, act: (a: ActiveHost) => Promise<{ ok: true; text: string } | CompileFailure>) =>
    guarded(async () => {
      showDiagnostics(ctx, program, null);
      pane.show("running", running, "");
      const active = await ctx.host();
      const result = await act(active);
      pane.result(active, result, expected);
      if (!result.ok) showDiagnostics(ctx, program, result);
    });

  switch (program.kind) {
    case "run":
      primary = compile("Running…", async ({ host }) => {
        const { files, root } = filesNow(ctx, program);
        const opts = stdin === null ? undefined : { stdin: withFinalNewline(stdin.value) };
        const r = await host.run(files, root, opts);
        return r.ok ? { ok: true, text: r.outputs.join("\n") } : r;
      });
      break;

    case "check":
      primary = compile("Checking…", async ({ host }) => {
        const { files, root } = filesNow(ctx, program);
        const r = await host.check(files, root);
        return r.ok ? { ok: true, text: r.interface } : r;
      });
      break;

    case "serve": {
      const ctl = new ServeController({
        files: () => filesNow(ctx, program),
        diagnostics: (f) => showDiagnostics(ctx, program, f),
        host: () => ctx.host(),
      });
      ctx.serves.set(program.id, ctl);
      const sessionConsole = new SessionConsole(ctl, program.session);
      resetSession = () => {
        if (ctl.session !== null) return;
        if (program.expected?.kind === "error") {
          sessionConsole.log.reset("Expected error");
          sessionConsole.log.error(program.expected.text);
        } else {
          sessionConsole.log.showScript("Expected session", program.session);
        }
      };
      resetSession();
      primary = guarded(async () => {
        await ctl.start();
      });
      const stop = button("Stop", () => void ctl.stop(), { disabled: true });
      const runAll = button("Run all", () => void ctl.replayThrough(0), {
        title: "Start afresh and send every exchange of the session in order",
      });
      status = h("span", { class: "cb-status" }, "Not running");
      ctl.onChange(() => {
        stop.disabled = ctl.session === null;
        status!.textContent = ctl.session === null ? "Not running" : "Running";
        panel.classList.toggle("is-running", ctl.session !== null);
      });
      extra = [stop, runAll];
      consoleEl = sessionConsole.el;
      break;
    }

    case "reload": {
      const ctl = ctx.serves.get(program.base!)!;
      let stage = 0;
      const reload = async (): Promise<ReloadOutcome> => {
        try {
          const session = await ctl.ensure();
          if (session === null || ctl.active === null) {
            pane.show("error", "Not reloaded", "", "The program above did not start.");
            return "failed";
          }
          const { files, root } = filesNow(ctx, program);
          showDiagnostics(ctx, program, null);
          pane.show("running", "Reloading…", "");
          const r = await ctl.active.host.reload(session, files, root);
          // The first console logs the whole session, so it records the reload too.
          const first = ctl.stages[0].console.log;
          ctl.version = stage;
          if (!r.ok) {
            pane.result(ctl.active, r, expected);
            showDiagnostics(ctx, program, r);
            first.note("Reload refused. The previous version keeps running.");
            return "refused";
          }
          const label = ctl.active.kind === "recorded" ? "Reloaded (recorded)" : "Reloaded";
          pane.show("ok", label, r.summary);
          first.note(r.summary === "" ? "Reloaded." : `Reloaded: ${r.summary}`);
          (program.session === undefined ? first : sessionConsole.log).printed(r.outputs);
          return "reloaded";
        } catch (e) {
          pane.show("error", "Host error", errorText(e));
          return "failed";
        }
      };
      const sessionConsole = new SessionConsole(ctl, program.session, reload);
      stage = sessionConsole.stage;
      primary = guarded(async () => {
        await reload();
      });
      extra = [
        button("Run all", () => void ctl.replayThrough(stage), {
          title: "Start afresh, play the sessions above, reload, and play this session",
        }),
      ];
      // A reload without a session of its own is talked to through the console above.
      consoleEl = program.session === undefined ? null : sessionConsole.el;
      break;
    }
  }

  const reset = () => {
    for (const id of ownBlocks(program)) {
      const editor = ctx.editors.get(id)!;
      editor.setText(editor.original);
    }
    showDiagnostics(ctx, program, null);
    if (stdin !== null) stdin.value = program.stdin!;
    expected = program.expected;
    pane.expected(program.kind === "serve" ? undefined : expected);
    resetSession();
  };

  const applyTry = (t: TryData) => {
    const editor = ctx.editors.get(t.block)!;
    const edited = applyEdit(editor.original, t.search, t.replace);
    if (edited === null) return;
    editor.setText(edited);
    const at = editor.original.indexOf(t.search);
    editor.select(at, at + t.replace.length);
    expected = t.expected;
    void primary();
  };

  const actions = h(
    "div",
    { class: "cb-actions" },
    button(ACTION[program.kind], () => void primary(), {
      class: "cb-primary",
      title: `${ACTION[program.kind]} (${SUBMIT_KEY} in the editor)`,
    }),
    ...extra,
    // A program shown read-only has nothing to restore.
    ...(ownBlocks(program).every((b) => ctx.editors.get(b)!.view === null)
      ? []
      : [button("Reset", reset, { title: "Restore the text the chapter wrote" })]),
    status,
  );
  const tries =
    program.tries.length === 0
      ? null
      : h(
          "div",
          { class: "cb-tries", role: "group", "aria-label": "Edits to try" },
          h("span", { class: "cb-tries-label" }, "Try"),
          ...program.tries.map((t) =>
            button(t.label, () => applyTry(t), {
              class: "cb-try",
              title: `Replace “${t.search}” with “${t.replace}”, then ${ACTION[program.kind].toLowerCase()}`,
            }),
          ),
        );

  if (program.kind !== "serve") pane.expected(expected);
  panel.append(actions, ...(tries ? [tries] : []));
  const stdinBlock =
    stdin &&
    h("label", { class: "cb-stdin-block" }, h("span", { class: "cb-stdin-label" }, "stdin"), stdin);
  // In the order a part without a block joins the panel.
  const parts: Parts = {};
  if (stdinBlock) parts.stdin = stdinBlock;
  if (program.kind !== "serve") parts.output = parts.error = pane.el;
  if (consoleEl) parts.session = consoleEl;
  return { panel, parts };
}

const SUBMIT_KEY = /Mac|iPhone|iPad/.test(globalThis.navigator?.platform ?? "") ? "⌘↩" : "Ctrl+Enter";

/** Standard input as a pipe delivers it: every line ends in a newline. */
const withFinalNewline = (s: string) => (s === "" || s.endsWith("\n") ? s : `${s}\n`);
