// The host a page uses when the compiler cannot run in the browser. It answers
// from what the chapter records: a program's `text output` or `text error`,
// and a serve program's `text session`, for exactly the text the chapter
// wrote. Any other program gets `RECORDED_MISS`.

import type {
  CambraHost,
  CompileFailure,
  Files,
  HttpReply,
  RunResult,
  StdinReply,
} from "./host";
import {
  type Exchange,
  type Expected,
  type PageData,
  type ProgramData,
  type Send,
  type Session,
  applyEdit,
  programFiles,
  splitLines,
  targetPath,
} from "./model";

export const UNAVAILABLE = "The in-browser compiler is unavailable here; showing recorded output.";

/**
 * The answer to a program the chapter records nothing for. One frozen object,
 * so the page can tell it from a recorded refusal by identity.
 */
export const RECORDED_MISS: CompileFailure = Object.freeze({
  ok: false as const,
  rendered: UNAVAILABLE,
  diagnostics: Object.freeze([]) as unknown as [],
});

export const NO_RECORDED_SESSION =
  "The in-browser compiler is unavailable here, and the chapter records no session for this text.";

export const NO_RECORDED_REPLY =
  "No recorded reply to this request; the in-browser compiler is unavailable here.";

export type Recording =
  | { kind: "run"; files: Files; root: string; stdin?: string; expected: Expected }
  | { kind: "check"; files: Files; root: string; expected: Expected }
  | { kind: "serve"; files: Files; root: string; session?: Session; refusal?: string }
  | { kind: "reload"; files: Files; root: string; expected?: Expected; session?: Session };

/** Everything a page records: each program as written, and each try whose result it states. */
export function recordingsFromPage(page: PageData): Recording[] {
  const out: Recording[] = [];
  for (const p of page.programs) {
    out.push(...recordingsOf(p, programFiles(page, p, (b) => b.source), p.expected));
    for (const t of p.tries) {
      if (t.expected === undefined) continue;
      const edited = programFiles(page, p, (b) =>
        b.id === t.block ? (applyEdit(b.source, t.search, t.replace) ?? b.source) : b.source,
      );
      // A try's program is a new one: it keeps the stdin, not the session.
      out.push(...recordingsOf({ ...p, session: undefined }, edited, t.expected));
    }
  }
  return out;
}

function recordingsOf(
  p: ProgramData,
  { files, root }: { files: Files; root: string },
  expected: Expected | undefined,
): Recording[] {
  switch (p.kind) {
    case "run":
      return expected === undefined ? [] : [{ kind: "run", files, root, stdin: p.stdin, expected }];
    case "check":
      return expected === undefined ? [] : [{ kind: "check", files, root, expected }];
    case "serve":
      return [
        {
          kind: "serve",
          files,
          root,
          session: p.session,
          refusal: expected?.kind === "error" ? expected.text : undefined,
        },
      ];
    case "reload":
      return [{ kind: "reload", files, root, expected, session: p.session }];
  }
}

const sameFiles = (a: Files, b: Files): boolean => {
  const keys = Object.keys(a);
  return keys.length === Object.keys(b).length && keys.every((k) => b[k] === a[k]);
};

const trimEnd = (s: string | undefined) => (s ?? "").replace(/\n+$/, "");

const refused = (text: string): CompileFailure => ({ ok: false, rendered: text, diagnostics: [] });

interface Playback {
  script: Session;
  /** The index of the first exchange not yet played. */
  next: number;
  http: boolean;
}

function sameSend(a: Send, b: Send): boolean {
  if (a.kind === "http" && b.kind === "http") {
    return a.method === b.method && a.target === b.target && a.body === b.body;
  }
  if (a.kind === "stdin" && b.kind === "stdin") return a.line === b.line;
  return a.kind === b.kind;
}

/**
 * Plays the next exchange at or after the playback position that sends the
 * same thing, so a script played in order answers as the chapter says, and
 * skipping ahead skips exchanges. Going back finds nothing.
 */
function play(p: Playback, send: Send): Exchange | null {
  for (let i = p.next; i < p.script.exchanges.length; i++) {
    if (sameSend(p.script.exchanges[i].send, send)) {
      p.next = i + 1;
      return p.script.exchanges[i];
    }
  }
  return null;
}

const EMPTY: Session = { printed: [], exchanges: [] };

const playback = (script: Session | undefined): Playback => ({
  script: script ?? EMPTY,
  next: 0,
  http: (script ?? EMPTY).exchanges.some((e) => e.send.kind === "http"),
});

export function createRecordedHost(recordings: Recording[]): CambraHost {
  const sessions = new Map<number, Playback>();
  let nextSession = 1;
  const find = <K extends Recording["kind"]>(kind: K, files: Files, root: string) =>
    recordings.filter(
      (r): r is Extract<Recording, { kind: K }> =>
        r.kind === kind && r.root === root && sameFiles(r.files, files),
    );
  const sessionOf = (id: number): Playback => {
    const s = sessions.get(id);
    if (s === undefined) throw new Error(`no running session ${id}`);
    return s;
  };

  return {
    async run(files, root, opts): Promise<RunResult> {
      const hit = find("run", files, root).find((r) => trimEnd(r.stdin) === trimEnd(opts?.stdin));
      if (hit === undefined) return RECORDED_MISS;
      return hit.expected.kind === "output"
        ? { ok: true, outputs: splitLines(hit.expected.text) }
        : refused(hit.expected.text);
    },

    async check(files, root) {
      const hit = find("check", files, root)[0];
      if (hit === undefined) return RECORDED_MISS;
      return hit.expected.kind === "output"
        ? { ok: true, interface: hit.expected.text }
        : refused(hit.expected.text);
    },

    async start(files, root) {
      const hit = find("serve", files, root)[0];
      if (hit === undefined) return RECORDED_MISS;
      if (hit.refusal !== undefined) return refused(hit.refusal);
      const session = nextSession++;
      const p = playback(hit.session);
      sessions.set(session, p);
      const routes = new Map<string, { method: string; path: string }>();
      for (const e of p.script.exchanges) {
        if (e.send.kind !== "http") continue;
        const route = { method: e.send.method, path: targetPath(e.send.target) };
        routes.set(`${route.method} ${route.path}`, route);
      }
      return { ok: true, session, routes: [...routes.values()], outputs: p.script.printed };
    },

    async request(session, method, target, body): Promise<HttpReply> {
      const hit = play(sessionOf(session), { kind: "http", method, target, body });
      if (hit === null || hit.reply === null) {
        return { status: 503, body: NO_RECORDED_REPLY, outputs: [] };
      }
      return { status: hit.reply.status, body: hit.reply.body, outputs: hit.printed };
    },

    async stdin(session, line): Promise<StdinReply> {
      const p = sessionOf(session);
      const send: Send = line === null ? { kind: "stdin-close" } : { kind: "stdin", line };
      const hit = play(p, send);
      // A program that serves no route ends when its input does.
      const done = line === null && !p.http;
      if (done) sessions.delete(session);
      return { outputs: hit?.printed ?? [], done };
    },

    async reload(session, files, root) {
      sessionOf(session);
      const hit = find("reload", files, root)[0];
      if (hit === undefined) return RECORDED_MISS;
      // A refused reload leaves the previous version running, and the chapter
      // records the session that goes on with it after the refusal.
      if (hit.expected?.kind === "error") {
        if (hit.session !== undefined) sessions.set(session, playback(hit.session));
        return refused(hit.expected.text);
      }
      sessions.set(session, playback(hit.session));
      return {
        ok: true,
        summary: hit.expected?.text ?? "",
        outputs: hit.session?.printed ?? [],
      };
    },

    async stop(session) {
      sessions.delete(session);
    },
  };
}
