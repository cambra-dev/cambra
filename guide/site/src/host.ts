// The contract between the guide's pages and the Cambra compiler running in
// the browser. The real host is `public/cambra/cambra-host.js`, an ES module
// built outside this package that exports `createHost(): Promise<CambraHost>`
// and runs the compiler in its own Web Worker. `client/hostLoader.ts` loads it
// on first use and falls back to `recordedHost.ts` when it is missing or fails
// to initialise.

export interface Diagnostic {
  file: string;
  /** UTF-16 offsets into that file's text. */
  from: number;
  to: number;
  message: string;
}

export interface CompileFailure {
  ok: false;
  rendered: string;
  diagnostics: Diagnostic[];
}

/** File name -> source. */
export type Files = Record<string, string>;

export type RunResult = { ok: true; outputs: string[] } | CompileFailure;

export type StartResult =
  | { ok: true; session: number; routes: { method: string; path: string }[]; outputs: string[] }
  | CompileFailure;

export type CheckResult = { ok: true; interface: string } | CompileFailure;

export type ReloadResult = { ok: true; summary: string; outputs: string[] } | CompileFailure;

export interface HttpReply {
  status: number;
  body: string;
  outputs: string[];
}

export interface StdinReply {
  outputs: string[];
  done: boolean;
}

export interface CambraHost {
  /** Compile and run a finite program (optionally with all of stdin up front). */
  run(files: Files, root: string, opts?: { stdin?: string }): Promise<RunResult>;
  /** Check a module on its own; `interface` is what `cambra check` prints. */
  check(files: Files, root: string): Promise<CheckResult>;
  /** Start a long-running program (HTTP routes and/or stdin). */
  start(files: Files, root: string): Promise<StartResult>;
  request(session: number, method: string, target: string, body: string): Promise<HttpReply>;
  /** Feed one stdin line; null closes stdin. */
  stdin(session: number, line: string | null): Promise<StdinReply>;
  reload(session: number, files: Files, root: string): Promise<ReloadResult>;
  stop(session: number): Promise<void>;
}

/** The module at `cambra/cambra-host.js`. */
export interface CambraHostModule {
  createHost(): Promise<CambraHost>;
}
