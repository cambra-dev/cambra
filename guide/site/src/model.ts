// The block model the build extracts from a chapter and the page reads back:
// fence info strings, `text session` scripts, and `<!-- ... -->` directives,
// as `guide/AUTHORING.md` defines them. Pure functions only, so the build
// (Node) and the page (browser) share them.

/** A fenced block that the site makes interactive. */
export type ProgramKind = "run" | "serve" | "reload" | "check";
/** A fenced block that is shown highlighted and never runs. */
export type DisplayKind = "direction" | "fragment";
/** A fenced block that belongs to the program block above it. */
export type AttachedKind = "output" | "error" | "stdin" | "session";
export type Kind = ProgramKind | DisplayKind | AttachedKind;

const PROGRAM_KINDS: readonly string[] = ["run", "serve", "reload", "check"];
const DISPLAY_KINDS: readonly string[] = ["direction", "fragment"];
const ATTACHED_KINDS: readonly string[] = ["output", "error", "stdin", "session"];

export const isProgramKind = (k: string): k is ProgramKind => PROGRAM_KINDS.includes(k);
export const isDisplayKind = (k: string): k is DisplayKind => DISPLAY_KINDS.includes(k);
export const isAttachedKind = (k: string): k is AttachedKind => ATTACHED_KINDS.includes(k);
export const isKind = (k: string): k is Kind =>
  isProgramKind(k) || isDisplayKind(k) || isAttachedKind(k);

/** A thrown error that names the Markdown line it is about (0-based). */
export class AuthoringError extends Error {
  constructor(
    message: string,
    readonly line: number | null = null,
  ) {
    super(message);
  }
}

// ---------------------------------------------------------------------------
// Info strings

export interface Info {
  lang: string;
  /** The second word, or null when there is none. Not necessarily a `Kind`. */
  word: string | null;
  /** `key=value` words. */
  attrs: Record<string, string>;
  /** Bare words after the kind, such as `root` and `try`. */
  flags: string[];
}

/** Splits `python run name=a.cambra group=shop root` into its parts. */
export function parseInfo(info: string): Info {
  const [lang = "", word = null, ...rest] = info.trim().split(/\s+/).filter((w) => w !== "");
  return { lang, word, ...parseWords(rest) };
}

function parseWords(words: string[]): { attrs: Record<string, string>; flags: string[] } {
  const attrs: Record<string, string> = {};
  const flags: string[] = [];
  for (const w of words) {
    const eq = w.indexOf("=");
    if (eq > 0) attrs[w.slice(0, eq)] = w.slice(eq + 1);
    else flags.push(w);
  }
  return { attrs, flags };
}

// ---------------------------------------------------------------------------
// Sessions

export type Send =
  | { kind: "http"; method: string; target: string; body: string }
  | { kind: "stdin"; line: string }
  | { kind: "stdin-close" };

export interface Reply {
  status: number;
  body: string;
}

export interface Exchange {
  send: Send;
  /** The expected HTTP reply; null for stdin exchanges, which have none. */
  reply: Reply | null;
  /** Values the program printed after this exchange was sent (`= ` lines). */
  printed: string[];
}

export interface Session {
  /** Values printed before the first exchange: at start, or right after a reload. */
  printed: string[];
  exchanges: Exchange[];
}

const STATUS_LINE = /^(\d{3})(?: (.*))?$/;

/**
 * Parses a `text session` block. `firstLine` is the block's first line in the
 * chapter, for error messages.
 */
export function parseSession(text: string, firstLine = 0): Session {
  const session: Session = { printed: [], exchanges: [] };
  let current: { send: Send; lines: string[]; printed: string[]; at: number } | null = null;

  const finish = () => {
    if (current === null) return;
    const { send, lines, printed, at } = current;
    let reply: Reply | null = null;
    if (send.kind === "http") {
      reply = parseReply(lines);
    } else if (lines.length > 0) {
      throw new AuthoringError(
        `a stdin exchange has no reply, but ${JSON.stringify(lines[0])} follows it; ` +
          "write a printed value as `= value`",
        at,
      );
    }
    session.exchanges.push({ send, reply, printed });
  };

  splitLines(text).forEach((line, i) => {
    const at = firstLine + i;
    if (line.startsWith("> ") || line === ">") {
      finish();
      current = { send: parseSend(line.slice(2), at), lines: [], printed: [], at };
    } else if (line.startsWith("= ")) {
      (current?.printed ?? session.printed).push(line.slice(2));
    } else if (current === null) {
      throw new AuthoringError(
        `a session starts with a \`> \` line or a printed \`= \` value, not ${JSON.stringify(line)}`,
        at,
      );
    } else {
      current.lines.push(line);
    }
  });
  finish();
  return session;
}

function parseSend(text: string, at: number): Send {
  if (text === "stdin-close") return { kind: "stdin-close" };
  if (text === "stdin") return { kind: "stdin", line: "" };
  if (text.startsWith("stdin ")) return { kind: "stdin", line: text.slice("stdin ".length) };
  const m = /^([A-Z]+) (\/\S*)(?: ([\s\S]*))?$/.exec(text);
  if (!m) {
    throw new AuthoringError(
      `cannot read ${JSON.stringify(`> ${text}`)}: expected \`> METHOD /path body\`, ` +
        "`> stdin text` or `> stdin-close`",
      at,
    );
  }
  return { kind: "http", method: m[1], target: m[2], body: m[3] ?? "" };
}

/** A reply is its body, preceded on its first line by a status other than 200. */
function parseReply(lines: string[]): Reply {
  const m = lines.length > 0 ? STATUS_LINE.exec(lines[0]) : null;
  if (m && m[1] !== "200") {
    const first = m[2] === undefined ? [] : [m[2]];
    return { status: Number(m[1]), body: [...first, ...lines.slice(1)].join("\n") };
  }
  return { status: 200, body: lines.join("\n") };
}

/** A reply as a session block writes it. */
export function formatReply(reply: Reply): string {
  if (reply.status === 200) return reply.body;
  return reply.body === "" ? String(reply.status) : `${reply.status} ${reply.body}`;
}

/** An exchange's `> ` line without the `> `, which is also its button label. */
export function formatSend(send: Send): string {
  switch (send.kind) {
    case "http":
      return [send.method, send.target, ...(send.body === "" ? [] : [send.body])].join(" ");
    case "stdin":
      return send.line === "" ? "stdin" : `stdin ${send.line}`;
    case "stdin-close":
      return "stdin-close";
  }
}

/** The path of a request target, without its query. */
export const targetPath = (target: string): string => target.split("?")[0];

/** A block's lines, without the newline that ends the last one. */
export function splitLines(text: string): string[] {
  const body = text.endsWith("\n") ? text.slice(0, -1) : text;
  return body === "" ? [] : body.split("\n");
}

// ---------------------------------------------------------------------------
// Directives: `<!-- try: ... -->` and `<!-- widget: ... -->`

export interface TryDirective {
  kind: "try";
  attrs: Record<string, string>;
  label: string;
  search: string;
  replace: string;
}

export type Directive =
  | TryDirective
  | { kind: "widget"; name: string; attrs: Record<string, string> }
  | { kind: "widget-end" };

/**
 * Reads an HTML block that is one comment. Returns null for any other HTML,
 * including comments that are not directives.
 *
 * `<!-- try: Label | search => replace -->` splits at the first `|` and the
 * first `=>` after it, so a label cannot contain `|` and a search text cannot
 * contain `=>`. `\n` in the search or the replacement is a line break.
 * `<!-- try id=name: ... -->` addresses the block `id=name`.
 */
export function parseDirective(html: string, line: number | null = null): Directive | null {
  const comment = /^<!--([\s\S]*?)-->$/.exec(html.trim());
  if (!comment) return null;
  const body = comment[1].trim();

  const tryMatch = /^try\b([^:]*):([\s\S]*)$/.exec(body);
  if (tryMatch) {
    const { attrs } = parseWords(tryMatch[1].trim().split(/\s+/).filter((w) => w !== ""));
    const rest = tryMatch[2];
    const bar = rest.indexOf("|");
    const arrow = bar < 0 ? -1 : rest.indexOf("=>", bar + 1);
    if (bar < 0 || arrow < 0) {
      throw new AuthoringError(
        "a try directive reads `<!-- try: Label | search => replace -->`",
        line,
      );
    }
    // `\n` is a line break, so an edit can span lines.
    const unescape = (t: string) => t.trim().replace(/\\n/g, "\n");
    const label = rest.slice(0, bar).trim();
    const search = unescape(rest.slice(bar + 1, arrow));
    const replace = unescape(rest.slice(arrow + 2));
    if (label === "" || search === "") {
      throw new AuthoringError("a try directive needs a label and a search text", line);
    }
    return { kind: "try", attrs, label, search, replace };
  }

  const widget = /^widget:\s*(\S+)([\s\S]*)$/.exec(body);
  if (widget) {
    const { attrs } = parseWords(widget[2].trim().split(/\s+/).filter((w) => w !== ""));
    return { kind: "widget", name: widget[1], attrs };
  }
  if (body === "/widget") return { kind: "widget-end" };
  return null;
}

/** `text` with the first occurrence of `search` replaced, or null when there is none. */
export function applyEdit(text: string, search: string, replace: string): string | null {
  const at = text.indexOf(search);
  return at < 0 ? null : text.slice(0, at) + replace + text.slice(at + search.length);
}

/** The number of times `needle` occurs in `haystack`, overlapping occurrences included. */
export function occurrences(haystack: string, needle: string): number {
  let n = 0;
  for (let i = haystack.indexOf(needle); i >= 0; i = haystack.indexOf(needle, i + 1)) n++;
  return n;
}

// ---------------------------------------------------------------------------
// The page model: what the build embeds in each page for the page to hydrate.

export interface Expected {
  kind: "output" | "error";
  text: string;
}

export interface BlockData {
  id: number;
  /** The file this block is: its `name=`, else the name of the file it stands for. */
  file: string;
  /** True when the block names its file, so the page labels the editor with it. */
  named: boolean;
  source: string;
}

export interface TryData {
  label: string;
  /** The block whose text the edit applies to. */
  block: number;
  search: string;
  replace: string;
  expected?: Expected;
}

export interface ProgramData {
  id: number;
  kind: ProgramKind;
  /** The blocks that are its files, in document order. */
  files: number[];
  /** The block that is the file that runs or is checked. */
  root: number;
  /** The block after which the page puts this program's controls. */
  after: number;
  /** For a reload: the serve program it is the next version of. */
  base?: number;
  expected?: Expected;
  stdin?: string;
  session?: Session;
  tries: TryData[];
}

export interface PageData {
  blocks: BlockData[];
  programs: ProgramData[];
}

/** The file name of a block that names none. */
export const DEFAULT_FILE = "main.cambra";

/** A program's files as the editors' texts, which `text` gives per block. */
export function programFiles(
  page: PageData,
  program: ProgramData,
  text: (block: BlockData) => string,
): { files: Record<string, string>; root: string } {
  const blocks = program.files.map((id) => page.blocks[id]);
  const files: Record<string, string> = {};
  for (const b of blocks) files[b.file] = text(b);
  return { files, root: page.blocks[program.root].file };
}
