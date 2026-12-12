// One chapter's Markdown -> the HTML of its article and the page model the
// page hydrates from. The HTML is the fallback the page shows without script:
// every block as a plain code block, as GitHub shows it.

import MarkdownIt from "markdown-it";
import type Token from "markdown-it/lib/token.mjs";

import {
  type AttachedKind,
  AuthoringError,
  type BlockData,
  DEFAULT_FILE,
  type DisplayKind,
  type Expected,
  type PageData,
  type ProgramData,
  type ProgramKind,
  type TryDirective,
  isAttachedKind,
  isDisplayKind,
  isKind,
  isProgramKind,
  occurrences,
  parseDirective,
  parseInfo,
  parseSession,
} from "../model";

/** Fence languages whose code is Cambra, and so is highlighted as Cambra. */
const CAMBRA_LANGS = new Set(["python", "cambra"]);

export const DIRECTION_LABEL = "Direction — decided, not running yet";

export interface ChapterLinks {
  link(href: string): string;
  image(src: string): string;
}

export interface RenderedChapter {
  /** The text of the first `#` heading, or null. */
  title: string | null;
  html: string;
  page: PageData;
  /** Problems that do not stop the build, such as an unknown block kind. */
  warnings: string[];
}

/**
 * A block that belongs to a program. The page replaces it with its live
 * counterpart, or removes it when it is a try's result. `program` is set once
 * the chapter's programs are known, before rendering.
 */
interface AttachedMeta {
  role: "attached";
  kind: AttachedKind;
  try: boolean;
  program: number;
}

type FenceMeta =
  | { role: "block"; block: number }
  | { role: DisplayKind }
  | AttachedMeta
  | { role: "plain"; cambra: boolean };

interface BlockInfo {
  kind: ProgramKind;
  group: string | null;
  root: boolean;
  line: number;
  /** For a reload: the nearest serve block above it. */
  serve: number | null;
}

interface PendingTry {
  block: number;
  directive: TryDirective;
  line: number;
  expected?: Expected;
  expectedMeta?: AttachedMeta;
}

interface Attachment {
  block: number;
  kind: AttachedKind;
  text: string;
  /** The block's first line of text. */
  line: number;
  meta: AttachedMeta;
}

/** A fenced block's text without the newline that ends its last line. */
const blockText = (token: Token): string =>
  token.content.endsWith("\n") ? token.content.slice(0, -1) : token.content;

const md = new MarkdownIt({ html: true, linkify: true });
const esc = md.utils.escapeHtml;

md.renderer.rules.fence = (tokens, idx, _options, env: { blocks: BlockData[] }) => {
  const token = tokens[idx];
  const meta = token.meta as FenceMeta;
  const code = `<code>${esc(blockText(token))}</code>`;
  switch (meta.role) {
    case "block": {
      const block = env.blocks[meta.block];
      const label = block.named ? `<div class="cb-file">${esc(block.file)}</div>` : "";
      return `<div class="cb-block" data-block="${block.id}">${label}<pre class="cb-code">${code}</pre></div>\n`;
    }
    case "direction":
      return (
        `<div class="cb-direction"><div class="cb-direction-label">${esc(DIRECTION_LABEL)}</div>` +
        `<pre class="cb-code" data-highlight>${code}</pre></div>\n`
      );
    case "fragment":
      return `<pre class="cb-code" data-highlight>${code}</pre>\n`;
    case "attached": {
      const attrs = `data-part-of="${meta.program}" data-kind="${meta.kind}"${meta.try ? " data-try" : ""}`;
      return `<pre class="cb-attached cb-attached-${meta.kind}" ${attrs}>${code}</pre>\n`;
    }
    case "plain": {
      const lang = parseInfo(token.info).lang;
      if (meta.cambra) return `<pre class="cb-code" data-highlight>${code}</pre>\n`;
      const cls = lang === "" ? "" : ` class="language-${esc(lang)}"`;
      return `<pre>${code.replace("<code>", `<code${cls}>`)}</pre>\n`;
    }
  }
};

/** GitHub's heading anchors: lower case, punctuation dropped, spaces as hyphens, repeats numbered. */
export function slugger(): (text: string) => string {
  const seen = new Map<string, number>();
  return (text) => {
    const base = text
      .toLowerCase()
      .replace(/[^\p{L}\p{M}\p{N}\p{Pc} -]/gu, "")
      .replace(/ /g, "-");
    let slug = base;
    while (seen.has(slug)) {
      const n = seen.get(base)! + 1;
      seen.set(base, n);
      slug = `${base}-${n}`;
    }
    seen.set(slug, 0);
    return slug;
  };
}

const inlineText = (token: Token): string =>
  (token.children ?? [])
    .filter((c) => c.type === "text" || c.type === "code_inline")
    .map((c) => c.content)
    .join("");

export function renderChapter(source: string, links: ChapterLinks): RenderedChapter {
  const tokens = md.parse(source, {});
  const warnings: string[] = [];
  const blocks: BlockData[] = [];
  const infos: BlockInfo[] = [];
  const ids = new Map<string, number>();
  const attachments: Attachment[] = [];
  const tries: PendingTry[] = [];
  let lastBlock: number | null = null;
  let lastServe: number | null = null;
  let lastTry: PendingTry | null = null;
  let openWidget: number | null = null;
  let title: string | null = null;
  const slug = slugger();

  tokens.forEach((token, i) => {
    const line = token.map?.[0] ?? null;
    if (token.type === "heading_open") {
      const text = inlineText(tokens[i + 1]);
      token.attrSet("id", slug(text));
      if (token.tag === "h1" && title === null) title = text;
    } else if (token.type === "inline") {
      rewriteInline(token, links);
    } else if (token.type === "fence") {
      const info = parseInfo(token.info);
      const kind = info.word !== null && isKind(info.word) ? info.word : null;
      if (kind === null) {
        if (info.word !== null) {
          warnings.push(`line ${(line ?? 0) + 1}: \`${info.word}\` is not a block kind; shown as code`);
        }
        token.meta = { role: "plain", cambra: CAMBRA_LANGS.has(info.lang) } satisfies FenceMeta;
      } else if (isProgramKind(kind)) {
        const id = blocks.length;
        const group = info.attrs.group ?? null;
        if (group !== null && info.attrs.name === undefined) {
          throw new AuthoringError(`a block in group \`${group}\` needs a \`name=\``, line);
        }
        if (kind === "reload" && lastServe === null) {
          throw new AuthoringError("a `reload` block needs a `serve` block above it", line);
        }
        if (kind === "reload" && group !== null) {
          throw new AuthoringError("a `reload` block cannot be in a group", line);
        }
        blocks.push({
          id,
          file: info.attrs.name ?? DEFAULT_FILE,
          named: info.attrs.name !== undefined,
          source: blockText(token),
        });
        infos.push({
          kind,
          group,
          root: info.flags.includes("root"),
          line: line ?? 0,
          serve: kind === "reload" ? lastServe : null,
        });
        if (info.attrs.id !== undefined) {
          if (ids.has(info.attrs.id)) {
            throw new AuthoringError(`a block above already has \`id=${info.attrs.id}\``, line);
          }
          ids.set(info.attrs.id, id);
        }
        lastBlock = id;
        lastTry = null;
        if (kind === "serve") lastServe = id;
        token.meta = { role: "block", block: id } satisfies FenceMeta;
      } else if (isDisplayKind(kind)) {
        token.meta = { role: kind } satisfies FenceMeta;
      } else if (isAttachedKind(kind)) {
        const text = blockText(token);
        if (info.flags.includes("try")) {
          if (kind !== "output" && kind !== "error") {
            throw new AuthoringError(`only \`text output\` and \`text error\` take \`try\``, line);
          }
          if (lastTry === null) {
            throw new AuthoringError(`\`${kind} try\` follows no try directive`, line);
          }
          if (lastTry.expected !== undefined) {
            throw new AuthoringError("the try directive above already has its result", line);
          }
          lastTry.expected = { kind, text };
          lastTry.expectedMeta = { role: "attached", kind, try: true, program: -1 };
          token.meta = lastTry.expectedMeta;
        } else {
          if (lastBlock === null) {
            throw new AuthoringError(`\`text ${kind}\` needs a program block above it`, line);
          }
          const meta: AttachedMeta = { role: "attached", kind, try: false, program: -1 };
          // The first line of a session's text is the line after the fence.
          attachments.push({ block: lastBlock, kind, text, line: (line ?? 0) + 1, meta });
          token.meta = meta;
        }
      }
    } else if (token.type === "html_block") {
      const directive = parseDirective(token.content, line);
      if (directive === null) return;
      if (directive.kind === "try") {
        const target = directive.attrs.id;
        const block = target === undefined ? lastBlock : ids.get(target);
        if (block === null || block === undefined) {
          throw new AuthoringError(
            target === undefined
              ? "a try directive needs a program block above it"
              : `no block above has \`id=${target}\``,
            line,
          );
        }
        lastTry = { block, directive, line: line ?? 0 };
        tries.push(lastTry);
        token.content = "";
      } else if (directive.kind === "widget") {
        if (openWidget !== null) throw new AuthoringError("widgets do not nest", line);
        openWidget = line ?? 0;
        const attrs = esc(JSON.stringify(directive.attrs));
        token.content = `<div class="cb-widget" data-widget="${esc(directive.name)}" data-attrs="${attrs}">\n`;
      } else {
        if (openWidget === null) throw new AuthoringError("`/widget` closes no widget", line);
        openWidget = null;
        token.content = "</div>\n";
      }
    }
  });
  if (openWidget !== null) throw new AuthoringError("this widget is never closed", openWidget);

  const { page, programOf } = buildPrograms(blocks, infos);
  attach(page, programOf, attachments, tries);
  const html = md.renderer.render(tokens, md.options, { blocks });
  return { title, html, page, warnings };
}

function rewriteInline(token: Token, links: ChapterLinks): void {
  for (const child of token.children ?? []) {
    if (child.type === "link_open") {
      const href = child.attrGet("href");
      if (href !== null) child.attrSet("href", links.link(href));
    } else if (child.type === "image") {
      const src = child.attrGet("src");
      if (src !== null) child.attrSet("src", links.image(src));
    }
  }
}

/**
 * Groups blocks into programs. A `check` block is its own program, checked
 * with its group's files. The `run` and `serve` blocks of one group are one
 * program whose root is the member marked `root`. A `reload` is a program whose
 * files are its serve program's, with the file it names replaced.
 */
function buildPrograms(
  blocks: BlockData[],
  infos: BlockInfo[],
): { page: PageData; programOf: number[] } {
  const programs: ProgramData[] = [];
  const programOf: number[] = [];
  const groups = new Map<string, number[]>();
  infos.forEach((info, id) => {
    if (info.group !== null) groups.set(info.group, [...(groups.get(info.group) ?? []), id]);
  });
  const groupPrograms = new Map<string, number>();
  const add = (p: Omit<ProgramData, "id" | "tries">): number => {
    programs.push({ id: programs.length, tries: [], ...p });
    return programs.length - 1;
  };

  infos.forEach((info, id) => {
    const members = info.group === null ? [id] : groups.get(info.group)!;
    if (info.kind === "check") {
      programOf[id] = add({ kind: "check", files: members, root: id, after: id });
    } else if (info.kind === "run" || info.kind === "serve") {
      if (info.group === null) {
        programOf[id] = add({ kind: info.kind, files: [id], root: id, after: id });
        return;
      }
      const existing = groupPrograms.get(info.group);
      if (existing !== undefined) {
        programOf[id] = existing;
        return;
      }
      const names = new Set<string>();
      for (const m of members) {
        if (names.has(blocks[m].file)) {
          throw new AuthoringError(
            `group \`${info.group}\` has two files named \`${blocks[m].file}\``,
            infos[m].line,
          );
        }
        names.add(blocks[m].file);
      }
      const roots = members.filter((m) => infos[m].root);
      if (roots.length !== 1 || (infos[roots[0]].kind !== "run" && infos[roots[0]].kind !== "serve")) {
        throw new AuthoringError(
          `group \`${info.group}\` needs exactly one \`run\` or \`serve\` block marked \`root\``,
          info.line,
        );
      }
      const p = add({
        kind: infos[roots[0]].kind,
        files: members,
        root: roots[0],
        after: members[members.length - 1],
      });
      groupPrograms.set(info.group, p);
      programOf[id] = p;
    }
  });

  infos.forEach((info, id) => {
    if (info.kind !== "reload") return;
    const base = programs[programOf[info.serve!]];
    if (base.kind !== "serve") {
      throw new AuthoringError("the `serve` block above this `reload` is not its program's root", info.line);
    }
    const block = blocks[id];
    if (!block.named) block.file = blocks[base.root].file;
    const replaced = base.files.map((f) => (blocks[f].file === block.file ? id : f));
    const files = replaced.includes(id) ? replaced : [...replaced, id];
    const root = block.file === blocks[base.root].file ? id : base.root;
    programOf[id] = add({ kind: "reload", files, root, after: id, base: base.id });
  });

  return { page: { blocks, programs }, programOf };
}

/**
 * Gives each program the blocks that belong to it. A block belongs to the
 * program of the nearest program block above it, `programOf` of that block.
 */
function attach(
  page: PageData,
  programOf: number[],
  attachments: Attachment[],
  tries: PendingTry[],
): void {
  const programAt = (block: number) => page.programs[programOf[block]];

  for (const a of attachments) {
    const p = programAt(a.block);
    a.meta.program = p.id;
    const at = a.line - 1;
    const fail = (why: string): never => {
      throw new AuthoringError(why, at);
    };
    switch (a.kind) {
      case "output":
      case "error":
        if (a.kind === "output" && p.kind === "serve") {
          fail("a `serve` program's replies go in a `text session` block, not `text output`");
        }
        if (p.expected !== undefined) fail(`the ${p.kind} block above already has its result`);
        p.expected = { kind: a.kind, text: a.text };
        break;
      case "stdin":
        if (p.kind !== "run") fail("`text stdin` follows a `run` block");
        if (p.stdin !== undefined) fail("the run block above already has its stdin");
        p.stdin = a.text;
        break;
      case "session":
        if (p.kind !== "serve" && p.kind !== "reload") {
          fail("`text session` follows a `serve` or `reload` block");
        }
        if (p.session !== undefined) fail(`the ${p.kind} block above already has its session`);
        p.session = parseSession(a.text, a.line);
        break;
    }
  }

  for (const t of tries) {
    const source = page.blocks[t.block].source;
    const n = occurrences(source, t.directive.search);
    if (n !== 1) {
      throw new AuthoringError(
        `try \`${t.directive.label}\`: ${JSON.stringify(t.directive.search)} occurs ${n} times in its block, not once`,
        t.line,
      );
    }
    const p = programAt(t.block);
    if (t.expectedMeta) t.expectedMeta.program = p.id;
    p.tries.push({
      label: t.directive.label,
      block: t.block,
      search: t.directive.search,
      replace: t.directive.replace,
      ...(t.expected === undefined ? {} : { expected: t.expected }),
    });
  }
}
