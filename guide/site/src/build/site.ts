// The chapter directory -> one HTML page per chapter.

import { readFileSync, readdirSync } from "node:fs";
import { join, relative, sep } from "node:path";

import { AuthoringError } from "../model";
import { type RenderedChapter, renderChapter } from "./chapter";
import { type LinkContext, rewriteImage, rewriteLink } from "./links";

export interface SiteOptions {
  /** The directory holding `README.md` and the `NN-name.md` chapters. */
  guideDir: string;
  repoRoot: string;
  /** Prefix for links to files of the repository that are not chapters, ending in `/`. */
  repoUrl: string;
}

export interface Page {
  /** The page's file name in `dist/`: `index.html` or `NN-name.html`. */
  page: string;
  html: string;
}

export interface Site {
  pages: Page[];
  /** Files under the chapter directory that pages show, as paths relative to it. */
  assets: string[];
  warnings: string[];
}

/** The page script. Vite resolves it against the site root and bundles it. */
export const CLIENT_ENTRY = "/src/client/main.ts";
const INDEX = "README.md";
const DEFAULT_TITLE = "Cambra guide";

/** `README.md` first, then every `NN-name.md` in file-name order. */
export function listChapters(guideDir: string): string[] {
  const names = readdirSync(guideDir).filter((f) => /^\d+-[^/]*\.md$/.test(f));
  names.sort();
  return [INDEX, ...names];
}

export const pageName = (chapter: string): string =>
  chapter === INDEX ? "index.html" : chapter.replace(/\.md$/, ".html");

const esc = (s: string): string =>
  s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");

/** JSON that cannot close the `<script>` element it sits in. */
const scriptJson = (value: unknown): string => JSON.stringify(value).replace(/</g, "\\u003c");

function readChapter(guideDir: string, chapter: string): string | null {
  try {
    return readFileSync(join(guideDir, chapter), "utf8");
  } catch (e) {
    if (chapter === INDEX && (e as NodeJS.ErrnoException).code === "ENOENT") return null;
    throw e;
  }
}

export function buildSite(opts: SiteOptions): Site {
  const chapters = listChapters(opts.guideDir);
  const guidePath = relative(opts.repoRoot, opts.guideDir).split(sep).join("/");
  const ctx: LinkContext = {
    guidePath,
    pages: new Map(chapters.map((c) => [c, pageName(c)])),
    repoUrl: opts.repoUrl,
  };
  const assets = new Set<string>();
  const warnings: string[] = [];

  const rendered = chapters.map((chapter): RenderedChapter => {
    const source = readChapter(opts.guideDir, chapter);
    if (source === null) return generatedIndex(chapters.slice(1), guidePath);
    try {
      const r = renderChapter(source, {
        link: (href) => rewriteLink(href, ctx),
        image: (src) => rewriteImage(src, ctx, (a) => assets.add(a)),
      });
      warnings.push(...r.warnings.map((w) => `${guidePath}/${chapter}: ${w}`));
      return r;
    } catch (e) {
      if (e instanceof AuthoringError) {
        const at = e.line === null ? "" : `:${e.line + 1}`;
        throw new Error(`${guidePath}/${chapter}${at}: ${e.message}`);
      }
      throw e;
    }
  });

  const titles = rendered.map((r, i) => r.title ?? chapters[i]);
  const guideTitle = rendered[0].title ?? DEFAULT_TITLE;
  const pages = rendered.map((r, i) => ({
    page: pageName(chapters[i]),
    html: pageHtml({
      title: i === 0 ? guideTitle : `${titles[i]} · ${guideTitle}`,
      guideTitle,
      toc: tocHtml(chapters, titles, i),
      article: r.html,
      pager: pagerHtml(chapters, titles, i),
      data: scriptJson(r.page),
    }),
  }));
  return { pages, assets: [...assets], warnings };
}

/** The index page when the chapter directory has no `README.md`. */
function generatedIndex(chapters: string[], guidePath: string): RenderedChapter {
  const body =
    chapters.length === 0
      ? `<p>No chapters in <code>${esc(guidePath)}</code> yet.</p>`
      : `<ol>${chapters.map((c) => `<li><a href="${pageName(c)}">${esc(c)}</a></li>`).join("")}</ol>`;
  return {
    title: DEFAULT_TITLE,
    html: `<h1 id="cambra-guide">${DEFAULT_TITLE}</h1>\n${body}\n`,
    page: { blocks: [], programs: [] },
    warnings: [],
  };
}

function tocHtml(chapters: string[], titles: string[], current: number): string {
  const item = (i: number) => {
    const here = i === current ? ' aria-current="page"' : "";
    return `<li><a href="${pageName(chapters[i])}"${here}>${esc(titles[i])}</a></li>`;
  };
  const rest = chapters.slice(1).map((_, i) => item(i + 1));
  return `<ul class="toc-index">${item(0)}</ul>` + (rest.length ? `<ol>${rest.join("")}</ol>` : "");
}

function pagerHtml(chapters: string[], titles: string[], current: number): string {
  const link = (i: number, rel: "prev" | "next") =>
    i < 0 || i >= chapters.length
      ? `<span></span>`
      : `<a class="pager-${rel}" rel="${rel}" href="${pageName(chapters[i])}">` +
        `<span class="pager-dir">${rel === "prev" ? "Previous" : "Next"}</span>` +
        `<span class="pager-title">${esc(titles[i])}</span></a>`;
  return link(current - 1, "prev") + link(current + 1, "next");
}

function pageHtml(p: {
  title: string;
  guideTitle: string;
  toc: string;
  article: string;
  pager: string;
  data: string;
}): string {
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<title>${esc(p.title)}</title>
<script type="module" src="${CLIENT_ENTRY}"></script>
</head>
<body>
<a class="skip" href="#content">Skip to content</a>
<header class="site-header">
<a class="site-title" href="index.html">${esc(p.guideTitle)}</a>
<span class="host-status" id="host-status" data-state="idle" role="status">Compiler loads on first run</span>
</header>
<div class="layout">
<nav class="toc" aria-label="Chapters">
<details class="toc-details" open><summary>Contents</summary>
${p.toc}
</details>
</nav>
<main id="content">
<article class="chapter">
${p.article}
</article>
<nav class="pager" aria-label="Chapters">${p.pager}</nav>
</main>
</div>
<script type="application/json" id="cambra-page">${p.data}</script>
</body>
</html>
`;
}
