import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { describe, expect, it } from "vitest";

import { buildSite, listChapters, pageName } from "./site";

const siteDir = fileURLToPath(new URL("../..", import.meta.url));
const repoRoot = resolve(siteDir, "../..");
const repoUrl = "https://example.com/repo/";

describe("buildSite", () => {
  it("builds the fixtures into one page per chapter, in file-name order", () => {
    const site = buildSite({ guideDir: join(siteDir, "fixtures"), repoRoot, repoUrl });
    expect(site.pages.map((p) => p.page)).toEqual([
      "index.html",
      "01-programs.html",
      "02-services.html",
      "03-figures.html",
    ]);
    expect(site.warnings).toEqual([]);
    const programs = site.pages[1].html;
    expect(programs).toContain("<title>Programs · Cambra guide fixtures</title>");
    expect(programs).toContain('<a href="01-programs.html" aria-current="page">Programs</a>');
    expect(programs).toContain('rel="prev" href="index.html"');
    expect(programs).toContain('rel="next" href="02-services.html"');
    expect(programs).toContain('href="02-services.html#a-service"');
    expect(site.pages[0].html).toContain(`href="${repoUrl}guide/AUTHORING.md"`);
    expect(site.pages[3].html).not.toContain('rel="next"');
  });

  it("links the stylesheet and holds the first paint for the page script", () => {
    const [index] = buildSite({ guideDir: join(siteDir, "fixtures"), repoRoot, repoUrl }).pages;
    const head = /<head>(.*?)<\/head>/s.exec(index.html)![1];
    expect(head).toContain('<link rel="stylesheet" href="/src/client/style.css">');
    expect(head).toContain('<script type="module" blocking="render" src="/src/client/main.ts"></script>');
  });

  it("preloads the fonts of the first screen before the stylesheet names them", () => {
    const [index] = buildSite({ guideDir: join(siteDir, "fixtures"), repoRoot, repoUrl }).pages;
    const head = /<head>(.*?)<\/head>/s.exec(index.html)![1];
    const preloads = [...head.matchAll(/<link rel="preload" as="font" type="font\/woff2" crossorigin href="([^"]+)">/g)];
    expect(preloads.map((m) => m[1].split("/").pop())).toEqual([
      "montserrat-latin-wght-normal.woff2",
      "fredoka-latin-wght-normal.woff2",
      "space-mono-latin-400-normal.woff2",
    ]);
    expect(head.indexOf(preloads[0][0])).toBeLessThan(head.indexOf('rel="stylesheet"'));
  });

  it("embeds the page model as JSON that cannot end its script element", () => {
    const dir = mkdtempSync(join(tmpdir(), "guide-"));
    writeFileSync(join(dir, "README.md"), "# Guide\n\n```python run\nx = \"</script>\"\n```\n");
    const [index] = buildSite({ guideDir: dir, repoRoot, repoUrl }).pages;
    const json = /<script type="application\/json" id="cambra-page">(.*?)<\/script>/s.exec(index.html)![1];
    expect(JSON.parse(json).blocks[0].source).toBe('x = "</script>"');
  });

  it("generates an index when the directory has no README.md", () => {
    const dir = mkdtempSync(join(tmpdir(), "guide-"));
    writeFileSync(join(dir, "02-b.md"), "# B\n");
    writeFileSync(join(dir, "01-a.md"), "# A\n");
    writeFileSync(join(dir, "AUTHORING.md"), "# Not a chapter\n");
    const site = buildSite({ guideDir: dir, repoRoot, repoUrl });
    expect(site.pages.map((p) => p.page)).toEqual(["index.html", "01-a.html", "02-b.html"]);
    expect(site.pages[0].html).toContain('<a href="01-a.html">01-a.md</a>');
  });

  it("names the chapter and line of an authoring error", () => {
    const dir = mkdtempSync(join(tmpdir(), "guide-"));
    writeFileSync(join(dir, "README.md"), "# Guide\n\n```text output\n1\n```\n");
    expect(() => buildSite({ guideDir: dir, repoRoot, repoUrl })).toThrow(/README\.md:3: `text output` needs a program block above it/);
  });
});

describe("chapter files", () => {
  it("lists README.md first and only NN-name.md chapters", () => {
    expect(listChapters(join(siteDir, "fixtures"))).toEqual([
      "README.md",
      "01-programs.md",
      "02-services.md",
      "03-figures.md",
    ]);
    expect(pageName("README.md")).toBe("index.html");
    expect(pageName("07-reload.md")).toBe("07-reload.html");
  });
});
