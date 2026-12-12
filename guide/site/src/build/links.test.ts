import { describe, expect, it } from "vitest";

import { type LinkContext, rewriteImage, rewriteLink } from "./links";

const ctx: LinkContext = {
  guidePath: "guide",
  pages: new Map([
    ["README.md", "index.html"],
    ["01-intro.md", "01-intro.html"],
  ]),
  repoUrl: "https://github.com/cambra-dev/cambra/blob/main/",
};

describe("rewriteLink", () => {
  it("points a chapter link at its page, keeping the fragment", () => {
    expect(rewriteLink("01-intro.md", ctx)).toBe("01-intro.html");
    expect(rewriteLink("./01-intro.md#first-run", ctx)).toBe("01-intro.html#first-run");
    expect(rewriteLink("README.md", ctx)).toBe("index.html");
  });

  it("points any other repository file at the repository URL", () => {
    expect(rewriteLink("AUTHORING.md", ctx)).toBe(
      "https://github.com/cambra-dev/cambra/blob/main/guide/AUTHORING.md",
    );
    expect(rewriteLink("../docs/chl-spec.md#9-modules", ctx)).toBe(
      "https://github.com/cambra-dev/cambra/blob/main/docs/chl-spec.md#9-modules",
    );
    expect(rewriteLink("/src/lib.rs", ctx)).toBe("https://github.com/cambra-dev/cambra/blob/main/src/lib.rs");
    expect(rewriteLink("site/", ctx)).toBe("https://github.com/cambra-dev/cambra/blob/main/guide/site/");
  });

  it("does not take a file in a subdirectory for a chapter", () => {
    expect(rewriteLink("site/01-intro.md", ctx)).toBe(
      "https://github.com/cambra-dev/cambra/blob/main/guide/site/01-intro.md",
    );
  });

  it("leaves absolute URLs, fragments and paths out of the repository alone", () => {
    for (const href of ["https://example.com/a.md", "mailto:a@b.c", "#sessions", "//cdn/x", "../../x.md"]) {
      expect(rewriteLink(href, ctx)).toBe(href);
    }
  });
});

describe("rewriteImage", () => {
  it("keeps an image inside the chapter directory and reports it as an asset", () => {
    const assets: string[] = [];
    expect(rewriteImage("./img/stack.svg", ctx, (a) => assets.push(a))).toBe("img/stack.svg");
    expect(assets).toEqual(["img/stack.svg"]);
  });

  it("points an image elsewhere in the repository at its raw file", () => {
    expect(rewriteImage("../docs/a.png", ctx, () => {})).toBe(
      "https://github.com/cambra-dev/cambra/blob/main/docs/a.png?raw=true",
    );
  });
});
