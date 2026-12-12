// The Vite plugin that turns the chapter directory into the site's pages.
//
// Build: each chapter is an HTML entry at `<site>/<page>.html` that exists
// only in this plugin, so Vite bundles the page script once for all of them.
// Dev: a middleware renders the requested page from the chapters on disk, and a
// change to a chapter reloads the browser.

import { readFileSync } from "node:fs";
import type { ServerResponse } from "node:http";
import { createRequire } from "node:module";
import { dirname, join, resolve } from "node:path";

import type { Plugin, ViteDevServer } from "vite";

import { RENDER_BLOCKING, type Site, type SiteOptions, buildSite, listChapters, pageName } from "./site";

/** The headers that make a page cross-origin isolated, which `SharedArrayBuffer` needs. */
export const ISOLATION_HEADERS = {
  "Cross-Origin-Opener-Policy": "same-origin",
  "Cross-Origin-Embedder-Policy": "require-corp",
};

// Static hosts that cannot set the headers above, such as GitHub Pages, get
// them from this service worker, which re-serves every same-origin response
// with them. It does nothing on a page that is already isolated.
const COI_FILE = "coi-serviceworker.js";
const COI_SOURCE = createRequire(import.meta.url).resolve(`coi-serviceworker/${COI_FILE}`);

export function guidePlugin(opts: SiteOptions & { siteDir: string }): Plugin {
  const pagePath = (page: string) => resolve(opts.siteDir, page);
  let built: Site | null = null;
  let lastAssets = new Set<string>();
  let building = false;

  return {
    name: "cambra-guide",
    enforce: "pre",

    config(_config, env) {
      building = env.command === "build";
      if (!building) return;
      const pages = listChapters(opts.guideDir).map(pageName);
      return {
        build: {
          rollupOptions: {
            input: Object.fromEntries(pages.map((p) => [p.replace(/\.html$/, ""), pagePath(p)])),
          },
        },
      };
    },

    buildStart() {
      // The dev server renders pages per request, and vitest none.
      if (!building) return;
      built = buildSite(opts);
      for (const w of built.warnings) this.warn(w);
    },

    resolveId(id) {
      return built?.pages.some((p) => pagePath(p.page) === id) ? id : null;
    },

    load(id) {
      return built?.pages.find((p) => pagePath(p.page) === id)?.html ?? null;
    },

    transformIndexHtml: {
      order: "post",
      handler: (html) => ({
        // The build writes its own tag for the bundled page script, without
        // the attributes of the tag it replaces, so `blocking` is set again.
        html: building ? html.replace(/<script type="module"(?![^>]*\bblocking=)/g, `$& ${RENDER_BLOCKING}`) : html,
        // A classic script, first in <head>: it must run before anything else
        // loads, and it registers itself from `document.currentScript`.
        tags: [{ tag: "script", attrs: { src: COI_FILE }, injectTo: "head-prepend" }],
      }),
    },

    generateBundle() {
      this.emitFile({ type: "asset", fileName: COI_FILE, source: readFileSync(COI_SOURCE, "utf8") });
      for (const asset of built?.assets ?? []) {
        this.emitFile({ type: "asset", fileName: asset, source: readFileSync(join(opts.guideDir, asset)) });
      }
    },

    configureServer(server) {
      server.watcher.add(join(opts.guideDir, "*.md"));
      const reload = (file: string) => {
        if ((dirname(file) === opts.guideDir && file.endsWith(".md")) || lastAssets.has(file)) {
          server.ws.send({ type: "full-reload" });
        }
      };
      server.watcher.on("change", reload);
      server.watcher.on("add", reload);
      server.watcher.on("unlink", reload);

      server.middlewares.use((req, res, next) => {
        const path = decodeURIComponent((req.url ?? "/").split(/[?#]/)[0]);
        if (path === `/${COI_FILE}`) {
          return send(res, 200, "text/javascript", readFileSync(COI_SOURCE, "utf8"));
        }
        const page = path === "/" ? "index.html" : path.slice(1);
        if (page.endsWith(".html") && !page.includes("/")) {
          servePage(server, req.url ?? "/", page, res).catch(next);
          return;
        }
        if (lastAssets.has(join(opts.guideDir, path.slice(1)))) {
          return send(res, 200, undefined, readFileSync(join(opts.guideDir, path.slice(1))));
        }
        next();
      });
    },
  };

  async function servePage(server: ViteDevServer, url: string, page: string, res: ServerResponse) {
    let site: Site;
    try {
      site = buildSite(opts);
    } catch (e) {
      const html = `<!doctype html><title>Build error</title><pre style="white-space:pre-wrap">${escapeHtml(
        String((e as Error).message),
      )}</pre>`;
      return send(res, 500, "text/html", await server.transformIndexHtml(url, html));
    }
    lastAssets = new Set(site.assets.map((a) => join(opts.guideDir, a)));
    server.watcher.add([...lastAssets]);
    for (const w of site.warnings) server.config.logger.warn(w);
    const found = site.pages.find((p) => p.page === page);
    if (!found) return send(res, 404, "text/plain", `No chapter builds to ${page}`);
    send(res, 200, "text/html", await server.transformIndexHtml(url, found.html));
  }
}

function send(res: ServerResponse, status: number, type: string | undefined, body: string | Buffer) {
  res.statusCode = status;
  if (type) res.setHeader("Content-Type", `${type}; charset=utf-8`);
  for (const [k, v] of Object.entries(ISOLATION_HEADERS)) res.setHeader(k, v);
  res.end(body);
}

const escapeHtml = (s: string) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;");
