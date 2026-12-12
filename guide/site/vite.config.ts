/// <reference types="vitest/config" />

import { resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { defineConfig } from "vite";

import { ISOLATION_HEADERS, guidePlugin } from "./src/build/plugin";

const siteDir = fileURLToPath(new URL(".", import.meta.url));
const repoRoot = resolve(siteDir, "../..");
// The chapters: `guide/` unless `GUIDE_DIR` names another directory, relative
// to where the command runs.
const guideDir = resolve(process.env.GUIDE_DIR ?? resolve(siteDir, ".."));
const repoUrl = process.env.GUIDE_REPO_URL ?? "https://github.com/cambra-dev/cambra/blob/main/";

export default defineConfig({
  root: siteDir,
  // Relative asset URLs, so `dist/` works under any base path.
  base: "./",
  appType: "mpa",
  plugins: [guidePlugin({ siteDir, guideDir, repoRoot, repoUrl })],
  resolve: {
    // The page imports the inspector's highlighter from `web/src`, whose bare
    // imports would otherwise resolve against `web/node_modules`: a second copy
    // of `@codemirror/state` breaks every editor, and none at all fails the build.
    dedupe: [
      "@codemirror/language",
      "@codemirror/state",
      "@codemirror/view",
      "@lezer/highlight",
      "vscode-textmate",
    ],
  },
  server: {
    headers: ISOLATION_HEADERS,
    fs: { allow: [siteDir, resolve(repoRoot, "web/src"), resolve(repoRoot, "editors"), guideDir] },
  },
  preview: { headers: ISOLATION_HEADERS },
  build: {
    target: "es2022",
    outDir: "dist",
    emptyOutDir: true,
    reportCompressedSize: false,
  },
  optimizeDeps: { esbuildOptions: { target: "es2022" } },
  test: {
    include: ["src/**/*.test.ts"],
  },
});
