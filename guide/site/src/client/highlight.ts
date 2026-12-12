// Static highlighting for code that is read rather than edited: the grammar's
// classes as spans, one element per line.

import { INITIAL } from "vscode-textmate";

import { classifyLine, cssClasses } from "./cambraSyntax";

/** One `<span class="cb-line">` per line of `code`, each holding its tokens. */
export function highlightLines(code: string): HTMLSpanElement[] {
  let stack = INITIAL;
  return code.split("\n").map((line) => {
    const el = document.createElement("span");
    el.className = "cb-line";
    const { runs, stack: next } = classifyLine(line, stack);
    stack = next;
    let at = 0;
    for (const run of runs) {
      if (run.end <= at) continue;
      const text = line.slice(at, run.end);
      if (run.cls === null) {
        el.append(text);
      } else {
        const span = document.createElement("span");
        span.className = cssClasses(run.cls);
        span.textContent = text;
        el.append(span);
      }
      at = run.end;
    }
    if (at < line.length) el.append(line.slice(at));
    return el;
  });
}

/** Replaces the text of a `<pre><code>` with its highlighted lines. */
export function highlightPre(pre: HTMLElement): void {
  const code = pre.querySelector("code") ?? pre;
  const lines = highlightLines(code.textContent ?? "");
  code.replaceChildren(...lines.flatMap((l, i) => (i === 0 ? [l] : ["\n", l])));
}
