import { defaultKeymap, history, historyKeymap, indentWithTab } from "@codemirror/commands";
import { indentUnit } from "@codemirror/language";
import { setDiagnostics } from "@codemirror/lint";
import { EditorState, Prec } from "@codemirror/state";
import { EditorView, drawSelection, keymap, lineNumbers } from "@codemirror/view";

import { cambraSyntax, highlightNow } from "./cambraSyntax";

export interface Editor {
  /** Null for a block shown elsewhere, read-only; see `createStaticEditor`. */
  view: EditorView | null;
  /** The text the chapter wrote. */
  readonly original: string;
  text(): string;
  setText(text: string): void;
  /** Selects and scrolls to a range of the text. */
  select(from: number, to: number): void;
  /** Underlines spans of this editor's text; an empty list clears them. */
  showDiagnostics(spans: { from: number; to: number; message: string }[]): void;
}

export function createEditor(
  parent: HTMLElement,
  original: string,
  opts: { label: string; onSubmit: () => void },
): Editor {
  const view = new EditorView({
    parent,
    state: EditorState.create({
      doc: original,
      extensions: [
        lineNumbers(),
        history(),
        drawSelection(),
        EditorState.tabSize.of(4),
        indentUnit.of("    "),
        cambraSyntax,
        Prec.highest(
          keymap.of([
            {
              key: "Mod-Enter",
              run: () => {
                opts.onSubmit();
                return true;
              },
            },
          ]),
        ),
        // Tab indents. Escape, then Tab, moves focus on (CodeMirror's own escape hatch).
        keymap.of([...defaultKeymap, ...historyKeymap, indentWithTab]),
        EditorView.contentAttributes.of({ "aria-label": opts.label }),
      ],
    }),
  });
  highlightNow(view);

  return {
    view,
    original,
    text: () => view.state.doc.toString(),
    setText(text) {
      view.dispatch({ changes: { from: 0, to: view.state.doc.length, insert: text } });
    },
    select(from, to) {
      view.dispatch({ selection: { anchor: from, head: to }, scrollIntoView: true });
    },
    showDiagnostics(spans) {
      const length = view.state.doc.length;
      const diagnostics = spans.map((s) => {
        const from = Math.min(Math.max(0, s.from), length);
        return {
          from,
          to: Math.min(Math.max(from, s.to), length),
          severity: "error" as const,
          message: s.message,
        };
      });
      view.dispatch(setDiagnostics(view.state, diagnostics));
    },
  };
}

/**
 * The text of a program block that a widget shows read-only, such as the
 * program of a `stack-map`. The program runs with this text; there is nothing
 * to select or underline.
 */
export function createStaticEditor(original: string): Editor {
  let text = original;
  return {
    view: null,
    original,
    text: () => text,
    setText(t) {
      text = t;
    },
    select() {},
    showDiagnostics() {},
  };
}
