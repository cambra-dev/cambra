// @vitest-environment jsdom
//
// The dividers between the panes, through the real `renderApp`: where they
// show, what a drag moves, the pane a drag closes, and what reopening it from
// the Panes menu gives back.
//
// jsdom lays nothing out and has no `PointerEvent`, so every element measures
// `WIDTH` wide and a drag is dispatched as mouse events under pointer names.
// CodeMirror cannot measure against that, so its measure is recorded and not
// run.

import { EditorView } from "@codemirror/view";
import { afterEach, beforeAll, beforeEach, describe, expect, it, vi } from "vitest";

import { dumped, fixture, stubLayout } from "./__fixtures__/helpers";
import { renderApp } from "./main";
import { CLOSE_BELOW } from "./paneSizes";
import { KEY_STEP } from "./splitters";
import { Store } from "./store";

const listMin = fixture(dumped("list_min"));
const WIDTH = 200;

let root: HTMLElement;
let measure: ReturnType<typeof vi.spyOn>;

const panels = () => [...root.querySelectorAll<HTMLElement>(".panel")];
const panelFor = (id: string) => root.querySelector<HTMLElement>(`.panel[data-pane-id="${id}"]`)!;
const weightOf = (id: string) => Number(panelFor(id).style.getPropertyValue("--pane-weight"));
/** The divider after `id`'s panel, which divides it from the next visible one. */
const dividerAfter = (id: string) => panelFor(id).nextElementSibling as HTMLElement;
const shown = () => [...root.querySelectorAll<HTMLElement>(".splitter")].filter((d) => !d.hidden);

function toggle(id: string, checked: boolean): void {
  const box = root.querySelector<HTMLInputElement>(`.pane-menu-panel input[value="${id}"]`)!;
  box.checked = checked;
  box.dispatchEvent(new Event("change", { bubbles: true }));
}

function nextFrame(): Promise<void> {
  return new Promise((resolve) => requestAnimationFrame(() => resolve()));
}

const pointer = (type: string, clientX: number) =>
  new MouseEvent(type, { button: 0, clientX, bubbles: true });

/** Drag `divider` by `dx`, and release it unless `hold`. */
async function drag(divider: HTMLElement, dx: number, hold = false): Promise<void> {
  divider.dispatchEvent(pointer("pointerdown", 500));
  divider.dispatchEvent(pointer("pointermove", 500 + dx));
  await nextFrame();
  if (!hold) divider.dispatchEvent(pointer("pointerup", 500 + dx));
}

beforeAll(stubLayout);

beforeEach(() => {
  const entries = new Map<string, string>();
  Object.defineProperty(window, "localStorage", {
    value: {
      getItem: (key: string) => entries.get(key) ?? null,
      setItem: (key: string, value: string) => void entries.set(key, value),
    },
    configurable: true,
  });
  vi.spyOn(HTMLElement.prototype, "getBoundingClientRect").mockReturnValue(
    new DOMRect(0, 0, WIDTH, 400),
  );
  measure = vi.spyOn(EditorView.prototype, "requestMeasure").mockImplementation(() => {});
  document.body.replaceChildren();
  root = document.createElement("div");
  document.body.appendChild(root);
  renderApp(root, new Store(listMin));
});

afterEach(() => {
  vi.restoreAllMocks();
  Reflect.deleteProperty(window, "localStorage");
});

describe("the pane dividers", () => {
  it("show one between each two visible panes, and none past the last", () => {
    expect(shown().length).toBe(panels().length - 1);
    toggle("post-inference", false);
    expect(shown().length).toBe(panels().length - 2);
    // The divider before the hidden pane now divides its neighbours.
    const before = panels()[panels().indexOf(panelFor("post-inference")) - 1];
    const after = panels()[panels().indexOf(panelFor("post-inference")) + 1];
    const label = before.nextElementSibling!.getAttribute("aria-label");
    expect(label).toContain(after.querySelector(".panel-title-text")!.textContent);
  });

  it("move width between the two panes beside the dragged divider, and no other", async () => {
    await drag(dividerAfter("source"), 50);
    const [source, next, ...rest] = panels().map((p) => weightOf(p.dataset.paneId!));
    expect([source, next]).toEqual([1.25, 0.75]);
    expect(rest.every((w) => w === 1)).toBe(true);
  });

  it(`tint a pane dragged under ${CLOSE_BELOW}px, and close it on release`, async () => {
    const divider = dividerAfter("source");
    const next = panels()[1].dataset.paneId!;
    await drag(divider, -(WIDTH - CLOSE_BELOW + 5), true);
    expect(panelFor("source").classList.contains("split-closing")).toBe(true);

    divider.dispatchEvent(pointer("pointerup", 500 - (WIDTH - CLOSE_BELOW + 5)));
    expect(panelFor("source").classList.contains("split-closing")).toBe(false);
    expect(panelFor("source").classList.contains("hidden")).toBe(true);
    expect(weightOf(next)).toBe(2);

    // Reopening it from the menu gives back the share it had before the drag.
    toggle("source", true);
    expect(weightOf("source")).toBe(1);
    expect(weightOf(next)).toBe(1);
  });

  it("close nothing on a press that does not move", () => {
    const divider = dividerAfter("source");
    divider.dispatchEvent(pointer("pointerdown", 500));
    divider.dispatchEvent(pointer("pointerup", 500));
    expect(shown().length).toBe(panels().length - 1);
  });

  it("reset the two panes beside a divider on a double-click", async () => {
    const divider = dividerAfter("source");
    await drag(divider, 50);
    divider.dispatchEvent(new MouseEvent("dblclick", { bubbles: true }));
    expect(weightOf("source")).toBe(1);
  });

  it("move by a step on an arrow key", () => {
    dividerAfter("source").dispatchEvent(new KeyboardEvent("keydown", { key: "ArrowRight" }));
    expect(weightOf("source")).toBe((2 * (WIDTH + KEY_STEP)) / (2 * WIDTH));
  });

  it("keep the sizes across a redraw", async () => {
    await drag(dividerAfter("source"), 50);
    root = document.createElement("div");
    document.body.appendChild(root);
    renderApp(root, new Store(listMin));
    expect(weightOf("source")).toBe(1.25);
  });

  it("re-measure the editor after a drag", async () => {
    measure.mockClear();
    await drag(dividerAfter("source"), 50);
    expect(measure).toHaveBeenCalled();
  });
});
