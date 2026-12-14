// @vitest-environment jsdom
//
// The dividers between the panes, through the real `renderApp`: where they
// show, what a drag moves, the pane a drag closes, and what reopening it from
// the Panes menu gives back. Then the two layouts (`paneLayout.ts`), the
// divider that sets the height of the row above the graph, and the gutter that
// scrolls the page.
//
// jsdom lays nothing out and has no `PointerEvent`, so every element measures
// `WIDTH` wide and a drag is dispatched as mouse events under pointer names.
// CodeMirror cannot measure against that, so its measure is recorded and not
// run.

import { EditorView } from "@codemirror/view";
import { afterEach, beforeAll, beforeEach, describe, expect, it, vi } from "vitest";

import { dumped, fixture, stubLayout } from "./__fixtures__/helpers";
import { renderApp } from "./main";
import { TOP_HEIGHT_KEY } from "./paneLayout";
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
/** The dividers shown between panes in the top row, and the panes shown there. */
const rowDividers = () =>
  [...root.querySelectorAll<HTMLElement>(".panes-top > .splitter")].filter((d) => !d.hidden);
const rowPanels = () => [...root.querySelectorAll<HTMLElement>(".panes-top > .panel:not(.hidden)")];
const graphPane = () => listMin.panes.find((p) => p.kind === "operators")!.id;
const columnDivider = () => root.querySelector<HTMLElement>(".panes-top + .splitter")!;
const topHeight = () =>
  root.querySelector<HTMLElement>(".panes-top")!.style.getPropertyValue("--top-height");
/** Whether the row holds a height the divider set, not the screen the graph leaves. */
const rowFixed = () => root.querySelector(".panes-top")!.classList.contains("fixed");
const pageScrolls = () => root.querySelector(".panels")!.classList.contains("page-scrolls");
const regionOf = (id: string) =>
  panelFor(id).parentElement!.classList.contains("panes-bottom") ? "bottom" : "top";

function toggle(id: string, checked: boolean): void {
  const box = root.querySelector<HTMLInputElement>(`.pane-menu-panel input[value="${id}"]`)!;
  box.checked = checked;
  box.dispatchEvent(new Event("change", { bubbles: true }));
}

function nextFrame(): Promise<void> {
  return new Promise((resolve) => requestAnimationFrame(() => resolve()));
}

const pointer = (type: string, at: number) =>
  new MouseEvent(type, { button: 0, clientX: at, clientY: at, bubbles: true });

/** Drag `divider` by `d` along its axis, and release it unless `hold`. */
async function drag(divider: HTMLElement, d: number, hold = false): Promise<void> {
  divider.dispatchEvent(pointer("pointerdown", 500));
  divider.dispatchEvent(pointer("pointermove", 500 + d));
  await nextFrame();
  if (!hold) divider.dispatchEvent(pointer("pointerup", 500 + d));
}

beforeAll(stubLayout);

beforeEach(() => {
  const entries = new Map<string, string>();
  Object.defineProperty(window, "localStorage", {
    value: {
      getItem: (key: string) => entries.get(key) ?? null,
      setItem: (key: string, value: string) => void entries.set(key, value),
      removeItem: (key: string) => void entries.delete(key),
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
    expect(rowDividers().length).toBe(rowPanels().length - 1);
    toggle("post-inference", false);
    expect(rowDividers().length).toBe(rowPanels().length - 1);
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

  it("undo a drag the pointer brings back to where it was pressed", async () => {
    const divider = dividerAfter("source");
    await drag(divider, -(WIDTH - CLOSE_BELOW + 5), true);
    expect(panelFor("source").classList.contains("split-closing")).toBe(true);
    // Back to the press point, released before the next frame.
    divider.dispatchEvent(pointer("pointermove", 500));
    divider.dispatchEvent(pointer("pointerup", 500));
    expect(panelFor("source").classList.contains("split-closing")).toBe(false);
    expect(panelFor("source").classList.contains("hidden")).toBe(false);
    expect(weightOf("source")).toBe(1);
  });

  it("close nothing on a press that does not move", () => {
    const divider = dividerAfter("source");
    divider.dispatchEvent(pointer("pointerdown", 500));
    divider.dispatchEvent(pointer("pointerup", 500));
    expect(panels().every((p) => !p.classList.contains("hidden"))).toBe(true);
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

  it(`stop a pane at ${CLOSE_BELOW}px under an arrow key, and keep the divider focused`, () => {
    const narrow = CLOSE_BELOW + KEY_STEP - 2;
    vi.spyOn(HTMLElement.prototype, "getBoundingClientRect").mockReturnValue(
      new DOMRect(0, 0, narrow, 400),
    );
    const divider = dividerAfter("source");
    divider.focus();
    divider.dispatchEvent(new KeyboardEvent("keydown", { key: "ArrowLeft" }));
    expect(panelFor("source").classList.contains("hidden")).toBe(false);
    expect(weightOf("source")).toBe((2 * CLOSE_BELOW) / (2 * narrow));
    expect(document.activeElement).toBe(divider);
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

describe("the graph-below layout", () => {
  const HEIGHT = 400;

  it("is the default: the graph full width under a row of the other panes", () => {
    expect(regionOf(graphPane())).toBe("bottom");
    const others = panels().filter((p) => p.dataset.paneId !== graphPane());
    expect(others.every((p) => regionOf(p.dataset.paneId!) === "top")).toBe(true);
    expect(columnDivider().hidden).toBe(false);
  });

  it("toggles to one row, with the graph at its own position, and remembers", () => {
    root.querySelector<HTMLElement>(".layout-toggle")!.click();
    const ids = [...root.querySelectorAll<HTMLElement>(".panes-top > .panel")].map(
      (p) => p.dataset.paneId,
    );
    expect(ids).toEqual(listMinRoster());
    expect(root.querySelector(".panes-bottom")!.classList.contains("hidden")).toBe(true);
    expect(columnDivider().hidden).toBe(true);

    root = document.createElement("div");
    document.body.appendChild(root);
    renderApp(root, new Store(listMin));
    expect(regionOf(graphPane())).toBe("top");
    expect(root.querySelector(".layout-toggle")!.getAttribute("aria-pressed")).toBe("false");
  });

  it("scrolls the page, with a gutter, while the graph is under the row", () => {
    expect(pageScrolls()).toBe(true);
    expect(root.querySelector(".page-gutter")).not.toBeNull();
    // The graph alone is one screen: nothing to scroll past.
    toggle(graphPane(), false);
    expect(pageScrolls()).toBe(false);
    expect(columnDivider().hidden).toBe(true);
    toggle(graphPane(), true);
    root.querySelector<HTMLElement>(".layout-toggle")!.click();
    expect(pageScrolls()).toBe(false);
  });

  it("sets the row's height with the divider under it, and remembers it", async () => {
    // The screen the graph leaves until a drag sets it.
    expect(topHeight()).toBe("");
    expect(rowFixed()).toBe(false);
    await drag(columnDivider(), 300);
    expect(topHeight()).toBe(`${HEIGHT + 300}px`);
    expect(rowFixed()).toBe(true);
    expect(window.localStorage.getItem(TOP_HEIGHT_KEY)).toBe(String(HEIGHT + 300));
    // The graph keeps its height: nothing else was resized.
    expect(panelFor(graphPane()).style.getPropertyValue("--pane-weight")).toBe("1");

    root = document.createElement("div");
    document.body.appendChild(root);
    renderApp(root, new Store(listMin));
    expect(topHeight()).toBe(`${HEIGHT + 300}px`);
  });

  it("sets the row's height back where a drag brought back to its press began", async () => {
    await drag(columnDivider(), 300, true);
    expect(topHeight()).toBe(`${HEIGHT + 300}px`);
    // Back to the press point, released before the next frame.
    columnDivider().dispatchEvent(pointer("pointermove", 500));
    columnDivider().dispatchEvent(pointer("pointerup", 500));
    expect(topHeight()).toBe(`${HEIGHT}px`);
    expect(window.localStorage.getItem(TOP_HEIGHT_KEY)).toBe(String(HEIGHT));
  });

  it("moves the row's edge by a step on an arrow key, and resets it on a double-click", () => {
    columnDivider().dispatchEvent(new KeyboardEvent("keydown", { key: "ArrowDown" }));
    expect(topHeight()).toBe(`${HEIGHT + KEY_STEP}px`);
    columnDivider().dispatchEvent(new MouseEvent("dblclick", { bubbles: true }));
    expect(topHeight()).toBe("");
    expect(rowFixed()).toBe(false);
    expect(window.localStorage.getItem(TOP_HEIGHT_KEY)).toBeNull();
  });

  it("stops the row at the height its stylesheet caps it to", async () => {
    // `style.css` caps it at `--region-max`. The test loads no stylesheet, so
    // the cap is set on the element.
    const cap = HEIGHT + 100;
    root.querySelector<HTMLElement>(".panes-top")!.style.maxHeight = `${cap}px`;
    await drag(columnDivider(), 300);
    expect(topHeight()).toBe(`${cap}px`);
    expect(window.localStorage.getItem(TOP_HEIGHT_KEY)).toBe(String(cap));
  });

  it(`stops the row above at ${CLOSE_BELOW}px rather than closing it`, async () => {
    await drag(columnDivider(), -1000);
    expect(panels().every((p) => !p.classList.contains("hidden"))).toBe(true);
    expect(topHeight()).toBe(`${CLOSE_BELOW}px`);
  });

  it("has no toggle where no pane draws a graph", () => {
    root.replaceChildren();
    renderApp(root, new Store(fixture(dumped("type_error"))));
    expect(root.querySelector(".layout-toggle")).toBeNull();
  });
});

/** The pane ids in descriptor order, as the menu lists them. */
function listMinRoster(): string[] {
  return [...root.querySelectorAll<HTMLInputElement>(".pane-menu-panel input")].map((i) => i.value);
}
