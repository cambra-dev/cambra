// The dividers between the panes of one row. Dragging one shares the length
// of the two panes beside it between them (`paneSizes.ts`); a pane dragged under
// `CLOSE_BELOW` is tinted, and closes when the drag ends. An arrow key moves a
// focused divider by `KEY_STEP` and stops a pane at `CLOSE_BELOW`.
//
// A divider follows each item, and shows only while its item and a later one
// are both visible. It divides its item from the next visible one, so hiding a
// pane leaves its neighbours one divider between them.

import { el } from "./dom";
import type { Drag, DragState, PaneSizes } from "./paneSizes";

export interface SplitItem {
  id: string;
  label: string;
  element: HTMLElement;
}

/** What a split asks of the layout around it. */
export interface SplitHost {
  isVisible(id: string): boolean;
  /** False where closing `id` would leave the layout empty, or it never closes. */
  canClose(id: string): boolean;
  close(id: string): void;
  /** A gesture changed the sizes: persist them, and re-measure what needs it. */
  changed(): void;
}

/** How far an arrow key moves a focused divider, in px. */
export const KEY_STEP = 16;

/** The direction a divider drags: `row` horizontally, `column` vertically. */
export type Axis = "row" | "column";

/** How far `key` moves a focused divider on `axis`: `KEY_STEP` either way, or 0. */
export function arrowDelta(axis: Axis, key: string): number {
  const [back, forward] = axis === "row" ? ["ArrowLeft", "ArrowRight"] : ["ArrowUp", "ArrowDown"];
  return key === back ? -KEY_STEP : key === forward ? KEY_STEP : 0;
}

/**
 * Follow a drag of `divider` along `axis` from the press `e`. `move` gets the
 * distance from the press at most once a frame, and `end` gets it on release.
 * `end` is not called when no `move` ran and the release is where the press
 * was. A drag that moved and came back to the press ends with 0, which undoes
 * its moves.
 *
 * The distance is from where the pointer was pressed, so the divider moves as
 * far as the pointer does rather than jumping to put its edge under it.
 */
export function trackDrag(
  divider: HTMLElement,
  axis: Axis,
  e: PointerEvent,
  move: (delta: number) => void,
  end: (delta: number) => void,
): void {
  e.preventDefault();
  divider.setPointerCapture?.(e.pointerId);
  divider.classList.add("dragging");
  document.body.classList.add(`resizing-${axis}`);
  const at = (ev: PointerEvent) => (axis === "row" ? ev.clientX : ev.clientY);
  const origin = at(e);
  let latest = origin;
  let frame = 0;
  let drawn = false;
  const moved = (ev: PointerEvent) => {
    latest = at(ev);
    if (frame !== 0) return;
    frame = requestAnimationFrame(() => {
      frame = 0;
      drawn = true;
      move(latest - origin);
    });
  };
  const release = () => {
    if (frame !== 0) cancelAnimationFrame(frame);
    divider.removeEventListener("pointermove", moved);
    divider.removeEventListener("pointerup", release);
    divider.removeEventListener("pointercancel", release);
    divider.classList.remove("dragging");
    document.body.classList.remove(`resizing-${axis}`);
    if (drawn || latest !== origin) end(latest - origin);
  };
  divider.addEventListener("pointermove", moved);
  divider.addEventListener("pointerup", release);
  divider.addEventListener("pointercancel", release);
}

/** One row of panes, left to right, with a divider after each. */
export class Split {
  private readonly dividers: HTMLElement[];

  constructor(
    private readonly items: readonly SplitItem[],
    private readonly sizes: PaneSizes,
    private readonly host: SplitHost,
  ) {
    this.dividers = items.map((item, i) => {
      const divider = this.divider(i);
      item.element.after(divider);
      return divider;
    });
  }

  /** Take the dividers out, for a layout that no longer holds this split. */
  dispose(): void {
    for (const d of this.dividers) d.remove();
    for (const item of this.items) item.element.classList.remove("split-closing");
  }

  /** Write every item's weight, and show a divider only between two visible items. */
  apply(): void {
    this.items.forEach((item, i) => {
      item.element.style.setProperty("--pane-weight", String(this.sizes.weight(item.id)));
      const divider = this.dividers[i];
      const next = this.host.isVisible(item.id) ? this.nextVisible(i) : null;
      divider.hidden = next === null;
      if (next === null) return;
      const [a, b] = [this.sizes.weight(item.id), this.sizes.weight(next.id)];
      divider.setAttribute("aria-label", `Resize ${item.label} and ${next.label}`);
      divider.setAttribute("aria-valuenow", String(Math.round((100 * a) / (a + b))));
    });
  }

  private nextVisible(i: number): SplitItem | null {
    return this.items.slice(i + 1).find((item) => this.host.isVisible(item.id)) ?? null;
  }

  private divider(i: number): HTMLElement {
    const d = el("div", "splitter splitter-row");
    d.setAttribute("role", "separator");
    // A separator's orientation is its own line's: a divider between columns
    // is a vertical line.
    d.setAttribute("aria-orientation", "vertical");
    d.setAttribute("aria-valuemin", "0");
    d.setAttribute("aria-valuemax", "100");
    d.tabIndex = 0;
    d.addEventListener("pointerdown", (e) => this.press(i, d, e));
    d.addEventListener("dblclick", () => {
      const next = this.nextVisible(i);
      if (!next) return;
      this.sizes.reset(this.items[i].id, next.id);
      this.apply();
      this.host.changed();
    });
    d.addEventListener("keydown", (e) => {
      const delta = arrowDelta("row", e.key);
      if (delta === 0) return;
      e.preventDefault();
      // No pane closes under a key: closing hides this divider, and the focus
      // with it. The Panes menu closes a pane from the keyboard.
      const drag = this.begin(i, false);
      if (!drag) return;
      this.show(drag.moveTo(delta));
      this.finish(drag);
    });
    return d;
  }

  /**
   * A drag of divider `i`, measured now, or null when it divides nothing.
   * Unless `closes`, neither pane beside it closes.
   */
  private begin(i: number, closes: boolean): Drag | null {
    const before = this.items[i];
    const after = this.nextVisible(i);
    if (!after) return null;
    const width = (item: SplitItem) => item.element.getBoundingClientRect().width;
    return this.sizes.begin(before.id, after.id, width(before), width(after), {
      before: closes && this.host.canClose(before.id),
      after: closes && this.host.canClose(after.id),
    });
  }

  private press(i: number, divider: HTMLElement, e: PointerEvent): void {
    if (e.button !== 0) return;
    const drag = this.begin(i, true);
    if (!drag) return;
    // A press that did not move changes nothing, even beside a pane already
    // under `CLOSE_BELOW` in a small window.
    trackDrag(
      divider,
      "row",
      e,
      (delta) => this.show(drag.moveTo(delta)),
      (delta) => {
        this.show(drag.moveTo(delta));
        this.finish(drag);
      },
    );
  }

  /** Draw a drag in progress, tinting the pane that would close. */
  private show(state: DragState): void {
    this.apply();
    for (const item of this.items) {
      item.element.classList.toggle("split-closing", state.closing === item.id);
    }
  }

  private finish(drag: Drag): void {
    const closed = drag.end();
    for (const item of this.items) item.element.classList.remove("split-closing");
    if (closed !== null) this.host.close(closed);
    this.apply();
    this.host.changed();
  }
}
