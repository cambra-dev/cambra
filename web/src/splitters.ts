// The dividers between the panes of one split. Dragging one shares the length
// of the two panes beside it between them (`paneSizes.ts`); a pane dragged under
// `CLOSE_BELOW` is tinted, and closes when the drag ends.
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

/**
 * `row` lays its items out left to right and drags horizontally; `column` lays
 * them out top to bottom.
 */
export type Axis = "row" | "column";

export class Split {
  private readonly dividers: HTMLElement[];

  constructor(
    private readonly items: readonly SplitItem[],
    private readonly sizes: PaneSizes,
    private readonly axis: Axis,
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
    const d = el("div", `splitter splitter-${this.axis}`);
    d.setAttribute("role", "separator");
    // A separator's orientation is its own line's: a divider between columns
    // is a vertical line.
    d.setAttribute("aria-orientation", this.axis === "row" ? "vertical" : "horizontal");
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
      const [back, forward] =
        this.axis === "row" ? ["ArrowLeft", "ArrowRight"] : ["ArrowUp", "ArrowDown"];
      const delta = e.key === back ? -KEY_STEP : e.key === forward ? KEY_STEP : 0;
      if (delta === 0) return;
      e.preventDefault();
      const drag = this.begin(i);
      if (!drag) return;
      this.show(drag.moveTo(delta));
      this.finish(drag);
    });
    return d;
  }

  /** A drag of divider `i`, measured now, or null when it divides nothing. */
  private begin(i: number): Drag | null {
    const before = this.items[i];
    const after = this.nextVisible(i);
    if (!after) return null;
    const length = (item: SplitItem) => {
      const r = item.element.getBoundingClientRect();
      return this.axis === "row" ? r.width : r.height;
    };
    return this.sizes.begin(before.id, after.id, length(before), length(after), {
      before: this.host.canClose(before.id),
      after: this.host.canClose(after.id),
    });
  }

  private press(i: number, divider: HTMLElement, e: PointerEvent): void {
    if (e.button !== 0) return;
    const drag = this.begin(i);
    if (!drag) return;
    e.preventDefault();
    divider.setPointerCapture?.(e.pointerId);
    divider.classList.add("dragging");
    document.body.classList.add(`resizing-${this.axis}`);
    // The pointer's position at the press, so the divider moves by how far the
    // pointer has, rather than jumping to put its edge under the pointer.
    const at = (ev: PointerEvent) => (this.axis === "row" ? ev.clientX : ev.clientY);
    const origin = at(e);
    let latest = origin;
    let frame = 0;
    const move = (ev: PointerEvent) => {
      latest = at(ev);
      if (frame !== 0) return;
      frame = requestAnimationFrame(() => {
        frame = 0;
        this.show(drag.moveTo(latest - origin));
      });
    };
    const release = () => {
      if (frame !== 0) cancelAnimationFrame(frame);
      divider.removeEventListener("pointermove", move);
      divider.removeEventListener("pointerup", release);
      divider.removeEventListener("pointercancel", release);
      divider.classList.remove("dragging");
      document.body.classList.remove(`resizing-${this.axis}`);
      // A press that did not move changes nothing, even beside a pane already
      // under `CLOSE_BELOW` in a small window.
      if (latest === origin) return;
      this.show(drag.moveTo(latest - origin));
      this.finish(drag);
    };
    divider.addEventListener("pointermove", move);
    divider.addEventListener("pointerup", release);
    divider.addEventListener("pointercancel", release);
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
