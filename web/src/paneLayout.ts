// Where the panes go. In the `row` layout every pane shares one row, one screen
// tall. In the `below` layout the wide panes, which draw the operator graph,
// take the full width under a row of the rest: a graph drawn left to right needs
// width, and the trees and the source need height.
//
// Both layouts share one DOM: a top region and a bottom region, a divider
// between them, and the panes' own dividers inside each region (`splitters.ts`).
// The `row` layout leaves the bottom region empty. Switching layouts moves the
// wide panels between the regions and leaves every other panel where it is, so
// no view is rebuilt.
//
// In the `below` layout the page scrolls. The graph's region is as tall as the
// graph pane draws, and the row above it takes the rest of the screen unless the
// divider under it sets its height in pixels. Neither is taller than a screen
// less a pane's title bar (`--region-max` in `style.css`), which also stops the
// divider. A pane with more than it shows takes the wheel until its end, so a
// strip down the right edge, the gutter, gives the wheel a place that always
// scrolls the page. The gutter stays put while the page moves, so a scroll begun
// there never slides a pane under the pointer to take the wheel over. The
// header, held at the top, does the same.

import { el } from "./dom";
import { CLOSE_BELOW, PaneSizes, loadPaneSizes, paneSizesKey, savePaneSizes } from "./paneSizes";
import type { PaneVisibility } from "./paneVisibility";
import { Split, type SplitHost, type SplitItem, arrowDelta, trackDrag } from "./splitters";

export type LayoutMode = "row" | "below";

export const LAYOUT_KEY = "cambra-inspector:layout:v1";

export const TOP_HEIGHT_KEY = "cambra-inspector:top-height:v1";

/** The stored height of the row above the graph, or null for the screen the graph leaves. */
export function loadTopHeight(storage: Pick<Storage, "getItem"> | null): number | null {
  try {
    const px = Number(storage?.getItem(TOP_HEIGHT_KEY) ?? NaN);
    return Number.isFinite(px) && px >= CLOSE_BELOW ? px : null;
  } catch {
    return null;
  }
}

/** The stored layout; `below` when none is stored or it is unreadable. */
function loadLayoutMode(storage: Pick<Storage, "getItem"> | null): LayoutMode {
  try {
    return storage?.getItem(LAYOUT_KEY) === "row" ? "row" : "below";
  } catch {
    return "below";
  }
}

/** One mounted pane, as the layout places it. */
export interface LaidPane {
  id: string;
  label: string;
  /** Drawn full width under the others in the `below` layout. */
  wide: boolean;
  panel: HTMLElement;
  /** Re-measure a view that does not measure itself (the source editor). */
  reveal: (() => void) | void;
}

const TOP = "top";
const BOTTOM = "bottom";

/** Where the panes' sizes persist. Every row of panes shares one `PaneSizes`. */
const ROW_SIZES_KEY = paneSizesKey("row");

export class PaneLayout {
  /** The region every pane is mounted into, which holds the row of panes. */
  readonly top: HTMLElement;
  private readonly bottom: HTMLElement;
  /** The divider under the row of panes, which sets the row's height. */
  private readonly edge: HTMLElement;
  private readonly gutter: HTMLElement;
  private readonly rowSizes: PaneSizes;
  private rows: Split[] = [];
  private panes: readonly LaidPane[] = [];
  private mode: LayoutMode;
  /** The row's height in the `below` layout, or null for the screen the graph leaves. */
  private topHeight: number | null;

  constructor(
    private readonly root: HTMLElement,
    private readonly visibility: PaneVisibility,
    private readonly storage: Storage | null,
    ids: readonly string[],
  ) {
    this.mode = loadLayoutMode(storage);
    this.top = el("div", "panes-region panes-top");
    this.bottom = el("div", "panes-region panes-bottom");
    this.edge = this.edgeDivider();
    // `aria-hidden`: the gutter is a place for the wheel, and the keyboard
    // scrolls the page without it.
    this.gutter = el("div", "page-gutter");
    this.gutter.title = "Scroll the page";
    this.gutter.setAttribute("aria-hidden", "true");
    root.append(this.top, this.edge, this.bottom, this.gutter);
    this.rowSizes = new PaneSizes(ids, storage ? loadPaneSizes(storage, ROW_SIZES_KEY) : undefined);
    this.topHeight = loadTopHeight(storage);
    this.applyTopHeight();
  }

  get layout(): LayoutMode {
    return this.mode;
  }

  /** Take the panes mounted into `top`, and place them for the current layout. */
  adopt(panes: readonly LaidPane[]): void {
    this.panes = panes;
    this.place();
    this.apply();
  }

  setLayout(mode: LayoutMode): void {
    if (mode === this.mode) return;
    this.mode = mode;
    try {
      this.storage?.setItem(LAYOUT_KEY, mode);
    } catch {
      // A refused write costs the preference, not the switch.
    }
    this.place();
    this.apply();
    this.measure();
  }

  /**
   * Show the visible panes and hide the rest, then the regions and dividers
   * that hold any. A pane shown again gets back what a drag that closed it
   * lent, and is measured.
   */
  apply(): void {
    let lent = false;
    for (const { id, panel, reveal } of this.panes) {
      const visible = this.visibility.isVisible(id);
      const wasHidden = panel.classList.contains("hidden");
      panel.classList.toggle("hidden", !visible);
      if (visible && wasHidden) {
        if (this.rowSizes.reopened(id)) lent = true;
        reveal?.();
      }
    }
    for (const region of [this.top, this.bottom]) {
      const shown = [...region.querySelectorAll<HTMLElement>(":scope > .panel:not(.hidden)")];
      // `.panel.last-visible` drops the border on a region's rightmost pane. It
      // cannot be `:last-child`: hiding the rightmost pane would leave a border
      // against the window edge.
      for (const panel of region.querySelectorAll(":scope > .panel")) {
        panel.classList.toggle("last-visible", panel === shown[shown.length - 1]);
      }
      region.classList.toggle("hidden", shown.length === 0);
    }
    // The page scrolls when both regions show: either alone is one screen.
    const both = [this.top, this.bottom].every((r) => !r.classList.contains("hidden"));
    this.edge.hidden = !both;
    this.root.classList.toggle("page-scrolls", both);
    for (const split of this.rows) split.apply();
    if (lent) this.saveRowSizes();
  }

  private regionPanes(region: string): LaidPane[] {
    const below = this.mode === "below";
    return this.panes.filter((p) => (region === BOTTOM ? below && p.wide : !(below && p.wide)));
  }

  /**
   * Put each wide panel in the region the layout gives it, and rebuild the
   * dividers between panes, which sit beside the panels they divide.
   */
  private place(): void {
    for (const split of this.rows) split.dispose();
    const below = this.mode === "below";
    this.root.classList.toggle("layout-below", below);
    this.panes.forEach((pane, i) => {
      if (!pane.wide) return;
      if (below) {
        this.bottom.appendChild(pane.panel);
        return;
      }
      // Back in the row at its own position: before the next pane that never
      // left it.
      const next = this.panes.slice(i + 1).find((p) => !p.wide);
      this.top.insertBefore(pane.panel, next?.panel ?? null);
    });
    const host: SplitHost = {
      isVisible: (id) => this.visibility.isVisible(id),
      canClose: (id) => this.visibility.canHide(id),
      close: (id) => this.visibility.setVisible(id, false),
      changed: () => {
        this.saveRowSizes();
        this.measure();
      },
    };
    const item = (p: LaidPane): SplitItem => ({ id: p.id, label: p.label, element: p.panel });
    this.rows = [TOP, BOTTOM]
      .map((region) => this.regionPanes(region).map(item))
      .filter((items) => items.length > 0)
      .map((items) => new Split(items, this.rowSizes, host));
  }

  /**
   * The divider under the row of panes. Dragging it sets the row's height and
   * lengthens or shortens the page; the graph's region keeps its height. The
   * row stops at `CLOSE_BELOW` rather than closing: closing it would hide
   * every pane in it, which is the Panes menu's to do. A double-click gives the
   * row back the screen the graph leaves.
   */
  private edgeDivider(): HTMLElement {
    const d = el("div", "splitter splitter-column");
    d.setAttribute("role", "separator");
    d.setAttribute("aria-orientation", "horizontal");
    d.setAttribute("aria-label", "Resize the panes above the graph");
    d.setAttribute("aria-valuemin", String(CLOSE_BELOW));
    d.tabIndex = 0;
    const height = () => this.top.getBoundingClientRect().height;
    d.addEventListener("pointerdown", (e) => {
      if (e.button !== 0) return;
      const from = height();
      trackDrag(
        d,
        "column",
        e,
        (delta) => this.setTopHeight(from + delta),
        (delta) => {
          this.setTopHeight(from + delta);
          this.topHeightChanged();
        },
      );
    });
    d.addEventListener("dblclick", () => {
      this.topHeight = null;
      this.applyTopHeight();
      this.topHeightChanged();
    });
    d.addEventListener("keydown", (e) => {
      const delta = arrowDelta("column", e.key);
      if (delta === 0) return;
      e.preventDefault();
      this.setTopHeight(height() + delta);
      this.topHeightChanged();
    });
    return d;
  }

  /**
   * The row's height, stopped at the stylesheet's `max-height` for it. Stopped
   * here as well as in CSS, a drag past the cap holds the edge at the cap, and
   * dragging back moves it at once.
   */
  private setTopHeight(px: number): void {
    const cap = parseFloat(getComputedStyle(this.top).maxHeight);
    const capped = Number.isFinite(cap) ? Math.min(px, cap) : px;
    this.topHeight = Math.max(CLOSE_BELOW, Math.round(capped));
    this.applyTopHeight();
  }

  /**
   * The row's height as `--top-height`, which only the `below` layout reads.
   * `.fixed` holds the row at it; without one, the row takes the screen the
   * graph leaves.
   */
  private applyTopHeight(): void {
    this.top.classList.toggle("fixed", this.topHeight !== null);
    if (this.topHeight === null) {
      this.top.style.removeProperty("--top-height");
      this.edge.removeAttribute("aria-valuenow");
      this.edge.setAttribute("aria-valuetext", "the screen the graph leaves");
      return;
    }
    this.top.style.setProperty("--top-height", `${this.topHeight}px`);
    this.edge.setAttribute("aria-valuenow", String(this.topHeight));
    this.edge.setAttribute("aria-valuetext", `${this.topHeight} pixels`);
  }

  private topHeightChanged(): void {
    try {
      if (this.topHeight === null) this.storage?.removeItem(TOP_HEIGHT_KEY);
      else this.storage?.setItem(TOP_HEIGHT_KEY, String(this.topHeight));
    } catch {
      // A refused write costs the preference, not the resize.
    }
    this.measure();
  }

  /**
   * Measure every visible pane again. CodeMirror's own resize observer can
   * drop a resize (see the source pane's `mount` in `main.ts`).
   */
  private measure(): void {
    for (const { id, reveal } of this.panes) {
      if (this.visibility.isVisible(id)) reveal?.();
    }
  }

  private saveRowSizes(): void {
    if (this.storage) savePaneSizes(this.storage, ROW_SIZES_KEY, this.rowSizes);
  }
}
