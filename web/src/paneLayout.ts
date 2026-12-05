// Where the panes go. In the `row` layout every pane shares one row. In the
// `below` layout the wide panes, which draw the operator graph, take the full
// width under a row of the rest: a graph drawn left to right needs width, and
// the trees and the source need height.
//
// Both layouts share one DOM: a top region and a bottom region, a divider
// between them, and the panes' own dividers inside each region (`splitters.ts`).
// The `row` layout leaves the bottom region empty. Switching layouts moves the
// wide panels between the regions and leaves every other panel where it is, so
// no view is rebuilt.

import { el } from "./dom";
import { PaneSizes, loadPaneSizes, paneSizesKey, savePaneSizes } from "./paneSizes";
import type { PaneVisibility } from "./paneVisibility";
import { Split, type SplitHost, type SplitItem } from "./splitters";

export type LayoutMode = "row" | "below";

export const LAYOUT_KEY = "cambra-inspector:layout:v1";

/** The stored layout; `below` when none is stored or it is unreadable. */
export function loadLayoutMode(storage: Pick<Storage, "getItem"> | null): LayoutMode {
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

// The two regions, as the vertical split's items.
const TOP = "top";
const BOTTOM = "bottom";

export class PaneLayout {
  /** The region every pane is mounted into, which holds the row of panes. */
  readonly top: HTMLElement;
  private readonly bottom: HTMLElement;
  private readonly rowSizes: PaneSizes;
  private readonly columnSizes: PaneSizes;
  private readonly column: Split;
  private rows: Split[] = [];
  private panes: readonly LaidPane[] = [];
  private bottomShown = false;
  private mode: LayoutMode;

  constructor(
    private readonly root: HTMLElement,
    private readonly visibility: PaneVisibility,
    private readonly storage: Storage | null,
    ids: readonly string[],
    mode: LayoutMode,
  ) {
    this.mode = mode;
    this.top = el("div", "panes-region panes-top");
    this.bottom = el("div", "panes-region panes-bottom");
    root.append(this.top, this.bottom);
    this.rowSizes = new PaneSizes(ids, this.stored("row"));
    this.columnSizes = new PaneSizes([TOP, BOTTOM], this.stored("column"));
    const regions: SplitItem[] = [
      { id: TOP, label: "the panes", element: this.top },
      { id: BOTTOM, label: "the graph", element: this.bottom },
    ];
    this.column = new Split(regions, this.columnSizes, "column", {
      isVisible: (id) => this.regionPanes(id).some((p) => visibility.isVisible(p.id)),
      // The row of panes stops at `CLOSE_BELOW` rather than closing: closing it
      // would hide every pane in it, which is the Panes menu's to do.
      canClose: (id) => {
        if (id === TOP) return false;
        const shown = this.regionPanes(BOTTOM).filter((p) => visibility.isVisible(p.id));
        return visibility.visibleCount() > shown.length;
      },
      close: () => {
        for (const p of this.regionPanes(BOTTOM)) visibility.setVisible(p.id, false);
      },
      changed: () => this.changed("column", this.columnSizes),
    });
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
    const bottomShown = !this.bottom.classList.contains("hidden");
    if (bottomShown && !this.bottomShown && this.columnSizes.reopened(BOTTOM)) {
      this.save("column", this.columnSizes);
    }
    this.bottomShown = bottomShown;
    for (const split of this.rows) split.apply();
    this.column.apply();
    if (lent) this.save("row", this.rowSizes);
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
      changed: () => this.changed("row", this.rowSizes),
    };
    const item = (p: LaidPane): SplitItem => ({ id: p.id, label: p.label, element: p.panel });
    this.rows = [TOP, BOTTOM]
      .map((region) => this.regionPanes(region).map(item))
      .filter((items) => items.length > 0)
      .map((items) => new Split(items, this.rowSizes, "row", host));
  }

  private changed(name: string, sizes: PaneSizes): void {
    this.save(name, sizes);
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

  private stored(name: string) {
    return this.storage ? loadPaneSizes(this.storage, paneSizesKey(name)) : undefined;
  }

  private save(name: string, sizes: PaneSizes): void {
    if (this.storage) savePaneSizes(this.storage, paneSizesKey(name), sizes);
  }
}
