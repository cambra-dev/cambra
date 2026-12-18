// Widgets: interactive figures written in a chapter as
//
//   <!-- widget: name key=value -->
//   ...Markdown fallback...
//   <!-- /widget -->
//
// The build renders the fallback inside `<div class="cb-widget"
// data-widget="name" data-attrs="{json}">`. A widget's hydrate function reads
// its data from that fallback and replaces it. When the fallback does not have
// the shape the widget reads, it throws `WidgetShapeError` before changing
// anything, and the page keeps the fallback.

import { WidgetShapeError } from "./shape";
import { stackMap } from "./stackMap";
import { tabs } from "./tabs";

export type Hydrate = (root: HTMLElement, attrs: Record<string, string>) => void;

export const WIDGETS: Record<string, Hydrate> = {
  "stack-map": stackMap,
  tabs,
};

export function hydrateWidgets(root: ParentNode, widgets: Record<string, Hydrate> = WIDGETS): void {
  for (const el of root.querySelectorAll<HTMLElement>(".cb-widget[data-widget]")) {
    const name = el.dataset.widget!;
    const hydrate = widgets[name];
    if (hydrate === undefined) {
      console.warn(`No widget is named ${name}; showing its fallback.`);
      continue;
    }
    try {
      hydrate(el, JSON.parse(el.dataset.attrs ?? "{}") as Record<string, string>);
      el.classList.add("is-live");
    } catch (e) {
      if (!(e instanceof WidgetShapeError)) throw e;
      console.warn(`Widget ${name}: ${e.message}; showing its fallback.`);
    }
  }
}
