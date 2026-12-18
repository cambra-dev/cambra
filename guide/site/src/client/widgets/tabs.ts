// `tabs`: each `####` heading in the fallback and the content up to the next
// one become a tab. Content before the first heading stays above the tabs.

import { h } from "../dom";
import { WidgetShapeError } from "./shape";

let instances = 0;

export function tabs(root: HTMLElement): void {
  const children = [...root.children];
  const first = children.findIndex((c) => c.tagName === "H4");
  if (first < 0) throw new WidgetShapeError("the fallback has no #### headings");
  const intro = children.slice(0, first);
  const groups: { heading: Element; content: Element[] }[] = [];
  for (const c of children.slice(first)) {
    if (c.tagName === "H4") groups.push({ heading: c, content: [] });
    else groups[groups.length - 1].content.push(c);
  }

  const prefix = `cb-tabs-${++instances}`;
  const tabButtons = groups.map((_, i) =>
    h("button", {
      type: "button",
      role: "tab",
      id: `${prefix}-tab-${i}`,
      "aria-controls": `${prefix}-panel-${i}`,
      class: "cb-tab",
    }),
  );
  groups.forEach((g, i) => tabButtons[i].append(...[...g.heading.childNodes]));
  // A panel takes its heading's anchor, so a link to the heading opens its tab.
  const panels = groups.map((g, i) =>
    h(
      "div",
      {
        role: "tabpanel",
        id: g.heading.id || `${prefix}-panel-${i}`,
        "aria-labelledby": `${prefix}-tab-${i}`,
        class: "cb-tabpanel",
        tabindex: 0,
      },
      ...g.content,
    ),
  );
  panels.forEach((p, i) => tabButtons[i].setAttribute("aria-controls", p.id));

  const select = (i: number, focus = false) => {
    tabButtons.forEach((b, j) => {
      b.setAttribute("aria-selected", String(i === j));
      b.tabIndex = i === j ? 0 : -1;
      panels[j].hidden = i !== j;
    });
    if (focus) tabButtons[i].focus();
  };

  const list = h("div", { role: "tablist", class: "cb-tablist" }, ...tabButtons);
  list.addEventListener("keydown", (ev) => {
    const at = tabButtons.indexOf(document.activeElement as HTMLButtonElement);
    if (at < 0) return;
    const n = tabButtons.length;
    const to = { ArrowRight: (at + 1) % n, ArrowLeft: (at - 1 + n) % n, Home: 0, End: n - 1 }[ev.key];
    if (to === undefined) return;
    ev.preventDefault();
    select(to, true);
  });
  tabButtons.forEach((b, i) => b.addEventListener("click", () => select(i)));

  const fromHash = () => {
    const i = panels.findIndex((p) => `#${p.id}` === location.hash);
    if (i >= 0) select(i);
  };
  window.addEventListener("hashchange", fromHash);

  root.replaceChildren(...intro, h("div", { class: "cb-tabs" }, list, ...panels));
  select(0);
  fromHash();
}
