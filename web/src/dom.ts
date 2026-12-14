// Element construction and scrolling shared by the pane views.

/**
 * A new element with an optional class and text.
 *
 * Text goes in through `textContent`, never `innerHTML`: a pane renders payload
 * content — node labels, rendered types, a rejected value in a wire error — and
 * that content is a compiler's output, not markup.
 */
export function el(tag: string, className?: string, text?: string): HTMLElement {
  const node = document.createElement(tag);
  if (className) node.className = className;
  if (text !== undefined) node.textContent = text;
  return node;
}

/** Where a scroll puts a span within its scroller's viewport, along one axis. */
export type ScrollAlign = "start" | "center" | "end" | "nearest";

/**
 * How far a viewport from `viewStart` to `viewEnd` moves to show the span from
 * `spanStart` to `spanEnd` at `align`, keeping `margin` at the edge it aligns
 * to. `nearest` moves by the least that shows the span, and not at all when it
 * already shows. Every position is in the same coordinates, such as client
 * pixels.
 */
export function scrollDelta(
  align: ScrollAlign,
  spanStart: number,
  spanEnd: number,
  viewStart: number,
  viewEnd: number,
  margin = 0,
): number {
  switch (align) {
    case "start":
      return spanStart - viewStart - margin;
    case "end":
      return spanEnd - viewEnd + margin;
    case "center":
      return (spanStart + spanEnd) / 2 - (viewStart + viewEnd) / 2;
    case "nearest":
      if (spanStart < viewStart + margin) return spanStart - viewStart - margin;
      if (spanEnd > viewEnd - margin) return spanEnd - viewEnd + margin;
      return 0;
  }
}

/**
 * Scroll `scroller` until `target` shows at `block` vertically and `inline`
 * horizontally, moving no other scroll container.
 *
 * `Element.scrollIntoView` moves every scrollable ancestor, the page included,
 * so on a page that scrolls, a selection in one pane would carry the page to
 * the pane that answers it. A pane scrolls itself and never the page.
 */
export function scrollWithin(
  scroller: HTMLElement,
  target: Element,
  block: ScrollAlign,
  inline: ScrollAlign = "nearest",
): void {
  const view = scroller.getBoundingClientRect();
  const span = target.getBoundingClientRect();
  // `clientHeight` and `clientWidth` leave out the scrollbars, which hide what
  // is under them.
  const bottom = view.top + scroller.clientHeight;
  const right = view.left + scroller.clientWidth;
  scroller.scrollTop += scrollDelta(block, span.top, span.bottom, view.top, bottom);
  scroller.scrollLeft += scrollDelta(inline, span.left, span.right, view.left, right);
}
