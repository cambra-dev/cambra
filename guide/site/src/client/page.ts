import type { PageData } from "../model";
import { highlightPre } from "./highlight";
import { type PageContext, hydratePrograms } from "./programs";
import { hydrateWidgets } from "./widgets/registry";

/** Hydrates a chapter: widgets first, which may take blocks over, then highlighting, then programs. */
export function hydratePage(root: ParentNode, page: PageData, host: PageContext["host"]): PageContext {
  hydrateWidgets(root);
  for (const pre of root.querySelectorAll<HTMLElement>("pre[data-highlight]")) highlightPre(pre);
  const ctx: PageContext = { page, editors: new Map(), host, serves: new Map() };
  hydratePrograms(root, ctx);
  return ctx;
}
