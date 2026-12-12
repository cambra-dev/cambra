import { posix } from "node:path";

export interface LinkContext {
  /** The chapter directory relative to the repository root, POSIX, without a trailing slash. */
  guidePath: string;
  /** Chapter file name -> built page file name. */
  pages: ReadonlyMap<string, string>;
  /** Prefix that a repository-relative path is appended to, ending in `/`. */
  repoUrl: string;
}

const ABSOLUTE = /^(?:[a-z][a-z0-9+.-]*:|\/\/|#)/i;

/** The repository-relative path a link points at, or null for one the site leaves alone. */
function repoPath(path: string, ctx: LinkContext): string | null {
  // On GitHub a link starting with `/` is relative to the repository root.
  const rel = path.startsWith("/")
    ? posix.normalize(path.slice(1))
    : posix.normalize(posix.join(ctx.guidePath, path));
  return rel === ".." || rel.startsWith("../") ? null : rel;
}

function split(href: string): [string, string] {
  const m = /^([^?#]*)(.*)$/.exec(href)!;
  return [m[1], m[2]];
}

/**
 * Points a link between chapters at the built page, and a link to anything
 * else in the repository at `repoUrl`. Absolute URLs, fragments, and paths
 * that leave the repository are returned unchanged.
 */
export function rewriteLink(href: string, ctx: LinkContext): string {
  if (href === "" || ABSOLUTE.test(href)) return href;
  const [path, suffix] = split(href);
  if (path === "") return href;
  const rel = repoPath(path, ctx);
  if (rel === null) return href;
  const page = posix.dirname(rel) === ctx.guidePath ? ctx.pages.get(posix.basename(rel)) : undefined;
  return page !== undefined ? page + suffix : ctx.repoUrl + rel + suffix;
}

/**
 * An image inside the chapter directory keeps its path relative to it, and the
 * build copies the file to the same place under `dist/`; `asset` receives that
 * path. Any other relative image points at the repository.
 */
export function rewriteImage(src: string, ctx: LinkContext, asset: (path: string) => void): string {
  if (src === "" || ABSOLUTE.test(src)) return src;
  const [path, suffix] = split(src);
  const rel = repoPath(path, ctx);
  if (rel === null) return src;
  if (rel.startsWith(`${ctx.guidePath}/`)) {
    const inGuide = rel.slice(ctx.guidePath.length + 1);
    asset(inGuide);
    return inGuide + suffix;
  }
  return `${ctx.repoUrl}${rel}?raw=true`;
}
