// How the panes of one split share its length, and the drag that changes it.
// DOM-free: the splitter elements (`splitters.ts`) measure the panes and write
// what this answers.
//
// A pane's share is a weight, its flex-grow: the panes of a split divide its
// length in proportion to the weights of the visible ones. A drag between two
// neighbours moves length from one to the other and leaves every other pane's
// weight as it was. A hidden pane keeps its weight, so showing it again from the
// Panes menu restores its share.

import { SCHEMA_VERSION } from "./wireValidate";

/** A pane dragged narrower than this, in px, closes when the drag ends. */
export const CLOSE_BELOW = 20;

const DEFAULT_WEIGHT = 1;

/**
 * The weight a pane closed by a drag gave its neighbour, which the neighbour
 * returns when the pane is shown again.
 */
interface Loan {
  to: string;
  weight: number;
}

/** What persists: the weights, and the loans not yet returned. */
export interface StoredSizes {
  weights: Record<string, number>;
  loans: Record<string, Loan>;
}

/** Where a drag has put the two panes it moves. */
export interface DragState {
  beforePx: number;
  afterPx: number;
  /** The pane that closes if the drag ends here, or null. */
  closing: string | null;
}

export class PaneSizes {
  private readonly weights = new Map<string, number>();
  private readonly loans = new Map<string, Loan>();

  constructor(
    readonly ids: readonly string[],
    stored?: StoredSizes,
  ) {
    for (const [id, w] of Object.entries(stored?.weights ?? {})) {
      if (ids.includes(id) && isWeight(w)) this.weights.set(id, w);
    }
    for (const [id, loan] of Object.entries(stored?.loans ?? {})) {
      const { to, weight } = (loan ?? {}) as Partial<Loan>;
      if (ids.includes(id) && typeof to === "string" && ids.includes(to) && isWeight(weight)) {
        this.loans.set(id, { to, weight });
      }
    }
  }

  weight(id: string): number {
    return this.weights.get(id) ?? DEFAULT_WEIGHT;
  }

  /**
   * Begin a drag on the divider between `before` and `after`, which are now
   * `beforePx` and `afterPx` long. `closable` says which of the two may close;
   * one that may not stops at `CLOSE_BELOW`.
   *
   * Every move is measured from where the drag began, so a coalesced or
   * dropped move costs nothing but a frame.
   */
  begin(
    before: string,
    after: string,
    beforePx: number,
    afterPx: number,
    closable: { before: boolean; after: boolean },
  ): Drag {
    const total = beforePx + afterPx;
    // The pair's weight before the drag, which its length is divided by.
    const start = [this.weight(before), this.weight(after)] as const;
    const pair = start[0] + start[1];
    let state: DragState = { beforePx, afterPx, closing: null };
    return {
      before,
      after,
      moveTo: (delta) => {
        // Nothing to divide: the pair is not laid out.
        if (total <= 0) return state;
        const lo = closable.before ? 0 : Math.min(CLOSE_BELOW, total);
        const hi = total - (closable.after ? 0 : Math.min(CLOSE_BELOW, total));
        const b = Math.min(hi, Math.max(lo, beforePx + delta));
        const a = total - b;
        const closing =
          closable.before && b < CLOSE_BELOW
            ? before
            : closable.after && a < CLOSE_BELOW
              ? after
              : null;
        this.weights.set(before, (pair * b) / total);
        this.weights.set(after, (pair * a) / total);
        state = { beforePx: b, afterPx: a, closing };
        return state;
      },
      end: () => {
        const closing = state.closing;
        if (closing === null) return null;
        const [kept, other] = closing === before ? [start[0], after] : [start[1], before];
        this.weights.set(closing, kept);
        this.weights.set(other, pair);
        this.loans.set(closing, { to: other, weight: kept });
        return closing;
      },
    };
  }

  /** Give both panes beside a divider the default weight. */
  reset(before: string, after: string): void {
    this.weights.delete(before);
    this.weights.delete(after);
  }

  /**
   * `id` was shown again. If a drag closed it, the neighbour that took its
   * weight returns it, so the pane comes back at the length it had before that
   * drag. A neighbour that has since shrunk below the loan keeps what it has.
   * Answers whether there was a loan, which changes what persists.
   */
  reopened(id: string): boolean {
    const loan = this.loans.get(id);
    if (!loan) return false;
    this.loans.delete(id);
    const held = this.weight(loan.to);
    if (held > loan.weight) this.weights.set(loan.to, held - loan.weight);
    return true;
  }

  stored(): StoredSizes {
    return {
      weights: Object.fromEntries(this.weights),
      loans: Object.fromEntries(this.loans),
    };
  }
}

/** One drag of one divider. */
export interface Drag {
  readonly before: string;
  readonly after: string;
  /** Put the divider `delta` px past where the drag began. */
  moveTo(delta: number): DragState;
  /**
   * End the drag, answering the pane to hide, or null. A pane that closes
   * keeps the weight it had before the drag, and its neighbour takes the
   * pair's whole weight, which it returns on `reopened`.
   */
  end(): string | null;
}

function isWeight(w: unknown): w is number {
  return typeof w === "number" && Number.isFinite(w) && w > 0;
}

/**
 * The persisted sizes of the split `name`. Keyed on `SCHEMA_VERSION` for the
 * reason the hidden set is (`paneVisibility.ts`): the ids are the compiler's
 * pane ids.
 */
export function paneSizesKey(name: string): string {
  return `cambra-inspector:pane-sizes:${name}:v${SCHEMA_VERSION}`;
}

/** The stored sizes, or none: anything unparseable reads as the defaults. */
export function loadPaneSizes(storage: Pick<Storage, "getItem">, key: string): StoredSizes {
  const none: StoredSizes = { weights: {}, loans: {} };
  try {
    const raw = storage.getItem(key);
    if (raw === null) return none;
    const parsed: unknown = JSON.parse(raw);
    if (typeof parsed !== "object" || parsed === null) return none;
    const { weights, loans } = parsed as Partial<StoredSizes>;
    return {
      weights: typeof weights === "object" && weights !== null ? weights : {},
      loans: typeof loans === "object" && loans !== null ? loans : {},
    };
  } catch {
    return none;
  }
}

export function savePaneSizes(
  storage: Pick<Storage, "setItem">,
  key: string,
  sizes: PaneSizes,
): void {
  try {
    storage.setItem(key, JSON.stringify(sizes.stored()));
  } catch {
    // A refused write costs the preference, not the resize.
  }
}
