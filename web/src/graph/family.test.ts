// The family table against the operator kinds the gallery programs draw. The
// table is keyed by the interpreter's type names, so an operator renamed or
// added there reaches the frontend as a kind this table does not list.

import { describe, expect, it } from "vitest";

import { allDumped, fixture } from "../__fixtures__/helpers";
import { FAMILIES, FAMILY_OF_KIND, familyOf, kindOf } from "./family";
import { drawGraphOf } from "./model";

const drawnKinds = new Set(
  allDumped().flatMap(([, json]) =>
    fixture(json)
      .panes.filter((p) => p.kind === "operators")
      .flatMap((p) => drawGraphOf(p).nodes.map((n) => kindOf(n.label))),
  ),
);

describe("the family table", () => {
  it("places every kind a gallery program draws", () => {
    expect(drawnKinds.size).toBeGreaterThan(0);
    const unplaced = [...drawnKinds].filter((k) => !(k in FAMILY_OF_KIND));
    expect(unplaced).toEqual([]);
  });

  it("names only families the key lists", () => {
    const listed = new Set(FAMILIES.map(([family]) => family));
    expect(listed.size).toBe(FAMILIES.length);
    for (const family of Object.values(FAMILY_OF_KIND)) expect(listed.has(family)).toBe(true);
  });

  it("puts a kind it does not list in other", () => {
    expect(familyOf("NotAnOperator")).toBe("other");
  });
});
