// ELK itself, on the requests the operator pane sends for every gallery
// program. The view tests stub the layout; this is where the contract in
// `./layout` is held against the engine that ships.
//
// What can go wrong silently is the port arithmetic: `FIXED_ORDER` reads
// `port.index` clockwise, so an index counted the other way reverses every
// consumer's inputs and still draws a plausible graph.

import { describe, expect, it } from "vitest";

import { allDumped, fixture, operatorPaneById } from "../__fixtures__/helpers";
import { labelledEdges, layoutRequestOf } from "../operatorView";
import { ElkLayout } from "./elk";
import type { LayoutRequest, Placed, PlacedLabel } from "./layout";
import { drawGraphOf } from "./model";

const requests: [string, LayoutRequest][] = allDumped()
  .map(([file, json]) => [file.replace(/\.snapshot\.json$/, ""), fixture(json)] as const)
  .filter(([, snap]) => snap.panes.some((p) => p.kind === "operators"))
  .map(([name, snap]) => {
    const graph = drawGraphOf(operatorPaneById(snap, "post-conversion"));
    return [name, layoutRequestOf(graph, labelledEdges(graph))];
  });

// Coordinates are floating point and ELK rounds port positions.
const NEAR = 0.5;

describe("ElkLayout", () => {
  it.each(requests)("%s: runs every edge from a right side to a left side", async (_, request) => {
    const placed = await new ElkLayout().run(request);
    const at = new Map(placed.nodes.map((n) => [n.id, n]));
    for (const e of request.edges) {
      const points = routeOf(placed, e.id);
      const source = at.get(e.source)!;
      const target = at.get(e.target)!;
      expect(Math.abs(points[0].x - (source.x + source.width))).toBeLessThan(NEAR);
      expect(Math.abs(points[points.length - 1].x - target.x)).toBeLessThan(NEAR);
    }
  });

  it.each(requests)("%s: routes every edge as a chain of cubic curves", async (_, request) => {
    const placed = await new ElkLayout().run(request);
    for (const e of request.edges) expect((routeOf(placed, e.id).length - 1) % 3).toBe(0);
  });

  it.each(requests)("%s: enters each consumer in port order, top first", async (_, request) => {
    const placed = await new ElkLayout().run(request);
    for (const edges of byTarget(request).values()) {
      const ends = [...edges]
        .sort((a, b) => a.port - b.port)
        .map((e) => routeOf(placed, e.id).at(-1)!.y);
      for (let i = 1; i < ends.length; i++) expect(ends[i]).toBeGreaterThan(ends[i - 1]);
    }
  });

  it.each(requests)("%s: keeps each box's width and grows it only to fit", async (_, request) => {
    const placed = await new ElkLayout().run(request);
    const asked = new Map(request.nodes.map((n) => [n.id, n]));
    for (const n of placed.nodes) {
      expect(n.width).toBeCloseTo(asked.get(n.id)!.width, 3);
      expect(n.height).toBeGreaterThanOrEqual(asked.get(n.id)!.height);
    }
  });

  it.each(requests)("%s: sets each label left of its consumer, apart from the others", async (_, request) => {
    const placed = await new ElkLayout().run(request);
    const at = new Map(placed.nodes.map((n) => [n.id, n]));
    for (const edges of byTarget(request).values()) {
      const labels: PlacedLabel[] = [];
      for (const e of edges) {
        const label = placed.edges.find((p) => p.id === e.id)?.label;
        expect(label === undefined).toBe(e.label === undefined);
        if (!label) continue;
        const target = at.get(e.target)!;
        expect(label.text).toBe(e.label!.text);
        expect(label.x + label.width).toBeLessThanOrEqual(target.x + NEAR);
        expect(label.y + label.height).toBeGreaterThan(target.y - label.height);
        expect(label.y).toBeLessThan(target.y + target.height + label.height);
        labels.push(label);
      }
      for (const [i, a] of labels.entries()) {
        for (const b of labels.slice(i + 1)) {
          const apart =
            a.y + a.height <= b.y + NEAR ||
            b.y + b.height <= a.y + NEAR ||
            a.x + a.width <= b.x + NEAR ||
            b.x + b.width <= a.x + NEAR;
          expect(apart).toBe(true);
        }
      }
    }
  });
});

function routeOf(placed: Placed, id: string): { x: number; y: number }[] {
  const points = placed.edges.find((e) => e.id === id)?.points ?? [];
  expect(points.length).toBeGreaterThanOrEqual(2);
  return points;
}

function byTarget(request: LayoutRequest): Map<string, LayoutRequest["edges"]> {
  const into = new Map<string, LayoutRequest["edges"]>();
  for (const e of request.edges) into.set(e.target, [...(into.get(e.target) ?? []), e]);
  return into;
}
