// The layout contract, stated without reference to who satisfies it.
//
// One implementation ships (`./elk`), on a dependency licensed under the EPL
// rather than this repository's Apache-2.0. Everything the pane knows about
// layout is this file, so replacing the engine is replacing one module — see
// `./NOTICE`.

/** A box to place. Sizes are measured by the caller, which owns the fonts. */
export interface LayoutNode {
  id: string;
  width: number;
  height: number;
}

/** Text set at an edge's target end. Measured by the caller, which owns the fonts. */
export interface LayoutLabel {
  text: string;
  width: number;
  height: number;
}

/** A connection to route. Only edges that may constrain rank belong here. */
export interface LayoutEdge {
  id: string;
  source: string;
  target: string;
  /**
   * Where the edge enters its target: its position among the target's edges in
   * this request, counted from the top. Every edge into one target names a
   * distinct port, and the ports of one target are `0..n`.
   */
  port: number;
  /** Text set beside the edge where it enters its target, or none. */
  label?: LayoutLabel;
}

export interface LayoutRequest {
  nodes: LayoutNode[];
  edges: LayoutEdge[];
  /** Gap between siblings in a layer, in px. */
  nodeGap: number;
  /** Gap between layers, in px. */
  layerGap: number;
}

export interface Point {
  x: number;
  y: number;
}

export interface PlacedNode extends Point {
  id: string;
  width: number;
  height: number;
}

/** A placed label: its top-left corner and its size. */
export interface PlacedLabel extends Point {
  text: string;
  width: number;
  height: number;
}

/** A routed edge: producer end first, consumer end last. */
export interface PlacedEdge {
  id: string;
  /**
   * A chain of cubic Bézier curves: the producer end, then three points per
   * curve, which are its two control points and its end.
   */
  points: Point[];
  /** Where its label went, when it was given one. */
  label?: PlacedLabel;
}

export interface Placed {
  width: number;
  height: number;
  nodes: PlacedNode[];
  edges: PlacedEdge[];
}

/**
 * Places boxes and routes edges, left to right.
 *
 * An edge leaves its source's right side and enters its target's left side at
 * the port the request names, and the ports on one side are in port order from
 * the top. A node may come back taller than it was asked to be, so that its
 * ports fit.
 *
 * Asynchronous because the shipping implementation is. A caller that starts a
 * second layout before the first resolves discards the first's result.
 */
export interface GraphLayout {
  run(request: LayoutRequest): Promise<Placed>;
}
