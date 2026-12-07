// The layered layout, on ELK.
//
// `elk.bundled.js` is the build with no worker: `vite-plugin-singlefile` emits
// one file, and a worker entry point does not survive that. It resolves its
// promise on the calling thread, so a layout blocks the frame it runs in.
//
// That block is tens of milliseconds, not a few. Measured on the options below,
// against a dataflow-shaped graph: 24 ms at 45 nodes — the size the HTTP
// accumulator draws — 45 ms at 120, and 466 ms at 600. The first layout of a
// session adds roughly 60 ms of warm-up on top. Nothing bounds the node count,
// so a large program pays the tail of that curve on the main thread. The pane
// stays usable at the sizes the gallery reaches; a graph an order of magnitude
// larger wants the worker back, which means giving up the single-file bundle.
//
// Back edges never reach here. They are the pane's cycle set, the edges the wire
// marks `deferred`. Given them as ordinary edges, ELK's cycle breaker reverses
// whichever edge its heuristic picks, and the wire already names the one that
// closes each cycle. The caller draws them as back edges.
//
// Every node gets one output port on its right side and one input port per edge
// into it on its left, in the request's port order. ELK's `FIXED_ORDER` reads
// `port.index` clockwise from the top-left corner, so the right side's port
// comes first and the left side's run from the bottom up: input port `k` of `n`
// takes index `n - k`. A port's label is the edge's, set outside the box, and
// ELK reserves the room it takes between the layers.

import ELK from "elkjs/lib/elk.bundled.js";
import type { ElkExtendedEdge, ElkNode, ElkPort } from "elkjs/lib/elk-api";

import type { GraphLayout, LayoutEdge, LayoutRequest, Placed, PlacedLabel } from "./layout";

const OPTIONS = {
  "elk.algorithm": "layered",
  "elk.direction": "RIGHT",
  // Curves rather than right angles, which run neighbouring edges down one
  // shared vertical channel. `CONSERVATIVE` runs an edge straight past the
  // layers it crosses and curves it in the gaps between them.
  "elk.edgeRouting": "SPLINES",
  "elk.layered.edgeRouting.splines.mode": "CONSERVATIVE",
  // The reader follows one edge at a time, so crossings cost more than area.
  "elk.layered.thoroughness": "10",
  "elk.layered.nodePlacement.strategy": "BRANDES_KOEPF",
  "elk.portLabels.placement": "OUTSIDE",
};

/**
 * Vertical room per input port, in px.
 *
 * A port's label sits above its edge, so ports closer than a label's height
 * would stack one label onto the next port's edge.
 */
const PORT_GAP = 14;

const outPort = (node: string) => `${node}:out`;
const inPort = (edge: LayoutEdge) => `${edge.target}:in:${edge.port}`;

export class ElkLayout implements GraphLayout {
  private readonly elk = new ELK();

  async run(request: LayoutRequest): Promise<Placed> {
    const inputs = new Map<string, LayoutEdge[]>();
    for (const e of request.edges) {
      (inputs.get(e.target) ?? inputs.set(e.target, []).get(e.target)!).push(e);
    }
    const graph: ElkNode = {
      id: "root",
      layoutOptions: {
        ...OPTIONS,
        "elk.spacing.nodeNode": String(request.nodeGap),
        "elk.layered.spacing.nodeNodeBetweenLayers": String(request.layerGap),
        "elk.spacing.portPort": String(PORT_GAP),
      },
      children: request.nodes.map((n) => {
        const into = (inputs.get(n.id) ?? []).sort((a, b) => a.port - b.port);
        const ports: ElkPort[] = [
          {
            id: outPort(n.id),
            width: 0,
            height: 0,
            layoutOptions: { "elk.port.side": "EAST", "elk.port.index": "0" },
          },
          ...into.map(
            (e): ElkPort => ({
              id: inPort(e),
              width: 0,
              height: 0,
              layoutOptions: {
                "elk.port.side": "WEST",
                "elk.port.index": String(into.length - e.port),
              },
              labels: e.label ? [{ ...e.label, id: `${inPort(e)}:label` }] : [],
            }),
          ),
        ];
        return {
          id: n.id,
          width: n.width,
          height: n.height,
          ports,
          layoutOptions: {
            "elk.portConstraints": "FIXED_ORDER",
            // The node keeps the size asked for unless its ports need more.
            "elk.nodeSize.constraints": "PORTS MINIMUM_SIZE",
            "elk.nodeSize.minimum": `(${n.width}, ${n.height})`,
          },
        };
      }),
      edges: request.edges.map((e) => ({
        id: e.id,
        sources: [outPort(e.source)],
        targets: [inPort(e)],
      })),
    };
    const laid = await this.elk.layout(graph);

    // A port's label is relative to its port, and the port to its node.
    const labels = new Map<string, PlacedLabel>();
    for (const c of laid.children ?? []) {
      for (const p of c.ports ?? []) {
        const l = p.labels?.[0];
        if (!l) continue;
        labels.set(p.id, {
          text: l.text ?? "",
          x: (c.x ?? 0) + (p.x ?? 0) + (l.x ?? 0),
          y: (c.y ?? 0) + (p.y ?? 0) + (l.y ?? 0),
          width: l.width ?? 0,
          height: l.height ?? 0,
        });
      }
    }
    const byId = new Map(request.edges.map((e) => [e.id, e]));
    return {
      width: laid.width ?? 0,
      height: laid.height ?? 0,
      nodes: (laid.children ?? []).map((c) => ({
        id: c.id,
        x: c.x ?? 0,
        y: c.y ?? 0,
        width: c.width ?? 0,
        height: c.height ?? 0,
      })),
      edges: ((laid.edges ?? []) as ElkExtendedEdge[]).map((e) => {
        const section = e.sections?.[0];
        const points = section
          ? [section.startPoint, ...(section.bendPoints ?? []), section.endPoint]
          : [];
        const asked = byId.get(e.id);
        const label = asked ? labels.get(inPort(asked)) : undefined;
        return { id: e.id, points: points.map((p) => ({ x: p.x, y: p.y })), label };
      }),
    };
  }
}
