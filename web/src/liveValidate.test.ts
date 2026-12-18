import { describe, expect, it } from "vitest";

import probeFrameJson from "./__fixtures__/probe_frame.json";
import { validateLiveFrame } from "./liveValidate";

function row(key: string | null, value: string, deleted = false) {
  return { key, value, deleted };
}

function probe(overrides: Record<string, unknown> = {}) {
  return {
    producerId: 1,
    producer: "MapResultWithSource#1",
    shape: "DataFunction",
    completeness: "True",
    obsolete: null,
    note: null,
    seq: 0,
    stale: false,
    total: 1,
    dropped: 0,
    rows: [row("u0", '"a"')],
    ...overrides,
  };
}

function frame(overrides: Record<string, unknown> = {}) {
  return {
    version: 1,
    published: 1,
    final: false,
    nodes: [{ nodeId: 202, probes: [probe()] }],
    sources: [{ nodeIds: [208], name: "stdin", total: 1, dropped: 0, rows: [row("u0", '"a"')] }],
    ...overrides,
  };
}

describe("validateLiveFrame", () => {
  it("accepts a frame and returns it typed", () => {
    const f = validateLiveFrame(frame());
    expect(f.published).toBe(1);
    expect(f.nodes[0]?.probes[0]?.rows[0]?.value).toBe('"a"');
    expect(f.sources[0]?.name).toBe("stdin");
  });

  it("names the failing path", () => {
    expect(() => validateLiveFrame(frame({ published: "1" }))).toThrow(/frame\.published/);
    expect(() => validateLiveFrame(frame({ version: undefined }))).toThrow(/frame\.version/);
    const bad = frame({ nodes: [{ nodeId: 1, probes: [probe({ rows: [{ key: "u0" }] })] }] });
    expect(() => validateLiveFrame(bad)).toThrow(/nodes\[0\]\.probes\[0\]\.rows\[0\]\.value/);
  });

  // The counts are the pane's only claim about completeness, so a frame that
  // disagrees with itself must not reach a renderer that would present it as
  // whole.
  it("rejects counts that disagree with the rows that arrived", () => {
    const bad = frame({ nodes: [{ nodeId: 1, probes: [probe({ total: 9, dropped: 0 })] }] });
    expect(() => validateLiveFrame(bad)).toThrow(/counts/);
  });

  // Ascending order is what keeps the pane's groups from reshuffling; the
  // backend sorts, and unsorted the array arrived differently on every run.
  it("rejects nodes that are not in ascending id order", () => {
    const bad = frame({
      nodes: [
        { nodeId: 9, probes: [probe()] },
        { nodeId: 2, probes: [probe()] },
      ],
    });
    expect(() => validateLiveFrame(bad)).toThrow(/nodes\[1\]\.nodeId/);
  });

  it("rejects a node whose probes repeat an id", () => {
    const bad = frame({
      nodes: [{ nodeId: 1, probes: [probe({ producerId: 3 }), probe({ producerId: 3 })] }],
    });
    expect(() => validateLiveFrame(bad)).toThrow(/distinct producerIds/);
  });

  // `null` is the backend saying the consumer has released nothing, not a
  // missing field.
  it("accepts an obsolete guard or null, and nothing else", () => {
    const released = validateLiveFrame(
      frame({ nodes: [{ nodeId: 1, probes: [probe({ obsolete: "Function(Domain(LessThanEq(u0)))" })] }] }),
    );
    expect(released.nodes[0]?.probes[0]?.obsolete).toBe("Function(Domain(LessThanEq(u0)))");
    expect(validateLiveFrame(frame()).nodes[0]?.probes[0]?.obsolete).toBeNull();
    const bad = frame({ nodes: [{ nodeId: 1, probes: [probe({ obsolete: undefined })] }] });
    expect(() => validateLiveFrame(bad)).toThrow(/probes\[0\]\.obsolete/);
  });

  it("accepts a keyless row, which a Scalar produces", () => {
    const f = validateLiveFrame(
      frame({ nodes: [{ nodeId: 1, probes: [probe({ rows: [row(null, '"x"')] })] }] }),
    );
    expect(f.nodes[0]?.probes[0]?.rows[0]?.key).toBeNull();
  });
});

// The golden frame `a_probe_frame_matches_its_golden` pins on the Rust side
// (`src/inspector_model/frame.rs`). Validating it here is what makes the Rust
// renderer and this validator agree on one frame.
describe("the golden probe frame", () => {
  it("is a valid live frame", () => {
    const f = validateLiveFrame(probeFrameJson);
    expect(f.nodes.map((n) => n.nodeId)).toEqual([1, 2, 3, 4]);
    expect(f.nodes[1]?.probes.map((p) => p.producerId)).toEqual([1, 2]);
    expect(f.sources[0]?.nodeIds).toEqual([1]);
    expect(f.nodes[1]?.probes[1]?.obsolete).toBe(
      "Function(Domain(Intervals { range: UInt, set: IntervalSet { intervals: [Interval(Finite(FullyBounded(Bound(Closed, u0), Bound(Closed, u0))))] } }))",
    );
  });
});
