// A host for tests: every method answers from an override or a fixed default,
// and every call is logged.

import type { CambraHost } from "./host";

export interface MockHost extends CambraHost {
  calls: { method: keyof CambraHost; args: unknown[] }[];
}

const DEFAULTS: CambraHost = {
  run: async () => ({ ok: true, outputs: [] }),
  check: async () => ({ ok: true, interface: "" }),
  start: async () => ({ ok: true, session: 1, routes: [], outputs: [] }),
  request: async (_s, method, target, body) => ({
    status: 200,
    body: `${method} ${target} ${body}`,
    outputs: [],
  }),
  stdin: async (_s, line) => ({ outputs: [], done: line === null }),
  reload: async () => ({ ok: true, summary: "", outputs: [] }),
  stop: async () => {},
};

export function createMockHost(overrides: Partial<CambraHost> = {}): MockHost {
  const impl = { ...DEFAULTS, ...overrides };
  const calls: MockHost["calls"] = [];
  const logged = <K extends keyof CambraHost>(method: K): CambraHost[K] =>
    ((...args: unknown[]) => {
      calls.push({ method, args });
      return (impl[method] as (...a: unknown[]) => unknown)(...args);
    }) as CambraHost[K];
  return {
    calls,
    run: logged("run"),
    check: logged("check"),
    start: logged("start"),
    request: logged("request"),
    stdin: logged("stdin"),
    reload: logged("reload"),
    stop: logged("stop"),
  };
}
