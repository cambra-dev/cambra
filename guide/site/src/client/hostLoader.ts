import type { CambraHost, CambraHostModule } from "../host";
import { type Recording, createRecordedHost } from "../recordedHost";

/** The real host's module, relative to the page. Built outside this package; Vite never sees it. */
export const HOST_MODULE = "cambra/cambra-host.js";

export type ActiveHost =
  | { kind: "live"; host: CambraHost }
  | { kind: "recorded"; host: CambraHost; reason: string };

export type HostState = { kind: "loading" } | ActiveHost;

/**
 * Loads the real host on the first `get()`, and falls back to the recorded
 * host when its module is missing or `createHost` fails, as it does without
 * `SharedArrayBuffer`.
 */
export class HostLoader {
  private loading: Promise<ActiveHost> | null = null;

  constructor(
    private readonly recordings: () => Recording[],
    private readonly onState: (state: HostState) => void,
    private readonly importModule: (url: string) => Promise<unknown> = (url) =>
      import(/* @vite-ignore */ url),
  ) {}

  get(): Promise<ActiveHost> {
    this.loading ??= this.load();
    return this.loading;
  }

  private async load(): Promise<ActiveHost> {
    this.onState({ kind: "loading" });
    let active: ActiveHost;
    try {
      const url = new URL(HOST_MODULE, document.baseURI).href;
      const mod = (await this.importModule(url)) as Partial<CambraHostModule>;
      if (typeof mod.createHost !== "function") {
        throw new Error(`${HOST_MODULE} does not export createHost`);
      }
      active = { kind: "live", host: await mod.createHost() };
    } catch (e) {
      const why = e instanceof Error ? e.message : String(e);
      const isolation = globalThis.crossOriginIsolated
        ? ""
        : " The page is not cross-origin isolated, so SharedArrayBuffer is unavailable.";
      active = {
        kind: "recorded",
        host: createRecordedHost(this.recordings()),
        reason: `The compiler did not load: ${why}.${isolation}`,
      };
    }
    this.onState(active);
    return active;
  }
}
