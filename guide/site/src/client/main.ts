// The script every page loads. The compiler loads on the first Run, Start,
// Check, Reload or try, not with the page. The page links its stylesheet
// (`style.css`) itself, so a page is styled before this script runs.

import type { PageData } from "../model";
import { recordingsFromPage } from "../recordedHost";
import { type HostState, HostLoader } from "./hostLoader";
import { hydratePage } from "./page";

function showHostState(state: HostState): void {
  const el = document.getElementById("host-status");
  if (el === null) return;
  el.dataset.state = state.kind;
  el.textContent = {
    loading: "Loading the compiler…",
    live: "Live compiler",
    recorded: "Recorded output",
  }[state.kind];
  el.title =
    state.kind === "recorded"
      ? `${state.reason} Programs show the output the chapter records, for the text it wrote.`
      : state.kind === "live"
        ? "Programs compile and run in this browser."
        : "";
}

/** Z3 loads when a compile first needs it; `cambra/cambra-host.js` reports that as this event. */
function showSolverState(event: Event): void {
  const el = document.getElementById("host-status");
  if (el === null) return;
  const state = (event as CustomEvent<string>).detail;
  if (state === "loading") {
    el.dataset.state = "loading";
    el.textContent = "Loading the solver (37 MB)…";
    el.title = "This edit needs the SMT solver, which loads once per visit.";
  } else {
    el.dataset.state = "live";
    el.textContent = state === "ready" ? "Live compiler and solver" : "Live compiler, no solver";
    el.title =
      state === "ready"
        ? "Programs compile and run in this browser, and Z3 decides their refinement types."
        : "Z3 did not load, so an edit that raises a new solver query is refused as undecided.";
  }
}
addEventListener("cambra-solver", showSolverState);

const data = document.getElementById("cambra-page");
if (data !== null) {
  const page = JSON.parse(data.textContent ?? "{}") as PageData;
  const loader = new HostLoader(() => recordingsFromPage(page), showHostState);
  const article = document.querySelector("article") ?? document.body;
  hydratePage(article, page, () => loader.get());
  // A page with no programs never loads the compiler, so it shows no status.
  const status = document.getElementById("host-status");
  if (status !== null && page.programs.length === 0) status.hidden = true;
  // On a narrow screen the chapter list starts closed, above the chapter.
  const toc = document.querySelector<HTMLDetailsElement>(".toc-details");
  if (toc !== null && matchMedia("(max-width: 56rem)").matches) toc.open = false;
}
