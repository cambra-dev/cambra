#!/usr/bin/env bash
# Use `set -x` so it's easy to pull out the failing commands.
set -euxo pipefail

ci_fmt() {
  if ((fix)); then cargo fmt; fi
  cargo fmt --check
}
# --all-targets lints the test/example/bench code too, not just the lib. It does
# *not* speed up the later `cargo test` compile: clippy runs via clippy-driver,
# which cargo fingerprints separately from plain rustc, so `test` rebuilds those
# targets regardless. That extra target-checking is why `ci_fast` drops
# `--all-targets` for the local iteration loop (it is kept here so the full gate
# still lints test code).
ci_clippy() { cargo clippy -p cambra -p chl-int -p chl-parser -p chl-interp -p cambra-lsp -p cambra-guide-check --all-targets -- -D warnings; }
# Same lint, in release. The debug checks never compile the test target in
# release, so a `#[cfg(debug_assertions)]`-gated item referenced by ungated code
# (e.g. a test calling a debug-only fn) only breaks here. `-- -D warnings` is
# scoped to our crate, not deps.
ci_clippy_release() { cargo clippy -p cambra -p chl-int -p chl-parser -p chl-interp -p cambra-lsp -p cambra-guide-check --release --all-targets --features cambra/compiler-scaling -- -D warnings; }
# The library with `test-helpers` on, and the differential oracle, the one target that turns
# it on. The passes above compile the library without features, as a consumer builds it, and
# under `cfg(test)`, as the suite does; neither turns the feature on, and the oracle is
# `test = false`, which `--all-targets` leaves out. `ci_formal` builds this configuration
# but lints nothing. A configuration nothing compiles is a configuration that rots.
ci_clippy_oracle() { cargo clippy -p cambra --features test-helpers --lib --test differential_oracle -- -D warnings; }
# The library for `wasm32-unknown-unknown`, which the guide's pages run (`guide/wasm/`). A
# `cfg(target_arch = "wasm32")` item is one no native pass compiles: `src/wasm_api.rs`, the
# imported solver in `smt.rs`, the detached port. Same argument as `ci_clippy_oracle`. Skips
# loudly with no `wasm32-unknown-unknown` target installed; fails instead under CI.
ci_clippy_wasm() {
  local installed
  installed="$(rustup target list --installed 2>/dev/null)" || installed=""
  if ! grep -qx wasm32-unknown-unknown <<<"${installed}"; then
    if [[ -n "${CI:-}" ]]; then
      echo "ci_clippy_wasm: no wasm32-unknown-unknown target under CI" >&2
      return 1
    fi
    echo "ci_clippy_wasm: no wasm32-unknown-unknown target — the WebAssembly configuration not linted" >&2
    return 0
  fi
  cargo clippy -p cambra -p cambra-guide-check --lib --target wasm32-unknown-unknown -- -D warnings
}
# `CAMBRA_REFINEMENT_ORDER` (read at runtime, in debug and test builds) sets the physical
# order refinement sets are built in: `forward` (unset), `reverse`, or `random:<seed>`, which
# draws one order per compiled program from the seed (`src/ccl/ty.rs`, `refinement_order`).
# Set semantics makes that order meaningless by contract, but a consumer that lets it become
# observable — or a dedup keeping the first-inserted of two `eq`-equal refinements — compiles
# clean either way. It reaches planning too, which recovers the order a nested filter's
# predicate implies rather than reading it off the storage this reverses. The workflow runs
# both test gates under `random`, seeded per commit and per gate, so each run puts about half
# the programs in each order and a rerun of the job draws the same ones. On a failure,
# `order_followup.py` reruns each failing test forward and reversed and reports which order
# it fails in. Same argument as `ci_clippy_oracle`: a configuration nothing runs is a
# configuration that rots.
# Every workspace member: `-p cambra` alone does not reach the parser's or the
# interpreter's tests, and a member left out of this list passes by not running.
#
# `--no-fail-fast` because the suite is many binaries: without it the first failing binary
# ends the run and the rest never execute, so a red run reports the failure it found plus
# an unknown number it did not look for.
ci_test() { .github/scripts/order-followup/order_followup.py cargo test -p cambra -p chl-int -p chl-parser -p chl-interp -p cambra-lsp -p cambra-guide-check -q --no-fail-fast; }
# The suite with `debug_assertions` off, which no other gate runs: `ci_test`
# runs it on, and `ci_clippy_release` lints that configuration without running
# it. A check compiled out here and nowhere else makes two compilers, and the
# failure is silent in the direction that matters — a `#[should_panic]` test
# pinning a `debug_assert!` passes in the build where the assert fires and only
# there, and a debug-only path that mints a `NodeId` shifts every id after it.
# Behavior that depends on *optimization* is out of scope: `profile.no-assertions`
# optimizes as `profile.dev` does.
ci_test_no_assertions() { .github/scripts/order-followup/order_followup.py cargo test -p cambra -p chl-int -p chl-parser -p chl-interp -p cambra-lsp -p cambra-guide-check -q --no-fail-fast --profile no-assertions; }
# The formal model (`formal/`): building it is what elaborates every theorem,
# evaluates every `#guard`, and checks every headline result's axiom list
# (`CclFormal/Axioms.lean`) in the Lean development, and the differential tests
# then diff the model's verdicts against the solver's. Those tests skip
# themselves when the oracle binary is absent, so without this gate nothing
# notices the model drifting from the solver — the same rot argument as
# `ci_clippy_oracle`, and the drift is silent in both directions. A machine with
# no Lean toolchain skips, loudly; under CI a missing toolchain is a broken gate
# rather than a local convenience, so it fails instead.
ci_formal() {
  if ! command -v lake >/dev/null 2>&1; then
    if [[ -n "${CI:-}" ]]; then
      echo "ci_formal: no Lean toolchain (lake) under CI — this gate would be a no-op" >&2
      return 1
    fi
    echo "ci_formal: no Lean toolchain (lake) — formal model not checked" >&2
    return 0
  fi
  (cd formal && lake build) || return 1
  # This gate is the differential tests' only caller: their target is
  # `test = false` in Cargo.toml, so a bare `cargo test` skips it and `ci_test`
  # needs no Lean toolchain to run the suite. Naming the target explicitly, with the
  # `test-helpers` feature it requires, is what still builds and runs it.
  #
  # `--nocapture` so each oracle's case count reaches the log. Without it a run
  # that compared nothing is indistinguishable from one that compared
  # everything: the test line reports neither.
  cargo test -q --features test-helpers --test differential_oracle -- --nocapture
}
# The editor grammars (`editors/`) against the lexer: `dump_tokens` prints the
# lexer's highlight spans over every `.cambra` file under `tests/` and
# `editors/`, and one checker per editor requires each span to carry its class's
# scope or group from `editors/highlight-classes.json` (`editors/README.md`,
# "Editor highlight check"). The inspector's source pane is the third editor: it
# runs the VS Code grammar in the page, and `web/scripts/check-highlight.ts`
# checks the class it gives each span. The same harness checks each editor's
# indentation against `editors/indent-cases.json` (`editors/README.md`,
# "Indentation tests"), and runs the language server through Neovim's client
# (`editors/README.md`, "Language server checks"). Each checker needs its
# editor's toolchain: Node for VS Code and the inspector, Neovim for Neovim. A
# machine without one skips that editor's checkers, loudly; under CI a missing
# toolchain fails, for the reason `ci_formal` gives. The VS Code client check downloads VS Code, so
# it is `ci_vscode`, which CI's `editors` job runs and the local gate does not.
ci_editors() {
  local missing=""
  command -v node >/dev/null 2>&1 && command -v npm >/dev/null 2>&1 || missing="${missing} node"
  command -v nvim >/dev/null 2>&1 || missing="${missing} nvim"
  if [[ -n "${missing}" && -n "${CI:-}" ]]; then
    echo "ci_editors: missing${missing} under CI — this gate would not check every grammar" >&2
    return 1
  fi
  (
    tmp="$(mktemp -d)"
    trap 'rm -rf "${tmp}"' EXIT
    # `|| exit 1` per command: `ci_all` calls this gate on the left of a `||`,
    # which disables errexit for this subshell too.
    find tests editors stdlib -name '*.cambra' | LC_ALL=C sort >"${tmp}/corpus" || exit 1
    mapfile -t corpus <"${tmp}/corpus"
    if [[ "${#corpus[@]}" -eq 0 ]]; then
      echo "ci_editors: no .cambra file under tests/, editors/ or stdlib/ — nothing to check" >&2
      exit 1
    fi
    cargo run -q -p chl-parser --example dump_tokens -- "${corpus[@]}" >"${tmp}/spans.jsonl" || exit 1
    failed=0
    if [[ "${missing}" == *node* ]]; then
      echo "ci_editors: node/npm not found — VS Code grammar and indentation, and the inspector's highlighting, not checked" >&2
    else
      # Installs only what is missing, like `ci_web_tests`; the lockfile pins the tree.
      [[ -d editors/vscode/node_modules ]] ||
        (cd editors/vscode && npm ci --prefer-offline --no-audit) || exit 1
      node editors/vscode/test/check-grammar.mjs "${tmp}/spans.jsonl" \
        editors/highlight-classes.json || failed=1
      node editors/vscode/test/check-indent.mjs editors/indent-cases.json || failed=1
      [[ -d web/node_modules ]] ||
        (cd web && npm ci --prefer-offline --no-audit) || exit 1
      # `--root web`, so Vite resolves the script's packages from
      # `web/node_modules`; the dump's paths still resolve against the checkout.
      web/node_modules/.bin/vite-node --root web web/scripts/check-highlight.ts \
        "${tmp}/spans.jsonl" || failed=1
    fi
    if [[ "${missing}" == *nvim* ]]; then
      echo "ci_editors: nvim not found — Vim syntax file and indentation not checked" >&2
    else
      nvim --headless -u NONE -i NONE -n --cmd 'set rtp^=editors/nvim' \
        -l editors/nvim/test/check_syntax.lua "${tmp}/spans.jsonl" \
        editors/highlight-classes.json || failed=1
      nvim --headless -u NONE -i NONE -n --cmd 'set rtp^=editors/nvim' \
        -l editors/nvim/test/check_indent.lua editors/indent-cases.json || failed=1
      cargo build -q --bin cambra || exit 1
      # `CARGO_TARGET_DIR` can move the target directory out of the checkout.
      target="$(realpath "${CARGO_TARGET_DIR:-target}")" || exit 1
      nvim --headless -u NONE -i NONE -n --cmd 'set rtp^=editors/nvim' \
        -l editors/nvim/test/check_lsp.lua "${target}/debug/cambra" || failed=1
    fi
    exit "${failed}"
  )
}
# The language server through VS Code's client and the extension in
# `editors/vscode/` (`editors/README.md`, "Language server checks"). CI's
# `editors` job runs it; the local full gate does not, because the first run
# downloads VS Code, about 1 GB unpacked, into `editors/vscode/.vscode-test/`.
# The VS Code version is pinned, so the result changes only with a commit.
ci_vscode() {
  if ! command -v node >/dev/null 2>&1 || ! command -v npm >/dev/null 2>&1; then
    echo "ci_vscode: node/npm not found — the VS Code client check needs them" >&2
    return 1
  fi
  (cd editors/vscode && npm ci --prefer-offline --no-audit --no-fund) || return 1
  cargo build -q --bin cambra || return 1
  local target
  target="$(realpath "${CARGO_TARGET_DIR:-target}")" || return 1
  CAMBRA_VSCODE_VERSION="${CAMBRA_VSCODE_VERSION:-1.142.0}" \
    node editors/vscode/test/lsp/run.mjs "${target}/debug/cambra"
}
# Private items included: rustdoc resolves a doc link only in the items it
# documents, so without them a broken link in a private item's doc goes unseen.
ci_doc() {
  RUSTDOCFLAGS="-A warnings -D rustdoc::broken_intra_doc_links" \
    cargo doc -p cambra -p chl-int -p chl-parser -p chl-interp -p cambra-lsp -p cambra-guide-check --no-deps \
    --document-private-items
}
# The frontend's correctness checks: typecheck and vitest. `ci_web` and
# `ci_fast` both call this, so the fast tier's web coverage is a subset of the
# full gate's rather than a second list that drifts from it. Vitest's setup
# dumps every gallery program through `cargo test` (`web/src/__fixtures__/dumps.ts`);
# `CAMBRA_SNAPSHOT_PROFILE` names the profile to reuse. Requires npm; skipped
# (not failed) when npm is absent so the Rust-only local path still works.
ci_web_tests() {
  if ! command -v npm > /dev/null 2>&1; then
    echo "ci_web_tests: npm not found; skipping web frontend checks" >&2
    return 0
  fi
  (
    # Every step is `|| exit 1` rather than relying on `set -e`: both callers
    # invoke this on the left of a `||`, which disables errexit for the whole
    # dynamic extent — including this subshell. Without the explicit exits a
    # failing `npm run typecheck` would fall through to the test run and the
    # subshell would report that run's status instead.
    cd web || exit 1
    # Installs only what is missing, where `ci_web` runs `npm ci`: this gate
    # runs on every inner-loop iteration, and `npm ci` deletes and reinstalls
    # the whole tree each time.
    [[ -d node_modules ]] || npm install --prefer-offline --no-audit || exit 1
    npm run typecheck || exit 1
    npm run test || exit 1
  )
}
# The web frontend: `ci_web_tests` over a lockfile-exact install, plus a
# freshness check on the committed single-file bundle (R7 — `dist/index.html`
# is `include_str!`'d so `cargo build` needs no Node). Requires npm; skipped
# (not failed) when npm is absent so the Rust-only local path still works.
ci_web() {
  if ! command -v npm > /dev/null 2>&1; then
    echo "ci_web: npm not found; skipping web frontend checks" >&2
    return 0
  fi
  # The lockfile's exact tree, which `ci_web_tests` does not install on its own.
  ( cd web && npm ci ) || return 1
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_web_tests || return 1
  (
    cd web || exit 1
    # Rebuild the bundle and fail if it drifted from the committed copy.
    # Deliberately a file comparison against the pre-build copy, not
    # `git diff`: in a colocated jj repo git HEAD can sit below the working
    # copy, which turns a git-based check into a false failure — and the raw
    # diff of the single-line minified bundle is unreadable anyway.
    vendored="$(mktemp)"
    trap 'rm -f "${vendored}"' EXIT
    cp dist/index.html "${vendored}" || exit 1
    npm run build || exit 1
    if ! cmp -s "${vendored}" dist/index.html; then
      vendored_size="$(wc -c < "${vendored}")"
      built_size="$(wc -c < dist/index.html)"
      echo "ci_web FAILED: vendored dist/index.html differs from a fresh build" >&2
      echo "  sizes: vendored ${vendored_size} bytes vs built ${built_size} bytes" >&2
      echo "  re-vendor via: (cd web && npm run build), then commit dist/index.html" >&2
      echo "  (the bundle also embeds editors/vscode/syntaxes/cambra.tmLanguage.json and editors/highlight-classes.json)" >&2
      exit 1
    fi
  )
}
# Installed npm packages and the VS Code `ci_vscode` downloads are not the
# repository's scripts.
ci_shellcheck() {
  find . -name '*.sh' -not -path './.git/*' -not -path '*/node_modules/*' \
    -not -path '*/.vscode-test/*' -exec shellcheck -a -o all {} +
}
# Validate intra-repo doc references so they can't silently rot: Markdown
# links/anchors (doc -> doc) and `<name>.md` citations in Rust comments
# (code -> doc). Stdlib Python only; no Rust toolchain needed. Unit tests for
# the checker run first so a checker bug can't mask real breakage.
# `|| return 1` per command, not bare `set -e`: `ci_all` calls each gate on the
# left of a `||` to collect the failing gate's name, and that disables errexit
# for the whole dynamic extent — including this function. Without it a failing
# checker unit test would fall through to the check below and the function would
# report the *check's* status, defeating the very ordering this gate relies on.
# (`return`, not `exit`: this body is not a subshell, so `exit` would tear down
# the whole run instead of recording one failed gate.)
ci_doc_refs() {
  python3 .github/scripts/doc-refs/test_check_doc_refs.py || return 1
  python3 .github/scripts/doc-refs/check_doc_refs.py || return 1
}

# Gate against an item inserted into another item's doc block, which leaves the
# displaced item undocumented and the new one wearing a doc that describes
# something else. Reads the diff of each commit on the branch rather than the
# working tree, because the defect is a property of how the text arrived.
# Same ordering rule as `ci_doc_refs`: checker tests first, and `|| return 1` per
# command because `ci_all` disables errexit for this function's extent.
ci_doc_adoption() {
  python3 .github/scripts/test_doc_adoption.py || return 1
  local base="main"
  if git rev-parse --verify --quiet origin/main >/dev/null; then base="origin/main"; fi
  # Under `jj` the git HEAD sits at the working copy's parent, so `base..HEAD`
  # would silently check nothing. Ask jj for the tip only in the checkout jj is
  # rooted at: `@` names that one workspace's working copy, and a linked git
  # worktree is not a workspace of its own, so from a worktree under the jj root
  # `@` is the root checkout's commit and the gate reads a branch this run never
  # touched. `-ef` compares the directories, because either path can be spelled
  # through a symlink.
  local tip="HEAD"
  local jj_root git_root
  git_root="$(git rev-parse --show-toplevel)"
  if command -v jj >/dev/null 2>&1 && jj_root="$(jj root 2>/dev/null)" &&
    [[ "${jj_root}" -ef "${git_root}" ]]; then
    tip="$(jj log -r @ --no-graph -T 'commit_id')"
  fi
  python3 .github/scripts/doc-adoption.py "${base}" "${tip}" || return 1
}

# Gate the interpreter's no-back-channel invariant: operators exchange tiles
# through `get`, never through shared mutable state (`src/interpreter/CLAUDE.md`).
# Same ordering rule as `ci_doc_refs`: checker tests first, and `|| return 1` per
# command because `ci_all` disables errexit for this function's extent.
ci_shared_state() {
  python3 .github/scripts/shared-state/test_check_shared_state.py || return 1
  python3 .github/scripts/shared-state/check_shared_state.py || return 1
}

# Peak RSS of the ordinary release compiler is independent of the test build's
# assertions and parallel test load. The release Clippy pass lints the driver.
ci_compiler_scaling() {
  if ! python3 tools/compiler-scaling/run.py --check-platform; then
    if [[ -n "${CI:-}" ]]; then
      echo "ci_compiler_scaling: unsupported measurement platform under CI" >&2
      return 1
    fi
    echo "ci_compiler_scaling: compiler scaling not checked on this platform" >&2
    return 0
  fi
  python3 -m unittest discover -s tools/compiler-scaling -p 'test_*.py' || return 1
  cargo build --release --features compiler-scaling --example compiler-scaling || return 1
  local target="${CARGO_TARGET_DIR:-target}"
  python3 tools/compiler-scaling/run.py --binary "${target}/release/examples/compiler-scaling" \
    --output "${target}/compiler-scaling.tsv"
}

# The guide (`guide/`) through the build its pages load: the compiler as WebAssembly, under
# Node, over every chapter, then the site's typecheck, tests and build. `cargo test guide`
# plays the same chapters natively and is part of `ci_test`. Not part of `ci_all`: the
# WebAssembly build is a second release build of the compiler. Skips loudly with no `node` or
# no wasm32 target; fails instead under CI.
ci_guide() {
  local missing=""
  command -v node >/dev/null 2>&1 && command -v npm >/dev/null 2>&1 || missing="${missing} node"
  local installed
  installed="$(rustup target list --installed 2>/dev/null)" || installed=""
  grep -qx wasm32-unknown-unknown <<<"${installed}" || missing="${missing} wasm32-unknown-unknown"
  if [[ -n "${missing}" ]]; then
    if [[ -n "${CI:-}" ]]; then
      echo "ci_guide: missing${missing} under CI" >&2
      return 1
    fi
    echo "ci_guide: missing${missing} — the guide's WebAssembly build not checked" >&2
    return 0
  fi
  # The site's packages come first: they hold Z3 for WebAssembly, which the build copies beside
  # the module and the Node test loads.
  (
    cd guide/site || exit 1
    [[ -d node_modules/z3-solver ]] || npm ci --prefer-offline --no-audit
  ) || return 1
  guide/wasm/build.sh || return 1
  node guide/wasm/test.mjs || return 1
  (
    cd guide/site || exit 1
    npm run typecheck || exit 1
    npm test || exit 1
    npm run build || exit 1
  )
}

# Fast inner-loop gate for local iteration: format, lint (debug, lib+bins only),
# the frontend's typecheck and tests, and the Rust suite. Skips the phases whose
# cost is compile-bound and rarely relevant mid-iteration — the release clippy
# pass (~2x the debug one; only catches `cfg(debug_assertions)`-gated
# breakage), the doc build, shellcheck, and the doc-ref check — and drops
# clippy's `--all-targets` (see `ci_clippy`: it doubles the debug clippy time to
# check test targets `cargo test` then rebuilds anyway). Roughly a third of a
# full `./ci.sh` after a one-file edit. Run the full `./ci.sh` before pushing —
# CI gates on everything, and the release clippy pass in particular fails there
# if skipped locally. `--fix` still applies.
#
# The web half is `ci_web_tests` rather than `ci_web`: the bundle-freshness
# check rewrites `dist/index.html` in place, and in a colocated jj repo the
# working copy is a commit, so a gate that runs on every edit would snapshot
# rebuilt bundles into whatever commit is checked out.
ci_fast() {
  local failed=0
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_fmt || failed=1
  # Lib+bins only (no --all-targets) — see the comment on `ci_clippy`.
  # shellcheck disable=SC2310
  { cargo clippy -p cambra -p chl-int -p chl-parser -p chl-interp -p cambra-lsp -p cambra-guide-check -- -D warnings; } || failed=1
  # shellcheck disable=SC2310
  ci_test || failed=1
  # After `ci_test`: the frontend's tests dump the gallery programs through the
  # suite's build (`web/src/__fixtures__/dumps.ts`), which is then in place.
  # shellcheck disable=SC2310
  ci_web_tests || failed=1
  exit "${failed}"
}

ci_all() {
  # Names of failed gates, so the last lines of a long run say WHAT failed.
  local failed=""
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_shellcheck || failed="${failed} shellcheck"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_doc_refs || failed="${failed} doc_refs"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_doc_adoption || failed="${failed} doc_adoption"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_shared_state || failed="${failed} shared_state"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_fmt || failed="${failed} fmt"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_clippy || failed="${failed} clippy"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_clippy_release || failed="${failed} clippy_release"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_clippy_oracle || failed="${failed} clippy_oracle"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_clippy_wasm || failed="${failed} clippy_wasm"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_doc || failed="${failed} doc"
  # Before `ci_test`, so the oracle binary exists by the time the suite runs:
  # the differential tests skip themselves without it, and a skip in the middle
  # of the gate is the failure mode this step exists to remove.
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_formal || failed="${failed} formal"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_test || failed="${failed} test"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_test_no_assertions || failed="${failed} test_no_assertions"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_compiler_scaling || failed="${failed} compiler_scaling"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_web || failed="${failed} web"
  # shellcheck disable=SC2310
  # intentional: || captures failure without exiting
  ci_editors || failed="${failed} editors"
  if [[ -n "${failed}" ]]; then
    echo "ci.sh FAILED:${failed}" >&2
    exit 1
  fi
  echo "ci.sh: all gates passed"
}

fix=0
cmd="all"
for arg in "$@"; do
  case "${arg}" in
  --fix) fix=1 ;;
  *) cmd="${arg}" ;;
  esac
done
"ci_${cmd}"
