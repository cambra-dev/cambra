#!/usr/bin/env bash
# Build the Cambra WebAssembly module and put it, with its host files, where the guide site
# serves them: `guide/site/public/cambra/`. `guide/wasm/README.md` describes the pieces.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
out="${1:-${root}/guide/site/public/cambra}"
target_dir="${CARGO_TARGET_DIR:-${root}/target}/wasm"

installed="$(rustup target list --installed)"
if ! grep -qx wasm32-unknown-unknown <<<"${installed}"; then
  echo "error: the wasm32-unknown-unknown target is not installed (rustup target add wasm32-unknown-unknown)" >&2
  exit 1
fi

# The compiler's passes recurse over the program's tree. A WebAssembly module's stack is a fixed
# region of its memory and `stacker` cannot grow it, so the link reserves 64 MB, against the 1 MB
# default.
RUSTFLAGS="${RUSTFLAGS:-} -C link-arg=-zstack-size=67108864" CARGO_TARGET_DIR="${target_dir}" \
  cargo rustc --manifest-path "${root}/Cargo.toml" -p cambra --lib --profile wasm \
  --target wasm32-unknown-unknown --crate-type cdylib

# The guide's checker with the compiler, for `test.mjs`. It stays in the target directory: no
# page loads it.
RUSTFLAGS="${RUSTFLAGS:-} -C link-arg=-zstack-size=67108864" CARGO_TARGET_DIR="${target_dir}" \
  cargo rustc --manifest-path "${root}/Cargo.toml" -p cambra-guide-check --lib --profile wasm \
  --target wasm32-unknown-unknown --crate-type cdylib

mkdir -p "${out}"
cp "${target_dir}/wasm32-unknown-unknown/wasm/cambra.wasm" "${out}/cambra.wasm"
cp "${root}/guide/wasm/cambra.mjs" "${root}/guide/wasm/cambra-worker.js" \
  "${root}/guide/wasm/cambra-host.js" "${root}/guide/wasm/solver-answers.json" "${out}/"

# Z3 for the browser, from the site's `z3-solver` package. The worker loads it when a compile
# first raises a query with no recorded answer.
z3="${root}/guide/site/node_modules/z3-solver/build"
if [[ -f "${z3}/z3-built.wasm" ]]; then
  mkdir -p "${out}/z3"
  cp "${root}/guide/wasm/z3.mjs" "${out}/"
  cp "${z3}/z3-built.js" "${z3}/z3-built.wasm" "${out}/z3/"
else
  echo "error: ${z3} is missing (run npm ci in guide/site)" >&2
  exit 1
fi

bytes="$(wc -c <"${out}/cambra.wasm")"
echo "built ${out}/cambra.wasm (${bytes// /} bytes)"
