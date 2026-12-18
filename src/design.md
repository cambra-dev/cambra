# Source Layout & Design Docs

An index of the `src/` tree and where each module's design notes live. For the
language overview, CHL/CCL split, and the end-to-end execution pipeline, see
[docs/design.md](/docs/design.md).

## Crate structure (`src/`)

| Path | Role | Design docs |
| --- | --- | --- |
| `ccl/` | Cambra Core Language: lowering (CHL AST → CCL), type inference, the optimization/compilation passes, and the typed AST programs lower into. | [design/](ccl/design/README.md) — IR, type inference, lowering, mutability, optimization; [CLAUDE.md](ccl/CLAUDE.md) |
| `int.rs` | Re-exports `chl-int`'s `Int`, with its machine-integer helpers. Below both `ccl/` and `interpreter/`, as constants and columns both hold it. | [design-operators.md](interpreter/design-operators.md), "`Int` columns" |
| `inspector_model/` | The read-only model the program inspector serves: the payload, the span and name-binder indices, the per-pane node tables, and the pane-pair links. | [design.md](inspector_model/design.md) |
| `interpreter/` | Dataflow runtime: the tile producer/consumer operators, tilings, the scheduler, and data sources/sinks. | [design-operators.md](interpreter/design-operators.md), [design-http-server.md](interpreter/design-http-server.md), [CLAUDE.md](interpreter/CLAUDE.md) |
| `pretty_graph.rs`, `pretty_tree.rs` | Human-readable rendering of the operator graph and AST trees (debug / inspector output). | — |
| `scalar_ops.rs` | The scalar semantics of the binary operators, as a column kernel. Below both `ccl/` and `interpreter/` so the run-time operator and planning's constant fold run one implementation. | — |
| `embed.rs` | Compiling and running a program inside a host: files, `stdin()` lines and HTTP requests are passed in, and what the program prints and replies is passed back. The WebAssembly exports and the guide's test call it. | [guide/wasm/README.md](../guide/wasm/README.md) |
| `wasm_api.rs` | The WebAssembly build's exports and imports: JSON calls over `embed`, and the solver and clock the host supplies. Built only for `wasm32`. | [guide/wasm/README.md](../guide/wasm/README.md) |
| `util.rs` | Cross-cutting helpers. | — |
| `main.rs`, `lib.rs` | CLI entry point and crate root (module declarations). | — |

## Other workspace crates

The parser is its own crate, so a consumer can depend on the CHL front end without the
compiler and runtime behind it. `cambra` re-exports it, so `cambra::chl_parser` names
it. The differential interpreter depends on the parser and not on `cambra`, so that it states
what a program means without consulting the compiler it is compared against.
`chl-int` holds `Int` apart from `cambra` because the lexer and the AST hold `Int` values, and the
parser does not depend on `cambra`.

| Path | Role | Design docs |
| --- | --- | --- |
| `chl-parser/` | Parser for the Cambra High-level Language: lexer, grammar, AST, and error recovery. | [design-chl-parser.md](../chl-parser/design-chl-parser.md) |
| `chl-interp/` | Differential interpreter for CHL: what `tests/it/differential_interp.rs` and `tests/it/generated_pairs.rs` compare the compiler against. | — |
| `chl-int/` | `Int`, CHL's integer of any size: an `i64` inline, a shared big integer outside `i64`. | [design-operators.md](interpreter/design-operators.md), "`Int` columns" |

## Operational semantics

The runtime's formal model lives under
[docs/operational-semantics/](/docs/operational-semantics/):
[summary.md](/docs/operational-semantics/summary.md) (overview),
[semantics.md](/docs/operational-semantics/semantics.md) (formal definitions),
[example.md](/docs/operational-semantics/example.md) (worked example),
[lowering.md](/docs/operational-semantics/lowering.md), and
[deprecation.md](/docs/operational-semantics/deprecation.md).

## Pass pipeline

[Program Execution Pipeline](../docs/design.md#program-execution-pipeline) owns the phase order
and implementation map. [The CCL document index](ccl/design/README.md#the-documents) locates
the representation, pass and cross-cutting contracts.
