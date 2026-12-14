# Compiler scaling

The compiler scaling suite measures compilation cost while varying program size, shape and use of
compiler features. Each workload runs in a fresh, bounded process. Measurements stop at the
requested compilation phase rather than executing the program.

## CI guard

`./ci.sh compiler_scaling` builds the developer-only driver against the ordinary release compiler and
runs the cases named in [budgets.tsv](budgets.tsv). A compiler diagnostic, failed process,
missing measurement, safety cap or peak RSS above its budget fails the guard.
CPU and elapsed time are recorded but are not budgeted: hosted runners vary in core speed.
The guard runs after release Clippy in the same CI job, which lints the driver and retains the
measurement TSV as a workflow artifact. The guard does not run in `./ci.sh fast`.

The absolute RSS budgets include headroom for the compiler's current scaling limits. Tighten a
budget when a compiler improvement changes the measured ceiling. Do not raise a budget to absorb
an unexplained regression. Every case's peak RSS includes Z3, which is linked into the compiler
(`src/ccl/infer/solver/smt.rs`) and adds about 33 MiB on CI's runner from a process's first
refinement-entailment query. The guard allows at least 120 seconds per case to contain a hung
compiler without imposing a performance limit tied to runner speed. It stops after a timeout or
process-group memory cap. Exploratory workloads have shorter per-case timeouts; their
non-successful results remain visible.

The runner reads the child's peak RSS and user plus system CPU time from the OS with
`wait4`. Linux reports maximum RSS in KiB and macOS in bytes; both measurements are converted to MiB.
The runner also samples simultaneous RSS of the compiler's process group using `ps` and kills
the group at a time or memory cap. The group cap is a sampled
safety ceiling, not a substitute for the OS high-water mark. When optional measurement wrappers
are used, the recorded resource usage includes them. Linux and macOS with Python 3.9 or later, `ps` and
the compiler's standard build dependencies are supported. `ci.sh` skips this gate on unsupported
local platforms and fails if prerequisites are absent in CI. Hardware counters and CPU affinity
are Linux-only options.

## Run and compare

```sh
cargo build --release --features compiler-scaling --example compiler-scaling
python3 tools/compiler-scaling/run.py --list --tier all
python3 tools/compiler-scaling/run.py --binary target/release/examples/compiler-scaling \
  --tier core --repeats 2 --output baseline.tsv
# Select one axis or one specific case from the core/extended/guard tier.
python3 tools/compiler-scaling/run.py --binary target/release/examples/compiler-scaling \
  --tier all --axis collection_depth --output collection.tsv
```

The `core` tier screens the matrix at moderate sizes. The `extended` tier adds larger points and
the interaction of collection nesting with read fan-out. `--tier all` selects both. The default
`guard` selects the budgeted subset. `--strict` makes any unsuccessful exploratory case fail the
command. `--data-dir PATH` retains generated source files and subprocess logs; otherwise they live
in a temporary directory. TSV rows identify the revision, platform, architecture, case, axis,
variant, size, phase, trial, status and measurements. Non-successful cases are not reported as zero-cost successes.

For a comparison, build the two revisions in separate release build directories and invoke the
same runner and generator on both executables. Use `--revision SHA` to record each executable's
commit ID in its result file. CI reads the revision from `GITHUB_SHA`.
Use the same machine and core for both measurements. `--cpu N` pins the child to a Linux CPU, and
`--perf-event instructions:u` records retired user-mode instructions when the hardware and perf
permissions support it. Some hybrid systems name the event differently. User-mode instructions
are less sensitive to frequency and concurrent load than elapsed time.

```sh
python3 tools/compiler-scaling/compare.py baseline.tsv candidate.tsv
python3 tools/compiler-scaling/compare.py baseline.tsv candidate.tsv --max-rss-ratio 1.10
```

The comparison reports per-case medians of each measured metric. It fails when a previously
successful case fails, a baseline case is omitted or an explicitly requested measured ratio
limit is exceeded. It does not infer
improvements from diagnostics. Keep the per-case rows; one aggregate score cannot distinguish
regressions in binder width, nesting or post-inference passes.

## Workload dimensions

- Independent and dependent statement count, with a separate exported-module interface check.
- Collection nesting depth, read fan-out at fixed depth, and selected depth/fan-out combinations.
- Generic and annotated call graph depth, call fan-out, and instantiation count with equal or
  distinct argument type shapes.
- Function binder arity and product type width.
- Bounded dependent-family depth, higher-order call depth and fan-out with pure and transactional
  callbacks, and direct transaction controls.
- Generic raise propagation, nested filtering, refinement conjunction width, branch width,
  join width and module topology.
- Four programs from the compiler's gallery: generator pipeline, join and group-by, polymorphism,
  and filtered rollup.

The pre-inference, inference, inline and planning phase cuts separate costs across the compiler
pipeline. Interface cases use the standard module-check command. Source generation lives in
[cases.py](cases.py); the driver counts main expression nodes without traversing types held by
expressions, so that count must not be treated as the total number of compiler nodes.
