# 9. What comes next

**Replaces:** the platform under the backend. The autoscaler, the cluster, the generated clients
between services, and the hosting setup that holds them together.

The chapters so far cover what runs today: one program, in one process, with its state in memory.
This chapter covers what is not on the main branch yet. Nothing in it runs here, and it has no
editors.

The goal behind all of it is software that is easy to write, fast, and correct, each by a much
wider margin than a conventional stack allows. A conventional stack makes you trade these against
each other: the fast design is the hard one to get right, and the correct one costs round trips
and locks. Cambra's position is that the trade comes from splitting a backend across systems that
cannot see each other. One compiler that sees the whole program can check it, plan it and place
it, and the items below are what that makes possible.

## Durable state

A cell lives in memory today, and a restart starts every cell from its initial value. The design
persists what a run observed, so a program that crashes resumes as if it had paused: outputs sent
before and after the crash belong to one computation
([durability.md](../docs/durability.md)). The program does not change. A `Cell` is durable
because the runtime makes it so, and no code writes to a store.

As of 2026-12-17, durability is implemented and in review, and is not on the main branch. The
design is [durability.md](../docs/durability.md). The implementation is a stack of pull requests
that starts at [#1123](https://github.com/cambra-dev/cambra/pull/1123).
[#1159](https://github.com/cambra-dev/cambra/pull/1159) adds the command line's `--durable FILE`,
which starts a run that persists to a file or resumes the run the file holds.

The next three items depend on this one.

## Scale to zero

A program whose state is durable does not need a running process between inputs. The runtime can
stop it when its sources go quiet and start it when the next request arrives, and the program
cannot observe the difference. You would pay for a service by the work it does, with no cold
cache to warm and no connection pool to rebuild, because the state it resumes from is its own.

## Scale-out across machines

A program runs in one process today. The intended runtime spreads one program over many machines
without a change to its source: the loops, queries and transactions stay as written, and the
runtime decides where each part runs.

The transaction model was chosen with this in mind. A function's type lists the cells it can
write ([chapter 6](06-capabilities.md)), so the compiler knows every write a transaction could
perform before it starts. A distributed commit can then be decided from local knowledge, where a
conventional database needs a two-phase handshake
([Concurrency and distribution](../src/ccl/design/mutability.md#concurrency-and-distribution)).
Serializable stays the only isolation level.

## Federation

Modules give boundaries inside one program ([chapter 8](08-modules.md)). Federation extends the
same boundary to separate programs, owned and deployed by different teams or companies. One
program imports another's interface, which is the text `cambra check` prints, and calls it as it
calls a module. The compiler checks the call against that interface: its types, its refinements
and its capabilities. An interface change that breaks a caller is a compile error for the caller,
found before either side deploys.

The syntax and the protocol are not designed yet. The requirement is that a call between programs
keeps what a call between modules has, and a generated client loses.

## Hosting

Running a Cambra program in production today means running the `cambra` executable yourself. The
plan is a hosted service that takes a program and runs it: durable, scaled to its load, reloaded
on each deploy ([chapter 7](07-reload.md)), with branches for trying a change against live state.
A program contains its own database, queue and cache, so there is no other infrastructure to
provision alongside it.

## Python and native interop

Most backend teams have code they want to keep. Some of it is Python: libraries, models,
existing services. Some of it is native code, such as a Rust crate that parses a format,
compresses data or runs a numeric kernel. The plan is to call both from a Cambra program without
a service in between. Cambra's syntax is close to Python's on purpose, and the runtime is
written in Rust, so a Rust function can run in the same process as the operators around it.

A foreign call is code the compiler cannot see into, so it would cause `AffectWorld` like any
other output ([chapter 6](06-capabilities.md)). A function that must stay pure or transactional
could then not reach it by accident. How values cross the boundary, where Python runs, and how a
native function declares that it is pure are open.

## Indexes and incremental views

A query today computes its answer from the collections it reads. Chapter 4 shows the decided
design for a view the runtime maintains
([Where this is heading](04-serving.md#where-this-is-heading)): a function marked `@Materialize`
is kept current incrementally, by the transaction that changes what it reads.

An index is the same mechanism. A lookup by a field that is not the key is a view from that field
to the rows, and the runtime maintains it as rows change. The planner can then choose it for any
query that filters or joins on that field, as a database's planner does, and the query's source
does not change. The maintenance reuses DBSP, a published algorithm that turns a query into one
that computes the change in its answer from the change in its inputs
([Budiu et al., 2023](https://arxiv.org/abs/2203.16684);
[Views](../src/ccl/design/mutability.md#views)).

Because the view is updated inside the writing transaction, a read never sees an index or a
cached aggregate that lags the data. That is the difference from a cache or a search index kept
beside a database.

## How to follow along

The [specification](../docs/chl-spec.md) marks each feature with its status, and its unmarked
text is what the compiler implements. A feature moves into the earlier chapters of this guide
when a program using it runs.

Back to the [index](README.md).
