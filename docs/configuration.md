# Program configuration

> **Status: [Sketched].** A proposed design; nothing here is implemented. [Open
> questions](#open-questions) lists what it leaves undecided, [Out of scope](#out-of-scope) what a
> later security design decides, and [What can go wrong](#what-can-go-wrong) the failure modes other
> configuration and secret systems document.

Configuration reaches a program through **keys** in the **config realm**, `config::Config`. The
config realm belongs to the program and to none of its versions. Every version on every branch reads
it, and only the control port writes it. A version reads a key at a type it declares, and the engine
refuses any install or write that would leave a running version with a value it cannot decode. A
**secret** is a value at a position that a key's type marks `Secret(T)`. No inspection surface shows
a secret: not the inspector, not the control port's replies, not outbound telemetry, not an error or
a log.

The config realm holds the values whose source of truth is outside the program's source, such as an
operator, a deploy pipeline or a secret store. A value that changes with the code is a constant in
the source.

Configuration is not an environment variable. An environment variable belongs to a process, and a
Cambra program is not a process: an engine runs programs, reloads them in place ([docs/design.md,
"What the architecture buys"](design.md#what-the-architecture-buys)), and runs several branches of
one program at once ([program-evolution.md, "The branch
table"](../src/ccl/design/program-evolution.md#the-branch-table)). A value read once per process has
no owner in that model. A key has one: the program's config realm.

---

## Vocabulary

- **Config realm**: `config::Config`, a realm ([mutability.md,
  "Realms"](../src/ccl/design/mutability.md#realms)) that holds the program's configuration.
  Program code reads it and never writes it.
- **Key**: a named cell of the config realm. A key holds one value or is absent.
- **Key name**: a string matching `[a-z][a-z0-9_]*`, such as `payments_key`. The control port, the
  CLI and every refusal name a key by its name.
- **Reader type**: the type `T` at which a version reads a key, given by `config::key(name, T)`.
- **Running version**: the current version of a branch in the branch table.
- **Decodes at**: a stored value decodes at a reader type when [the encoding
  rules](#optionality-and-encoding) produce a value of that type and the value satisfies the type's
  refinements.
- **Install check**: the check that refuses a version whose reads do not decode ([The install
  check](#the-install-check)).
- **Write check**: the check that refuses a control port write that a running version could not
  decode ([The write check](#the-write-check)).
- **Secret combinator**: `flat_map`, or a function written over it such as `map` or `map2`, which
  applies a function to the values inside secrets and returns its result as a `Secret`.
- **Verifier**: a function that compares a secret in constant time and reveals only the result
  ([Revealing a secret](#revealing-a-secret)).

## Reading configuration

A program names a key with `config::key` and reads it with `config::read`. `std::config` is in the
std root ([chl-spec.md, "9.16 The std root"](chl-spec.md#916-the-std-root)). The spelling below is a
sketch:

```python
import std::config

Payments = {base_url: String}
PaymentsKey = {api_key: String}

payments     = config::key("payments", Payments)
payments_key = config::key("payments_key", Secret(PaymentsKey))
timeout_ms   = config::key("payments_timeout_ms", Option(Int))

for c in charges:
    p = config::read(payments)                # a read-only transaction in config::Config
    t = config::read_or(timeout_ms, 500)
    with begin():
        …
```

- **A key is a name in the realm.** Any module may call `config::key` at its top level. Two modules
  that name the same key read the same value, as two modules calling one endpoint do.
- **A key is one cell.** The program declares one root cell of `config::Config` for each key name
  that its modules name. `config::key(name, 𝑇)` is `ref` of that cell, at type
  `Ref(𝑇, config::Config)`. Two calls that name one key return equal references.
- **One version reads a key at one type.** A reference is invariant in its content type
  ([chl-spec.md, "References to root cells"](chl-spec.md#references-to-root-cells)), so every
  `config::key` call that names one key gives the same `T`. Two calls with different types fail
  to compile, and the error names both calls. Field labels belong to the module that writes them
  ([chl-spec.md, "9.12 Field labels and tags belong to a
  module"](chl-spec.md#912-field-labels-and-tags-belong-to-a-module)). So `{base_url: String}`
  written in two modules is two types, and a second module that reads a key imports the reader
  type of the module that declares it.
- **The check runs on the assembled program.** A module checked on its own checks its own
  `config::key` calls against each other. Its interface lists the keys it reads, and a key name
  that is a `const` parameter stays unresolved there. The program assembled from its root declares
  one cell per key name, which checks the calls of every module and every run together, as route
  uniqueness is checked ([chl-spec.md, "9.14 Checking a module on its
  own"](chl-spec.md#914-checking-a-module-on-its-own)).
- **`config::key` is a special form,** as `ref` and `await_final` are. Its first argument, the
  key's name, is a constant expression ([chl-spec.md, "9.19 Constants"](chl-spec.md#919-constants))
  that matches `[a-z][a-z0-9_]*`. Its second argument is the reader type. The engine therefore knows
  every key a version reads, and the reader type of each read, when it compiles the version. The
  form has no function type, so it is not passed as a value.
- **A library run more than once with different configuration takes the key name as a constant.**
  The key name is a `const param`, or the library takes the `Ref` or the value as a `param`.
- **A read is a transaction in the config realm.** A transaction runs in one realm
  ([mutability.md, "Realms"](../src/ccl/design/mutability.md#realms)), so a transaction
  in the program's realm does not read a key. `config::read(k)` runs a read-only transaction in
  `config::Config` and returns the value as plain data. Code inside a transaction takes the value as
  a parameter. `read` is a function whose body is a block in value position ([chl-spec.md, "A
  block is also the value it computes"](chl-spec.md#a-block-is-also-the-value-it-computes)).
- **A configuration change never reruns a use.** A request handled before a change keeps the value
  it read. A transaction that read the old value can commit after the `config set` is acknowledged
  ([Open questions](#open-questions)).
- **Dataflow code reads `history(k)`**, a collection of the key's committed values keyed by commit
  position ([mutability.md, "history and
  await_final"](../src/ccl/design/mutability.md#history-and-await_final)). A program that joins
  configuration with its own data declares a deferred materialized view of the key in its own realm
  ([mutability.md, "Deferred materialized
  views"](../src/ccl/design/mutability.md#deferred-materialized-views)).

### Reading several keys

Keys read in one transaction of the config realm are one snapshot. `config::read` is a transaction
of one key, and the transaction of a `with begin(config::Config):` block reads several:

```python
cfg = with begin(config::Config):
    (payments=*payments, key=*payments_key)
```

Values that change together are separate keys. One `config set` writes them in one transaction, and
one transaction reads them. The snapshot covers the config realm only: the program's own transaction
commits in another realm, at another point.

### Program code never writes configuration

Program code puts no state into the config realm. Only a `with begin(config::Config):` block
supplies `Transaction(config::Config)`, so one check covers every write to a key: such a block
causes no `WriteCell`. Each of these is a compile error in program code:

- a write to a key
- a cell declared in `config::Config`
- `Ref::new` inside a transaction of `config::Config`
- a deferred materialized view declared with `@Materialize(realm=config::Config, …)`
- an in-transaction materialized view whose `requires` clause names `config::Config`, which would
  add its maintenance writes to every `config set` transaction

The config realm is shared by every branch ([Branches](#branches)), so state that one version puts
there would change what every branch reads. A deferred materialized view of a key in the program's
own realm is allowed ([Reading configuration](#reading-configuration)). A program that changes its
own settings at run time keeps them in cells of its own realm.

### The `std::config` interface

Every name is a placeholder ([Open questions](#open-questions)).

| Member | Type | Does |
| --- | --- | --- |
| `Config` | nominal type with a `std::txn::Realm` instance | The config realm |
| `key(name, T)` | special form; `name` a constant `String`, `T` a type | `Ref(T, Config)` to the cell of the key `name`, read at `T` |
| `read(k)` | `Ref(T, Config) => T` | `with begin(Config): *k` |
| `read_or(k, d)` | `{Ref(Option(T), Config), T} => T` | `read(k)`'s value, or `d` when it is `none` |
| `Secret(T)` | `pub abstract type Secret(T) = T`, covariant in `T` | Holds a value that only `reveal` unwraps |
| `secret(v)` | `T => Secret(T)` | `Secret::new(v)` |
| `s.flat_map(f)` | `{Secret(T), (T => Secret(U))} => Secret(U)` | `f(reveal(s))` |
| `reveal(s)` | `Secret(T) => T` | `Secret::extract(s)` |
| `s.map(f)` | `{Secret(T), (T => U)} => Secret(U)` | `s.flat_map(\x -> secret(f(x)))` |
| `s.map2(t, f)` | `{Secret(T), Secret(U), ({T, U} => V)} => Secret(V)` | `s.flat_map(\x -> t.map(\y -> f(x, y)))` |
| `sequence(xs)` | `List(Secret(T)) => Secret(List(T))` | A fold of `xs` over `map2` |
| `secret_eq(s, guess)` | `{Secret(T), T} => Bool requires Equatable(T, T)` | `reveal(s.map(\v -> constant_time_eq(v, guess)))` |
| `hmac_verify(key, msg, sig)` | `{Secret(String), String, String} => Bool` | `reveal(key.map(\k -> constant_time_eq(hmac_sha256(k, msg), sig)))` |

`Secret` is read-only, so a `Secret(T)` is a `Secret(U)` whenever `T` is a subtype of `U`. The
variance is computed from the constructor's parameter type, `T` ([chl-spec.md, "Declaring a
nominal type"](chl-spec.md#declaring-a-nominal-type)).

### Optionality and encoding

A key whose reader type is not an `Option` is required. A key read at `Option(X)` is optional, and
an absent key reads as `none`. A default is code: `read_or(k, d)` is `d` when `k` reads as `none`.

A value is written as JSON and decoded at the reader type:

- **`none` is an omission at a key or a record field**, and `null` everywhere else: a list element,
  a map value, a tuple slot, or inside a `some` tag.
- **`some(x)` is written as `x`'s own encoding**, unless `x`'s type is itself an `Option`. Then it
  is tagged, `{"some": …}`. Every value has one encoding, and `Option(Option(X))` reads `none` as
  not configured and `some(none)` as explicitly off.
- **A field the reader type does not name is ignored.** A version on another branch reads a value
  that holds a field it does not know.
- **A refinement is checked at decoding.** A value that fails `{Int where _ > 0}` does not decode at
  it.
- **A reader type is built from decodable types.** These are `Int`, `UInt`, `Bool` and `String`;
  records, tuples and `List`; `Map` and `Set` whose keys are `String`; `Option` and `Secret`; and
  refinements of these. `config::key` at any other type is a compile error that names the position.
  A nominal reader type waits on [the encoding of other types](#open-questions).
- **A reader type requires no transaction.** A reader type mentions no version-indexed type
  ([mutability.md, "Types that require a
  transaction"](../src/ccl/design/mutability.md#types-that-require-a-transaction)), so no
  refinement in it reads a cell. `config::key` at `UserKey`, `List(UserKey)` or
  `Map(UserKey, Int)` is a compile error. Whether a stored value decodes therefore depends on the
  value alone, and no commit in the program's realm changes it. A program that needs a `UserKey`
  reads the key at `Int` and checks membership inside its own transaction.
- **Each position marked `Secret(X)` decodes at `X` and is wrapped.** `{base_url: String, key:
  Secret(String)}` is a reader type with one secret position. An optional secret is
  `Option(Secret(X))` rather than `Secret(Option(X))`: whether a secret is configured is not secret,
  and code branches on it without `reveal`. `Option` requires no `Equatable` instance of its
  argument ([chl-spec.md, "Constructors state what they
  build"](chl-spec.md#constructors-state-what-they-build)), so `Option(Secret(X))` is well formed.

A refusal names the key and the field, and omits the value at every secret position.

## Compatibility

The install check and the write check keep every running version's reads decodable. A version
installs only when the values it requires decode at its reader types, and no write leaves a running
version with a value it cannot decode. Code and configuration therefore change separately, in either
order.

### The install check

Starting a program, reloading a branch, and creating a branch by branch-and-reload each install a
version. The install is refused when a key the version reads does not decode at the version's reader
type. An absent key does not decode at a required reader type. A refused request changes nothing,
as a refused reload does today.

The control port services the config verbs and every verb that installs a version one at a time,
so no config write commits between an install check and the install it admits. The main loop
services control requests one at a time today (`src/control_port.rs`).

The check reads the stored values, so it covers a key the version reads for the first time. A value
set before the code that reads it is checked when that code installs.

### The write check

- **`config set` writes one or more keys in one transaction of the config realm**, and the control
  port acknowledges it when the transaction commits. It is refused when a value does not decode at
  the reader type of every running version that reads the key, on every branch.
- **`config set` accepts any value for a key that no running version reads.** A value can be set
  before the version that reads it installs, and the install check checks it then.
- **`config unset` is refused while a running version reads the key at a required reader type.**
- **Only running versions are checked.** A version that no branch runs is not checked, so a write
  can leave a later reload to it refused ([A rollback is refused on
  configuration](#a-rollback-is-refused-on-configuration)).

### Changing a key's type

A type change follows expand/contract, and the two checks refuse each step taken out of order.

| Change | Steps |
| --- | --- |
| Add an optional field | Reload |
| Add a required field | `config set` a value that holds the field, then reload. The running version ignores the field |
| Make an optional field required | Reload. The install check refuses it until the stored value holds the field |
| Drop a field | Reload, then `config set` a value without it |
| Rename a field, or change its type | Add the new field beside the old one, reload every branch that reads the key, then drop the old field |
| A change that no one value satisfies at both types | Read a new key |

### Branches

Every branch shares the config realm. The realm is in no branch's entry, so branch-and-reload
neither copies it nor pairs it ([program-evolution.md, "A branch is created by
branch-and-reload"](../src/ccl/design/program-evolution.md#a-branch-is-created-by-branch-and-reload)).
A branch that wants a different value reads a different key, or holds the value as a constant in its
own source. Separate logical programs run as modules from one manifest share the config realm too,
since they are one program.

A reload never changes configuration, so a reload to an earlier source does not restore the
configuration that source ran with.

## Secret configuration

A secret's type is **`Secret(T)`**, which `std::config` declares as `pub abstract type Secret(T) =
T`. An abstract type exports no constructor, `new` or `extract` ([chl-spec.md, "9.5
Visibility"](chl-spec.md#95-visibility)), so only `std::config` builds or unwraps a `Secret`.
`secret(v)` builds one. A program stores a `Secret`, passes it, and holds it in a cell. It computes
on the value inside through the **secret combinators**, whose results are `Secret` values again.
`flat_map`, `map`, `map2` and `sequence` are ordinary polymorphic functions of `std::config`
([The `std::config` interface](#the-stdconfig-interface)). Outside `std::config`, `reveal` is the
one operation that unwraps a `Secret` ([Revealing a secret](#revealing-a-secret)). The spelling
below is a placeholder:

```python
for req in charges:
    k = config::read(payments_key)                    # Secret(PaymentsKey)
    with begin():
        auth = k.map(\k -> "Bearer " + k.api_key)     # Secret(String)
        calls << (method="POST", url="https://pay.example/charges",
                  headers=map([("Authorization", http::hidden(auth))]),
                  body=http::plain(json::encode(req)))
```

`calls` is the collection an HTTP client sink takes, which is not designed yet. Its header values
and its body are each a `String` or a `Secret(String)`, which the sink's parameter type states as a
sum, spelled here `http::plain` and `http::hidden`. The sink writes a hidden value's bytes to the
request. The inspector and outbound telemetry show the method, the URL and the body, and redact the
`Authorization` header.

A body that contains a secret is built inside a combinator, `key.map(\k -> json::encode(…))`, and is
redacted whole. Redacting one field needs a structured body whose `Secret` leaves the sink encodes
itself ([Open questions](#open-questions)).

`map2` combines two secrets into one, as a key and its certificate combine into one TLS identity:
`cert.map2(pkey, \c, k -> (cert=c, key=k))`. `sequence` combines a list of secrets. A program
combines more secrets by nesting `flat_map` once per secret, since CHL has no type over tuples of
every length to give an N-ary combinator. `flat_map` also chooses a secret by the value of another
secret, which no fixed-arity combinator does.

### Confinement is typing

No value computed from a secret leaves a `Secret` except through `reveal`. Existing type rules check
this, and none of them is particular to secrets:

- **A `Secret(T)` is not a `T`.** Subtyping relates a nominal type only to itself and its
  refinements ([chl-spec.md, "A nominal type is opaque"](chl-spec.md#a-nominal-type-is-opaque)), so
  a `Secret(String)` passed where a `String` is expected is a type error. There is no implicit
  conversion from one to the other ([chl-spec.md, "8.7 Transactions as contextual
  parameters"](chl-spec.md#87-transactions-as-contextual-parameters)). A sink that accepts a secret
  states it in its parameter type.
- **The function a combinator applies causes nothing.** `flat_map`'s parameter type has no `causes`
  clause, and a written type's clauses are exact ([chl-spec.md, "Writing requirements and
  effects"](chl-spec.md#writing-requirements-and-effects)). A function that appends to a feed,
  writes a cell or raises is refused at the call. Its result is its one output, and that result is a
  `Secret`. `map`, `map2` and `sequence` call their functions inside a function they pass to
  `flat_map`, and their written parameter types state the same bound.
- **The function a combinator applies requires nothing.** Its type has no `requires` clause, so it
  reads no cell. A transaction's footprint names each place it reads, per path ([mutability.md,
  "Footprints and elision"](../src/ccl/design/mutability.md#footprints-and-elision)). A read of
  `limits[k]` inside `key.map(\k -> limits[k])` would put the key into the footprint,
  `limits["sk_live_…"]`, and no redaction covers footprints. The same clause refuses a reading of
  the clock or of a random number, and a read of a loop's accumulator. A program reads each of these
  before the combinator and captures the value. Because the function requires nothing, a combinator
  requires nothing either, and a program calls it inside or outside a transaction.
- **`Secret` has no `Equatable` or `Orderable` instance.** `==` on a `Secret`, and a `Secret` as the
  key of a `Set`, a `Map` or a `groupby`, are type errors ([chl-spec.md, "Equality and
  order"](chl-spec.md#equality-and-order)).
- **A condition on a secret is decided inside a combinator, so a selection is a `Secret` too.** `us
  = users` followed by `allowed.map(\ids -> [u for u in us if u.id in ids])` is a
  `Secret(List(User))`. The transaction's footprint is all of `users`, whatever the secret holds. A
  cell that holds the selection has a `Secret` type, so a selection that one transaction stores and
  another reads stays secret.

Both appends below are compile errors:

```python
leaked: Feed(String)
for req in charges:
    k = config::read(payments_key)
    with begin():
        leaked << k.map(\k -> k.api_key)     # a Secret(String) is not a String
        k.map(\k -> leaked << k.api_key)     # the function causes Append(leaked)
```

### Redaction

The inspector, the control port's replies, outbound telemetry, errors and the engine's logs redact
every `Secret`-typed value. They also redact every term evaluated in `flat_map`'s body, which
unwraps its argument, and every term evaluated inside the function `flat_map` applies, including
the terms of each function it calls. The functions `map` and `map2` apply are therefore covered.
Every call is resolved when the program is compiled ([chl-spec.md, "Inputs from outside the
program"](chl-spec.md#inputs-from-outside-the-program)), so the redacted terms are fixed before the
program runs. Redaction is decided from types and call paths, never by matching a value's text,
which GitHub Actions does and which misses an encoded or reformatted copy ([Security
hardening](https://docs.github.com/en/actions/security-for-github-actions/security-guides/security-hardening-for-github-actions)).
The inspector shows a redacted value as a marker.

A value `reveal` returns is not a `Secret`, and every surface shows it and every value computed from
it. A sink keeps a secret redacted through the write only when the sink writes it with the primitive
that takes a `Secret` value ([Dependencies](#dependencies)). A sink that calls `reveal` and writes
the plain value leaks it into outbound telemetry.

### Revealing a secret

`reveal(s)` returns the value `s` holds. It is a function of `std::config` of type
`Secret(T) => T`, and it causes no effect. Every unwrap of a secret in a program's source is a call
of `reveal`, as every unwrap in Rust's `secrecy` crate is a call of `expose_secret`
([secrecy](https://docs.rs/secrecy/latest/secrecy/)). The function a combinator applies requires
nothing and causes nothing, so a `reveal` inside it returns its result only into the `Secret` that
the combinator returns.

A value computed from a secret and meant to leave as a plain value, such as ciphertext or a
signature, leaves through `reveal`: `reveal(key.map(\k -> aes_gcm(k, nonce, pt)))`.

A **verifier** compares a secret in constant time and reveals only the result. `secret_eq` and
`hmac_verify` are library functions over `reveal` and `constant_time_eq` ([The `std::config`
interface](#the-stdconfig-interface)). A webhook checks its signature before it acts on a request,
and a login checks a stored password hash with `secret_eq(stored, argon2id(given, salt))`:

```python
hook_secret = config::key("hook_secret", Secret(String))

for r in hooks:
    s = config::read(hook_secret)
    with begin():
        if config::hmac_verify(s, r.body, r.sig):
            events << parse(r.body)
```

`hooks` stands for a source whose elements carry a body and a signature. A verifier bounds what one
call reveals, not what many calls reveal: a low-entropy secret, such as a PIN, is recovered through
`secret_eq` by trying every candidate, and limiting attempts is the program's job.

## Where configuration comes from

A value reaches the config realm through the control port, through the `--config` flag at a start
([The first start](#the-first-start)), or from a local file the engine reads ([Local files
[Open]](#local-files-open)). CI is one client of the control port, and a proxy or
other deploy-time service may be another. A program also fetches credentials from a remote keystore
into cells of its own realm ([Remote keystores](#remote-keystores)).

### The control port's config verbs

The control port ([program-evolution.md, "The control
port"](../src/ccl/design/program-evolution.md#the-control-port)) writes the config realm. Create,
reload and branch requests carry no configuration. The verbs and the `cambra` CLI's commands are
placeholders:

| Command | Does |
| --- | --- |
| `cambra config set [FILE]` | Sends a JSON object from `FILE`, or from standard input, to `/config/set`, which writes every key it names in one transaction after the write check |
| `cambra config unset NAME` | Sends `/config/unset/<name>`, which removes the key's value after the write check |
| `cambra config list` | Lists each key that a running version reads or that holds a value: the reader types the running versions read it at, whether it holds a value, and an HMAC of each secret position |

- **`config set` takes one JSON object.** Each member's name is a key name, and its value is
  that key's value in [the encoding](#optionality-and-encoding). A key the object does not name
  keeps its value. A value never appears on the command line, which shell history and
  `/proc/<pid>/cmdline` keep. Whatever runs `config set` holds the secrets it sends.
- **Nothing returns a secret value.** No endpoint reads a secret back. `config list` shows an
  HMAC-SHA256 of each secret position under a key the engine holds, as Vault's audit log does
  ([Audit devices](https://developer.hashicorp.com/vault/docs/audit)), so an operator can tell
  whether a value changed or two keys hold the same value. A plain hash would not do: a low-entropy
  secret, such as a PIN or a short password, is recovered from its SHA-256 by trying every
  candidate, and the HMAC's key is what an attacker lacks.
- **The config verbs change what runs**, so they require `POST`, as `/reload` does.

A `/config/set` request's body is the JSON object the CLI reads.

### The first start

A program's first start finds the config realm empty, and only a running engine serves the control
port (`--control`). `cambra --config FILE` writes the realm before the start installs a version. It
commits the JSON object in `FILE` as one `config set` transaction, after the write check. The write
check covers the running versions that the start recovers. The first start recovers none, so the
write check accepts every key. The install check then reads the values the flag wrote.

### Remote keystores

A remote keystore is a (sink, source) pair, as `http_serve` is a (source, sink) pair: the program
passes requests to the sink and reads the keystore's replies from the source. The sink's parameter
type takes the credential it sends, such as a Vault token, as a `Secret`. The source decodes each
reply at its declared type and wraps each position the type marks `Secret`, as decoding a key does
([Optionality and encoding](#optionality-and-encoding)). A reply typed `{token: Secret(String),
expires_at: time::Instant}` lets a program schedule its next refresh from `expires_at` without
unwrapping the token. Nothing else about a keystore is particular to configuration.

Vault is one instance. A credential with a short lease is refreshed on a timer, `time::alarms()`:
each alarm sends a request carrying the token, and each reply is written to a cell that transactions
read. A request per use would put one lease per use on the keystore.

Design work that remains:

- **Outbound pairs.** No source and sink pair for calls made outside the program exists yet.
- **Startup.** A fetched credential is a program cell, so the install check does not cover it. The
  cell starts as `Option::none`, and the program decides what a read does before the first reply.
- **An unreachable keystore.** The cell keeps its last value, and the program decides when a value
  is too old to use.

### Local files [Open]

The engine reads a file on its host, such as a Kubernetes Secret mounted as a volume or a file a
Vault Agent renders, and writes its contents to a key each time the file changes, as `config set`
does. Undecided: whether the program or the engine's deployment names the path, since a path in the
program ties it to one host; how a change is detected; and what a deleted or unreadable file, or a
value the write check refuses, does to the key.

## Configuration at rest [Open]

The config realm persists with the run, as every realm does ([durability.md, "The observation
log"](durability.md#the-observation-log)). A restart recovers it, so after a restart a running
version reads the values it read before. The engine persists nothing today
([durability.md](durability.md)), so every start is a first start until durability lands.
Undecided: what `--config` does at a start that recovers config values. It may overwrite them with
the file, or refuse the flag.

A secret that is persisted is encrypted. Whether every configuration value at rest is encrypted,
and the scheme, wait on the security design ([Out of scope](#out-of-scope)). A secret is at rest in
two places:

- **The config realm's commit records.** The record of each `config set` holds the values it wrote
  ([durability.md, "The observation log"](durability.md#the-observation-log)).
- **Checkpoints** of the config realm, and of any program cell whose type holds a `Secret`
  ([durability.md, "Checkpoints"](durability.md#checkpoints)). A program cell includes a fetched
  credential and state built from a secret, such as a stored outbound request that carries a key. A
  reload carries a program cell forward, and a branch copies it ([program-evolution.md, "A branch is
  created by
branch-and-reload"](../src/ccl/design/program-evolution.md#a-branch-is-created-by-branch-and-reload)).

A key held in memory only is deferred: it is absent after a restart, so a running version that
requires it has no value to read during recovery.

## What can go wrong

Each item is a failure documented in another system, how it applies here, and what this design does
about it.

### Secrets persist in plaintext

Terraform's `sensitive` changes display only, and the value stays in state and plan files ([Manage
sensitive data](https://developer.hashicorp.com/terraform/language/manage-sensitive-data)). Helm
keeps every release's values, so its revision history is a secret store. Kubernetes encrypts an
existing Secret only when it is next written ([Encrypting data at
rest](https://kubernetes.io/docs/tasks/administer-cluster/encrypt-data/)). Here: the engine records
no configuration per version, so `/branch/<name>/info` and a reload to an earlier source carry no
values. A key that a later version reads at a `Secret` position was shown by the earlier versions,
and its history in the config realm stays unredacted. A value that becomes secret moves to a new
key. [Configuration at rest [Open]](#configuration-at-rest-open) covers the rest.

### Code and configuration are applied out of order

Erlang/OTP calls `config_change/3` after the new code is loaded, so new code runs with old
configuration for a moment, and a failed release upgrade restarts on the old release instead of
undoing its steps ([Release handling](https://www.erlang.org/doc/system/release_handling.html)).
Here: code and configuration change separately, and every order the engine accepts is safe
([Compatibility](#compatibility)).

### A reader starts before any value arrives

Flink evaluates events that arrive before the broadcast rules against empty state ([Broadcast
state](https://nightlies.apache.org/flink/flink-docs-stable/docs/dev/datastream/fault-tolerance/broadcast_state/)).
Envoy holds initialization until its first configuration arrives, then falls back to a cached value
([xDS protocol](https://www.envoyproxy.io/docs/envoy/latest/api-docs/xds_protocol)). Here: the
install check refuses a version that reads an absent key at a required reader type, and an optional
key reads as `none`. No read waits.

### Short-lived credentials cannot wait for a reload

Projected Kubernetes ServiceAccount tokens last an hour, and enough clients failed to reread them
that the KEP added a mode extending them to a year
([KEP-1205](https://github.com/kubernetes/enhancements/blob/master/keps/sig-auth/1205-bound-service-account-tokens/README.md)).
Here: `cambra config set` writes between reloads, and a program refreshes a leased credential itself
([Remote keystores](#remote-keystores)).

### The configuration type changes across a reload

A key's reader type changes by expand/contract, and the install and write checks refuse each step
taken out of order ([Changing a key's type](#changing-a-keys-type)).

### A rollback is refused on configuration

Parallel change splits a breaking change into expand, migrate and contract phases, and old clients
keep working until the contract phase removes what they use
([ParallelChange](https://martinfowler.com/bliki/ParallelChange.html)). Here: a reload to an earlier
source runs the install check. A write made after a contract step, such as an unset or a value
without a dropped field, refuses that reload, and the refusal names the key and the field. The
refused reload changes nothing. This holds for the direct predecessor too, since the write check
covers only running versions.

### Valid configuration can still be wrong

Envoy rejects a configuration it cannot apply, keeps the last one it accepted, and reports the
rejected version to the server. Here: a value that does not decode at a running reader type is
refused by the write check, and the key keeps its last value. A well-typed value that is wrong, an
expired key, is the application's to detect.

## Open questions

- **Rotation.** A program reads its key in one transaction and builds an outbound request in
  another, and the request may leave after a rotation, so the upstream service has to accept the old
  key until requests built with it have drained. AWS's alternating-users rotation keeps the previous
  credential valid for this reason ([Rotation
  strategies](https://docs.aws.amazon.com/secretsmanager/latest/userguide/rotation-strategy.html)).
  The first implementation cuts over: a new value replaces the old at one commit, and a request
  built before it carries the old key.
- **An acknowledged `config set` does not fence later commits.** A config read is its own
  transaction, so a transaction in the program's realm can commit after a `config set` with the
  value it read before it. An operator who sets `read_only = true` and receives the acknowledgement
  can still see a write commit from a request that read `false`. The same holds for kill switches,
  limits and migration flags. The first implementation accepts this. Two later designs would close
  it:
  - **Cross-realm reads of read-only realms.** A transaction in the program's realm reads
    `config::Config` directly, and its commit checks that the config version it read is still the
    latest. Realms that programs write stay independent. Each `config set` then makes every
    in-flight transaction that read config retry at once, and the retries add load that can cause
    more retries. Spanner gives a schema change a commit time in the future and reads at a
    timestamp, so a transaction reads the schema of its own commit time and nothing retries
    ([Spanner](https://www.usenix.org/conference/osdi12/technical-sessions/presentation/corbett),
    section 4.2.3). Sequencers order Cambra's realms, not clocks, so this needs a time base that the
    realms share.
  - **General cross-realm reads.** Any transaction reads any realm, and its commit checks those
    reads. This gives up the independence of realms that programs write, which is what lets the
    engine split a realm.
- **How configuration is encrypted at rest, and what `--config` does at a start that recovers
  values** ([Configuration at rest [Open]](#configuration-at-rest-open)).
- **Local files** ([Local files [Open]](#local-files-open)).
- **The encoding of other types**, such as variants and `time::Instant`, beyond the rules in
  [Optionality and encoding](#optionality-and-encoding).
- **Redacting part of a value.** A secret formatted into a string, such as a query string
  `?key=…&q=1`, or into a request body, makes the whole value a `Secret`, and the inspector redacts
  all of it. A format combinator whose result keeps its plain segments visible, or a structured body
  with `Secret` leaves that the sink encodes, would redact only the secret parts.
- **Combining secrets without nesting.** Combining N secrets nests `flat_map` N deep. A second
  combinator, `using(f)`, would combine any number at one depth. It calls `f` once, passing it a
  function that unwraps any secret, and returns `f`'s result as a `Secret`:
  `using(\unwrap -> unwrap(a) + unwrap(b) + unwrap(c))` is a `Secret`. `using` computes nothing that
  nested `flat_map` does not: inside the innermost function of `a.flat_map(\x -> b.flat_map(\y ->
  …))`, `x` and `y` are plain values, as `unwrap(a)` and `unwrap(b)` are. It removes the nesting and
  nothing else. The unwrapping function exists only as `f`'s argument. `f` causes nothing, so it
  cannot store the function, and the function leaves `f` only inside the `Secret` that `using`
  returns. `using`'s type is `((forall (T) Secret(T) => T) => U) => Secret(U)`: its argument is a
  function that takes a polymorphic argument, which is **[Open]** and an error ([chl-spec.md,
  "Polymorphic type annotations"](chl-spec.md#polymorphic-type-annotations)). `using` waits on
  that rule.
- **Computing on a secret without a lambda.** Every computation on a secret is a function passed to
  a combinator. A type that names a scope, `In(s, T)` for a value computed under `with secrets() as
  s:`, would let ordinary operators apply to a secret, with the compiler lifting each one as `map`
  does. The cost is inference that is polymorphic over scope labels, and tracking of implicit flows:
  a branch on a labeled value labels every effect inside the branch.
- **Names.** Every name in this document's examples is a placeholder until the design settles:
  `std::config` and its members, `Secret`, `secret`, `reveal`, the combinators, the verifiers,
  `http::plain` and `http::hidden`, the control port's config verbs, and the CLI's commands and its
  `--config` flag.

## Out of scope

These belong to a security design that comes later:

- **Who may reload a program, create a branch, or write the config realm.** Whoever can reload a
  program can ship one that sends every secret it reads to a sink, as anyone who can create a
  Kubernetes Pod can read the Secrets it mounts ([Secrets good
  practices](https://kubernetes.io/docs/concepts/security/secrets-good-practices/)). Role-based
  access and policy controls answer it.
- **Code inside the program that is not trusted.** The language does not bound what a function
  reveals. A bound in a function type would claim a defense that the side channels of `flat_map` do
  not deliver: a function a combinator applies can diverge, or take time, depending on the secret.
- **Authenticating to the control port.** It has none today. It binds loopback
  (`src/control_port.rs`), so every process on the engine's host reaches it.
- **Idempotent control port requests.** A `config set` sent twice commits two transactions, and
  `history(k)` holds both. An idempotency key on each request is a requirement on the control API's
  design, which has no document yet; the verbs it covers are [program-evolution.md, "The control
  port"](../src/ccl/design/program-evolution.md#the-control-port).
- **How a program authenticates to a remote keystore**, such as short-lived signed tokens bound to
  an audience and a program, as Kubernetes ServiceAccount tokens are.

## Dependencies

- `Secret` as `pub abstract type Secret(T) = T` in `std::config`, whose functions `secret`,
  `flat_map` and `reveal` are written in CHL. The engine recognizes the type by its path for
  redaction.
- `config::key`, a special form that returns `Ref(T, config::Config)` to the cell of its key, read
  at `T`. The program declares one cell per key name when it is assembled from its root. The type
  checker does not prove that the key's value is a `T`. The install check and the write check
  guarantee it. `T` is built from decodable types and requires no transaction, and a version reads
  each key at one type.
- A realm that program code reads and never writes. Program code causes no `WriteCell` in it,
  declares no cell or materialized view in it, calls no `Ref::new` in its transactions, and
  maintains no in-transaction materialized view inside its transactions. The control port commits
  transactions to it. This is a new rule for [mutability.md,
  "Realms"](../src/ccl/design/mutability.md#realms), and it covers both kinds of
  materialized view ([mutability.md, "Two kinds of materialized
  view"](../src/ccl/design/mutability.md#two-kinds-of-materialized-view)).
- A config realm outside the branch table: branch-and-reload neither copies it nor pairs it, and
  every branch's versions read one copy ([program-evolution.md, "A branch is created by
branch-and-reload"](../src/ccl/design/program-evolution.md#a-branch-is-created-by-branch-and-reload)).
- The control port's config verbs, with the install check on every verb that installs a version,
  and those verbs serviced one at a time with the config verbs ([program-evolution.md, "The control
  port"](../src/ccl/design/program-evolution.md#the-control-port)).
- A `--config FILE` flag on the `cambra` CLI, which commits one `config set` before a start
  installs a version ([The first start](#the-first-start)).
- Cells, transactions, `history` and per-path footprints as
  [mutability.md](../src/ccl/design/mutability.md) describes them.
- A `with begin():` block in value position, in a function that a loop calls, for `config::read`
  and `read_or` ([chl-spec.md, "A block is also the value it
  computes"](chl-spec.md#a-block-is-also-the-value-it-computes)). The compiler refuses one today.
- A primitive by which a sink writes a `Secret` value, with outbound telemetry redacting what it
  records of that write. Every sink is built into the engine today, and each one that handles a
  secret writes it through this primitive.
- The std root ([chl-spec.md, "9.16 The std root"](chl-spec.md#916-the-std-root)), which holds
  `std::config`.
- An outbound (sink, source) pair, for remote keystores.
- The observation log's entries and checkpoints for the config realm, with each secret position
  encrypted, for [Configuration at rest [Open]](#configuration-at-rest-open).
