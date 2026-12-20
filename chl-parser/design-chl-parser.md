# CHL Parser Design

`chl-parser` converts source text into a span-bearing AST. Its recovery aims to report every
problem in a file in one pass: it returns diagnostics and, when recovery succeeds, a partial AST.
The limits on that are under [Error recovery](#error-recovery).

## Stack: logos + chumsky

The crate uses Logos `0.14` for tokenization and Chumsky `1.0.0-alpha.8` for parsing, as declared
in `Cargo.toml`. Ariadne renders the structured diagnostics. Dependency declarations, rather than
this reference, own version requirements.

## Architecture

```text
source → Logos tokens → layout tokens → Chumsky grammar → CHL AST → CCL lowering
```

The layout pass emits `Newline`, `Indent` and `Dedent` tokens. The grammar consumes those
tokens rather than computing indentation. AST types live in `ast.rs`; error conversion and
rendering live in `parser/error.rs`.

### Stage 1 — Lexer (`lexer.rs`)

`tokenize` runs Logos, validates tag adjacency with `check_tags`, then resolves layout. It never
fails: [Lexer recovery](#lexer-recovery) specifies the stream and errors it returns for a source
with lexical errors. This section describes a source with none.
Logos produces span-bearing keywords, identifiers, literals, punctuation and physical newlines.
It skips comments and horizontal whitespace. The source-level layout rules are owned by
[Indentation](../docs/chl-spec.md#13-indentation-off-side-rule); the implementation uses three
level forms:

- `Fixed(column)` records an established indentation width. Increasing indentation emits
  `Indent`; closing the level emits `Dedent`. A dedent that reaches no compatible level
  produces `InconsistentIndent` ([Inconsistent indentation](#inconsistent-indentation)).
- `Pending { min }` records the assignment column when a block starts within a logical line. A
  branch body opens a `Fixed` level above it. A line at or below `min` closes it.
- `Pinned(column)` is a `Pending` level whose column the first line dedenting back into it, the
  `elif` or `else`, has fixed. A line continues it as it continues a `Fixed` level.

A `Pending` level opens with a zero-width `BlockValueIndent` and a `Pending` or `Pinned` level
closes with `BlockValueDedent`. The `BlockValueIndent` sits before the first token of the line's
last statement, after a top-level `;` and a leading `pub`. The parser's `block_assign` consumes the
`BlockValueIndent`, and its `block_value` consumes the `BlockValueDedent` after parsing the `if` or
`match` statement. Statement-level recovery skips from one to the other
([Statement-level recovery](#statement-level-recovery)).

The stack starts with `Fixed(0)`. `end_line` pushes a `Pending` level when a logical line ends in
`:` but did not start with a block-opening keyword. The floor comes from the logical statement's
first line, not a later physical line containing the colon. The line's last token decides whether
it opens the level, so the `BlockValueIndent` goes into the stream when the layout run ends.

A stack of open brackets suppresses physical newlines and indentation processing while it is
nonempty. Every open bracket belongs to the current logical line. A close bracket must match the
innermost open bracket's kind.

The token stream ends with a `Newline` and the `Dedent`s and `BlockValueDedent`s that close the
stack. `Indent` pairs with `Dedent` and `BlockValueIndent` with `BlockValueDedent`, and the pairs
nest. Tests include `block_right_hand_side_opens_a_level_of_its_own`,
`a_wrapped_header_floors_the_level_at_the_statement`,
`the_chain_column_is_fixed_by_its_first_line` and
`a_match_right_hand_side_closes_its_level_unpinned`.

An integer token holds the exact value in the same `Int` type used by CCL and the runtime
(`chl-int/src/lib.rs`). A value that fits in `i64` is stored inline. Tokenization, the AST
and lowering share the heap value for a larger literal.

A string literal ends at its closing quote on the same line. A backtick is immediately followed
by an identifier. `raw_tokens` runs Logos and these two checks once for both `tokenize` and
`highlight`.

`KEYWORDS` lists every keyword spelling with its token. The editor grammars under `editors/` list
the same spellings, and `tests/it/editor_grammars.rs` fails when they differ
([editors/README.md](../editors/README.md#highlight-classes)).

`highlight` maps source to highlight spans: each logos token's `HighlightClass` from
`highlight_class`, with string escapes, comments and the `TODO_WORDS` inside comments as spans of
their own. An identifier that `SurfaceBuiltin::from_name` resolves is a `Builtin`. A `Token::Error`
gets no span. It never fails, and returns the errors `raw_tokens` found beside the spans.
`./ci.sh editors` checks both editor grammars against it
([editors/README.md](../editors/README.md#editor-highlight-check)).

A statement opens a block either from its head keyword (`if`, `def`, …) or from
an assignment's right-hand side, and the layout pass tells them apart by the
line's first token. On a line that begins with `pub`, the second token is the
statement's head, so `pub def f():` opens its body as `def f():` does.

### Stage 2 — Parser (`parser.rs`)

A chumsky combinator parser consumes the layout-resolved token stream and
produces the AST defined in [`ast.rs`](#stage-3--ast-astrs). The public interface includes:

- `parse_module(FileId, &str)` — a sequence of top-level statements.
- `parse_expression(FileId, &str)` — a single expression (used by the lowering
  tests that build expressions in isolation).
- `ParseError` — a uniform error type wrapping either a `LexError` or a
  structured chumsky error (`ParseErrorInfo`) carrying its span, found token, and
  categorised expected set. The diagnostics types (`ParseError`, `ParseErrorInfo`,
  `ParseResult`, `CATEGORIES`) live in the `parser/error.rs` submodule, re-exported
  from `parser.rs`.

Binary-operator productions follow
[Expression precedence](../docs/chl-spec.md#23-expression-precedence).
Most levels build from the next tighter level. Exponentiation and unary minus share a recursive
production because `**` binds more tightly than unary minus on its left and less tightly on
its right.
A dereference is the base of that production. Its operand is a postfix expression or another
dereference, and a `**` token that opens one is read as two dereferences, since no base precedes it.

The postfix grammar expands `r->f` into a dereference of `r` followed by a field projection.
A borrow marker on the receiver follows the dereference, so `&r->f` lends the field of the
referenced cell. The lambda parameter annotation uses the same precedence levels with the
outer arrow projection excluded. Bracket-enclosed expressions still accept arrow projections.

Bracket-enclosed expression positions use `bracketed_expr`, the choice between a one-line
`match` and an ordinary expression. The closing delimiter bounds the arm list; ordinary
expression positions do not admit that form. The surface rule is
[The one-line form](../docs/chl-spec.md#the-one-line-form).

`in` and `not in` are comparison operators (`CmpOp::In`, `CmpOp::NotIn`) at the comparators'
level, and they do not chain. A chain longer than one operator that holds either one is refused
with `CHAINED_MEMBERSHIP`, and `membership_does_not_chain` covers the shapes. A `for` target is
parsed by a separate instance of the expression grammar whose comparison level stops before `in`
(`Membership::Ends` in `expressions`), so the `in` after a target separates it from the source.
`a_loop_target_ends_at_in` covers that.

The grammar does not accept every token in operator position. For example, `>>` is two `Gt`
tokens, and `is` is an identifier. `/`, `%` and `~` start no token and lex as `Token::Error`.
`operators_absent_from_chl` covers the lexical cases.
Experimental `^=` is accepted but omitted from the language reference. So are the `^` siblings of
the refinable operators (`^+`, `^-`, `^*`, `^==`, `^<`, `^<=`, `^>`, `^>=`, `^and`, `^or`, `^not`),
which are temporary scaffolding ([type-inference.md](../src/ccl/design/type-inference.md#an-operator-is-refined-by-the-operation-it-computes)).
Each sibling is one token by maximal munch, so `a ^-b` is `a ^- b`. `raw_tokens` splits a `^and`,
`^or` or `^not` that a longer identifier continues: `a ^andy` is `^` then `andy`.

### Stage 3 — AST (`ast.rs`)

Key shape choices:

- **Every node carries a span** via `Spanned<T>`, so diagnostics for any
  sub-expression have precise location info. A `Span` is a `FileId` and a byte
  range of that file; the `FileId` indexes the compilation's `SourceMap`
  (`source_map.rs`), which diagnostics render against. The map also records the
  module path of each file that has one. The parser receives the
  `FileId` as chumsky's span context, and chumsky builds every span it derives
  from the end-of-input span's context, so each node's span names the file the
  entry point was given.
- Operators use `BinOp`, `CmpOp`, `BoolOp`, `UnaryOp` and `AugOp` variants. Lowering can
  match those enums exhaustively; their presence in the AST does not guarantee that every
  operand type is supported.
- `Stmt::If` stores one `IfBranch` per `if`/`elif` and an optional `else_body`. It does
  not nest an `if` statement inside an `else` to represent the chain.
- `Expr::Block` wraps an `if` or `match` statement in value position. Assignment-side
  blocks and one-line `match` therefore reach the same lowering entry, `lower_final_stmt`.
  `match_arms` parameterizes the arm-body production: an expression in the one-line form,
  and in the indented form an indented block or one expression on the `case` line;
  `assign_tail` parameterizes the right-hand side for all six assignment forms.
- `Expr::Record` represents a record value. `BraceRecord`, `BraceGroup` and
  `BraceRefinement` retain type syntax for lowering to interpret. The distinction between
  `{T,}`, `{T}`, `{}` and refinements is specified under
  [Atoms](../docs/chl-spec.md#24-atoms) and
  [Refinement syntax](../docs/chl-spec.md#64-refinement-syntax).
  Bracketed predicates also use `bracketed_expr`.
- `Expr::ModuleType` is `Module{name: T, …}`. `Module` is not a keyword: an identifier
  spelled `Module` followed by a brace group is this form, and the group must be a record
  type or empty ([Module types](../docs/chl-spec.md#98-module-types)).
- `Expr::FunctionType` represents right-associative `=>` below feed precedence.
  Its operands are expressions; lowering validates their use as types.
  A `def` return annotation consumes its delimiter before this production runs, so its
  return type may itself contain `=>`.
- An entry list `[k: v, …]` and an entry comprehension `[k: v for …]` are distinct bracket
  forms. The parser checks that every item in an entry list is an entry, then desugars the
  entries to `Expr::Tuple` elements in `Expr::List` or `Expr::ListComp`. An ordinary list may
  contain tuple expressions, but cannot mix them with entries.
- `Expr::Feed` and `Stmt::Define` directly represent `<<` and `<<=`. They are not
  shift-operator variants requiring later reclassification.
- **Type parameters are split out of the parameter list.** A capitalized `def` parameter is a
  type parameter ([docs/chl-spec.md](../docs/chl-spec.md), "Type parameters"), so
  `Stmt::FunctionDef` carries `type_params: Vec<TypeParam>` beside `params`, and `params` alone
  is the arity. The split happens as the list is parsed (`split_params`), which rejects a type
  parameter after a value parameter. A type parameter's annotation is a `KindAnnotation`: its kind
  `T: K` or its bound `T <: U`. `ast::is_type_name` is the capitalization test; the lexer,
  parser and lowering all call it.
- **A `def`'s name carries its own span.** `Stmt::FunctionDef.name` is a `Spanned<SmolStr>`
  covering the identifier after `def`, as `Stmt::Param.name` covers its name. The statement's span
  starts at `def`, so a consumer pointing at the name, such as a language server's symbol
  selection range, cannot derive it from the statement.
- **A polymorphic type has its own variant.** `forall (T, U <: B) V requires …` parses to
  `Expr::Forall`, whose binder list holds only type parameters. The `)` closing the list ends the
  last kind, so the body follows with no separator.
- **A `requires` clause ends a signature.** `requires_clause` parses
  `requires a: Addable(A, B), a::Output <: O, Transaction` into `Vec<Spanned<Requirement>>`: each a
  trait type, optionally naming its instance, or a bound on a named instance's associated type. It
  follows a trait's and an instance's declaration and a `forall`'s body. A clause after a nested
  `forall`'s body belongs to the innermost one.
- **A `def` and a function type end in `requires` and `causes` clauses.** `effect_clauses` parses
  both into `Clause`s, each holding its items and the span of `only` or `nothing` when one bounds it
  ([Writing requirements and effects](../docs/chl-spec.md#writing-requirements-and-effects)). An
  effect is a trait type, `Write(x)`, and `_` is a trait type named `_`. The clauses after a
  function type's codomain are that arrow's, so the clause after a `forall`'s function-type body is
  the arrow's, and lowering moves its trait requirements to the `forall`. A function type's items
  are capitalized names or `_` (`clause_item`), which ends a function-typed parameter at the comma
  before the next parameter. A `def`'s `requires` clause also takes a named requirement and a
  bound. Both AST nodes box their clauses, so that every expression and statement does not carry
  them.
- **Module statements have their own variants.** `Stmt::Import`, `Stmt::Run`,
  `Stmt::Param` and `Stmt::Discard` carry the statements of
  [docs/chl-spec.md](../docs/chl-spec.md), "9. Modules". `Stmt::Pub`
  wraps the statement `pub` marks rather than being a field of each statement
  that can introduce a member, so one rule (`pub_refusal`) refuses `pub` on every
  statement that introduces none, `import` and `run` among them. It carries the
  keyword's span, because on a `@LoadFrom` declaration `pub` stands on the line
  below the decorator, where the statement does not start. A renamed run is a
  `Stmt::Run` whose `renamed_from` names the predecessor's run, since the
  decorator changes only which run it pairs with.
-  **A module path is written, then resolved.** `ast::WrittenPath` is a path as
  a statement writes it, each segment with its span. `module_path::ModulePath`
  is the path itself: segments shared behind an `Arc`, ordered by spelling, the
  identity loading keys modules by and the `SourceMap` records per file.
  `module_path::segment_error` holds the segment rule of
  [docs/chl-spec.md](../docs/chl-spec.md), "9.15 Module files", which the parser
  applies to a written path and loading applies to a root file's name.
- **One production spells a `::` path.** `qualified_name` parses a name and its
  qualifier in every position that names a member: a reference
  (`Expr::Qualified`), a field access's label (`Expr::Attribute`'s
  `attr_qualifier`), and a record field's label (`RecordField::qualifier`). An
  empty qualifier is the current module's label. A tag's qualifier precedes its
  backtick, `` mod2::`some ``, and `tag_name` parses it for a constructor, a
  variant type's arm, and a `case` pattern alike. Lowering refuses every module
  construct before it lowers anything (`src/ccl/lower/module_syntax.rs`).

## Surface builtins

`builtins.rs` lists the names a CHL call recognizes as builtins in `SURFACE_BUILTINS`. Each row
holds a spelling, its `SurfaceBuiltin` variant, an arity, and a kind. A builtin call parses as an
ordinary `Expr::Call`, except `summon(T)::f`: its argument is a trait type, so the parser reads the
`summon` row's spelling and builds an `Expr::Summon`. The table lives in this crate because
both of its consumers depend on this crate, and `chl-interp` depends on nothing else.

A consumer resolves a called name with `SurfaceBuiltin::from_name` and matches on the variant. The
table records names and call shapes, not meaning. Each consumer keeps three decisions:

- **What the builtin denotes.** Lowering and evaluation bodies stay with their consumer.
- **A call of the wrong arity.** Lowering refuses it. The interpreter treats it as an unknown
  function.
- **Shadowing.** Lowering resolves a `Function`-kind builtin before consulting scope, so a user
  `def` of the same name does not shadow it, and it refuses a call of `summon` alone the same
  way. A builtin of another kind called in expression position lowers as an ordinary call, where a user `def` does win, and a registered source wins
  over a user binding
  ([src/ccl/design/lowering.md, "Builtin calls"](../src/ccl/design/lowering.md#builtin-calls)).
  The interpreter lets the nearest binding win
  ([chl-spec.md, "3.2 Names"](../docs/chl-spec.md#32-names)).
  `a_user_function_named_like_a_builtin_is_ignored` in `tests/it/differential_interp.rs` pins the
  difference.

The kind says which construct recognizes the call:

| Kind | Position | Lowering's recognizer |
|---|---|---|
| `Function` | a call in expression position | `lower_call` |
| `TransactionMarker` | the context of `with begin():` | `validate_begin_context` |
| `SinkDeclaration` | the right-hand side of an assignment that declares a sink | `sink_declaration` |
| `Qualifier` | the instance before `::`, `summon(T)::f` | the parser; `lower_call` refuses a call alone |

A host-registered source resolves by its registered call name, not by the table. Std sources
are supplied for `@Builtin` data declarations in their modules.

`test_sink` is listed unconditionally. Lowering recognizes it only under `cfg(test)`, and the
interpreter recognizes it always. Gating the row would need a
feature on this crate that only one of its consumers enables.

### Rows that differ from the spec

[chl-spec.md, "7. Built-in functions and sources"](../docs/chl-spec.md#7-built-in-functions-and-sources)
is the specification for most rows. These rows are specified in other sections.

- `set`, `map`, and `empty_map` in
  [chl-spec.md, "3.11 List, tuple, record literals"](../docs/chl-spec.md#311-list-tuple-record-literals).
- `begin` and `await_final` in
  [chl-spec.md, "8. Mutability, transactions, and feeds"](../docs/chl-spec.md#8-mutability-transactions-and-feeds).
- `ref` in [chl-spec.md, "References to root cells"](../docs/chl-spec.md#references-to-root-cells).
- `summon` in [chl-spec.md, "Summoning an instance"](../docs/chl-spec.md#summoning-an-instance).

These rows and the spec disagree:

- `test_sink` has no entry in the spec.
- The spec's planned aggregates (`count`, `avg`, `len`) and tentative builtins (`str`,
  `open`, `stdout`, `restrict`) have no row.

## Error recovery

The grammar installs bracket and statement recovery through `recover_with(via_parser(...))`.
Successful recovery records the original error and returns an error node spanning the skipped
region. Callers must inspect diagnostics even when an AST is available.

### Bracket-level recovery

The atom parser installs `nested_delimiters` recovery for parentheses, brackets and braces,
recognizing the other two delimiter kinds while seeking the matching closer.
A recovered region becomes `Expr::Error`. In `x = (1 +) + 2`, recovery replaces the
parenthesized subexpression and allows parsing the enclosing assignment.

This mechanism requires a recoverable delimiter region. It does not handle every expression
failure. It relies on the lexer's stream having balanced brackets
([Lexer recovery](#lexer-recovery)).

### Statement-level recovery

Recovery skips the failed statement's whole extent and returns `Stmt::Error` over it. The
statement's first token selects the extent:

1. `BlockValueIndent`: through its paired `BlockValueDedent`. This covers a block right-hand
   side, its `elif`/`else` chain, and any other line inside its level, such as a typo'd `elif`.
2. `Indent`: through its paired `Dedent`. This covers a line indented deeper than its siblings
   and the lines indented with it.
3. Any other token: `skip_to_newline` consumes the line's tokens, none of them a layout token,
   and an optional `Newline`. An `Indent` block that follows is skipped as in 2, and each
   following line that starts with `elif` or `else` is skipped the same way with its block.

Every layout token in the extent is skipped with its partner. A layout token left behind ends
the enclosing block early, and at the top level it matches nothing, so `parse_module` returns no
module. The `BlockValueIndent` is present whenever the lexer opened a block right-hand side's
level: the line ended in `:` without starting with a block keyword, which includes a header the
grammar has no statement for, such as `while i < 5:`. The parser does not repeat that rule. It
reads the decision from the token. `recovery_skips_a_failed_block_right_hand_side` and
`recovery_skips_a_stray_indentation_level` in `parser.rs` cover each case, and
`mutated_sources_keep_the_stream_invariants` requires a module for every mutated source.

Recovery never starts on `Newline`, `Dedent`, `BlockValueDedent` or EOF, and it consumes at
least one token. This prevents a zero-progress success inside `repeated()` and lets an enclosing
block consume its own closer without an additional diagnostic.
`nested_block_recovery_reports_one_error_per_mistake` covers that boundary behavior.

Each binding production recovers its tail after parsing its own head. Assignments and
parameters retain their normal statement form when their right-hand side becomes `Expr::Error`;
usable annotations remain available to lowering. An unreadable assignment tail retains the
names of its parsed target. An unreadable function header retains its function name in
`Stmt::Error`, without inventing a parameter list. Imports and runs retain the module name and
`use` aliases that their own parsers read; an unreadable `as` name records an unknown module
binding. No separate grammar re-parses binding heads for recovery.

The outer recovery binds no names when no production could read a head. Recovery after a parsed
head can stop at a synchronization token without consuming it: the head already guarantees
progress, and the enclosing block consumes its closer. The program below a failed declaration
reads its known names as bound
([Threading partial ASTs through to lowering](#threading-partial-asts-through-to-lowering)).
`statement_recovery_reads_the_binders_of_the_head`,
`statement_recovery_reads_the_module_a_head_binds`, and
`nested_block_recovery_reports_one_error_per_mistake` in `tests/it/chl_parser_roundtrip.rs` cover
binding retention and block boundaries.

A semicolon terminates a valid simple statement, but is not a synchronization token for this
recovery parser. Recovery can therefore discard later semicolon-separated text on the same
logical line. It does not promise one error per source-level mistake.

### Lexer recovery

`tokenize` accepts every input. It returns `Lexed { tokens, errors }`: a token stream the grammar
can parse, and every lexical error found, in source order. A source with no lexical error yields
no errors and the token stream described under [Stage 1](#stage-1--lexer-lexerrs). The rules
below decide what the stream holds where the source is wrong.

Two invariants hold for every input:

- **Brackets in the stream balance.** Every `(`, `[` and `{` has a closer of its own kind, nested
  correctly. Bracket-level recovery seeks the matching closer, so an unbalanced stream would send
  it to the wrong token or to the end of the file. The lexer drops a closer that matches nothing
  and inserts a zero-width closer, a closer whose span is empty and covers no source text, for an
  opener the source never closes.
- **Layout has its usual shape.** The stream ends with a `Newline` and the `Dedent`s and
  `BlockValueDedent`s that close the indentation stack, as on valid input, and the layout pairs
  nest.

#### Characters no token matches

A maximal run of characters that start no token becomes one `Token::Error` and one
`InvalidToken`. No grammar rule accepts `Token::Error`, so statement-level recovery skips the
rest of the line.

```text
x = a $$ b        →  x = a <Error> b       InvalidToken at `$$`
```

#### Unterminated strings

A string literal ends at its line's end when it has no closing quote. Its token is a `String`
holding the text after the quote, and `UnterminatedString` points at the opening quote. The
newline after it remains a token, so the next line starts a statement.

```text
x = "abc          →  x = String("abc")     UnterminatedString at `"`
y = 1                y = 1
```

#### Detached backticks

A backtick not immediately followed by an identifier is dropped from the stream, with
`DetachedBacktick` at the backtick.

#### Close brackets

A close bracket is compared with the open brackets on the stack:

- **It matches the innermost.** The pair closes.
- **It matches an outer one.** Each open bracket inside that one gets a zero-width closer just
  before the close bracket. The innermost gets one `MismatchedClose` at the close bracket, naming
  both; the others get an `UnclosedBracket` at their openers. The close bracket then closes the
  outer one. CPython reports the same pair ("closing parenthesis ']' does not match opening
  parenthesis '('"), and rustc labels both brackets.

  ```text
  xs = [f(a]      →  xs = [ f ( a ) ]       MismatchedClose: `]` does not match `(`
  ```

  When a line that ends the outer bracket's statement came before the close bracket, the outer
  bracket was most likely the one left open, and it closes at that line instead
  ([Unclosed brackets](#unclosed-brackets)).

- **It matches none.** It is dropped, and the innermost open bracket, if any, keeps going. Which
  error it reports waits until that open bracket closes, because either bracket can be the
  mistake: a `]` typed for `)`, or a stray `]`. If the open bracket closes later, the close
  bracket was stray and gets `UnmatchedClose`. If it never closes, one `MismatchedClose` at the
  close bracket names both, and the open bracket gets no `UnclosedBracket` of its own.
  Either way the open bracket closes no later than the first line that ends its statement
  ([Unclosed brackets](#unclosed-brackets)).

  ```text
  x = f(a))       →  x = f ( a )            UnmatchedClose at the second `)`

  x = f(a]        →  x = f ( a )            UnmatchedClose at `]`
      + b)               + b )

  x = f(a]        →  x = f ( a )            MismatchedClose: `]` does not match `(`
  y = 2              y = 2
  ```

  Neither error commits to one reading, and neither does the token stream: the open bracket
  closes where layout says it does. CPython reports the third case the same way ("closing
  parenthesis ']' does not match opening parenthesis '('"), and stops. rustc labels both brackets
  in the third case. In the second, it reports the enclosing function's final `}` as an unexpected
  closing delimiter, and labels both `]` and `)` as missing an open bracket.

#### Unclosed brackets

Inside brackets the layout pass drops physical newlines and skips indentation, so an open
bracket that is never closed turns every later line into part of one logical line. At the end of
input each open bracket gets a zero-width closer and an `UnclosedBracket` at its opener.

That alone leaves the rest of the file inside the bracket. A physical line inside brackets ends
their statement when it starts at or left of the indentation of the line the statement began on,
with a token other than a close bracket. A close bracket on its own line, flush with its
statement, ends the bracketed list and not the statement:

```text
xs = [
    1,
]
```

An open bracket closes before the first line that ends its statement in three cases:

- A close bracket of another kind met it while it was innermost
  ([Close brackets](#close-brackets)). The first layout pass closes it there.
- The first layout pass ended with it open. `tokenize` runs layout a second time, in which it
  closes there.
- The first layout pass closed it with a close bracket of its kind, after a line that ended its
  statement, and closed brackets inside it with zero-width closers on the way. The second layout
  pass closes it at that line, and the close bracket is then compared with the brackets open in
  the second pass.

```text
x = f(a, b        →  x = f ( a , b )        UnclosedBracket at `(`
y = 2                y = 2

x = f(a           →  x = f ( a )            UnclosedBracket at `(`
y = [1, 2)           y = [ 1 , 2 ]          MismatchedClose: `)` does not match `[`
z = 3                z = 3
```

CPython 3.14 reports the `)` in the second example with the same message, and stops there.

Each case needs a lexical error, so a source with none is laid out once and keeps the tokens it
had before recovery existed. Layout runs at most twice: the second pass closes the brackets the
first found, and its own findings are not acted on.

The rule closes too early where an unclosed bracket's own continuation lines start at the
statement's indentation. `b,` and `c` become statements of their own rather than elements:

```text
ys = (a,          →  ys = ( a , )           UnclosedBracket at `(`
b,                   b ,
c                    c
```

The rule does not test the line's first token for a statement keyword. Most statements start
with a name (`y = 2`, `out = stdout()`), so a keyword condition would leave every such line
inside the bracket.

#### Inconsistent indentation

A line whose indentation matches no enclosing level gets `InconsistentIndent` at its first token
and stays in the innermost level whose column it falls short of. That level does not close, and
no `Dedent` or `Indent` is emitted for the line. A later line back at the level's column continues
the same block.

```text
if c:
    x = 1
  y = 2           →  y = 2 is a statement in the `if` body       InconsistentIndent at `y`
    z = 3            z = 3 is a statement in the `if` body
```

A body whose first line is deeper than the rest follows the same rule: its later lines fall short
of the column the first line fixed, and stay in the body.

A short line that ends in `:` opens its block at the next line deeper than the short line's own
column, not the level's, so a short header keeps its body:

```text
if a:
    if b:
        1
  else:           →  `else` continues `if b`                     InconsistentIndent at `else`
    2                2 is the `else` body
```

Only an indented block keeps a short line. A block right-hand side's `Pending` or `Pinned` level
holds its chain's `elif` and `else` lines, which a short line does not continue, so that level
closes for it. The line then belongs to the deepest enclosing level left of it:

```text
x = if c:
        1
    else:
        2
  y = 3           →  y = 3 is a statement after `x`             InconsistentIndent at `y`
```

`recovery_skips_a_stray_indentation_level` in `parser.rs` covers each shape.

#### One diagnostic per lexical error

`parse_module` and `parse_expression` report the lexer's errors first, then parse the stream. A
grammar error whose found token is a `Token::Error` or a zero-width closer is dropped from the
result, because the lexical error at that place already reports it. Each zero-width closer comes
with exactly one `UnclosedBracket` or `MismatchedClose`, which `tokenize` asserts in debug builds.

Two more grammar errors are dropped because the zero-width closer's place is the lexer's guess
(`lex_then_grammar_errors`). One stands at the token after a zero-width closer: `def f(x:` reads
as `def f(x:)`, so the parser meets the line's end where a `:` or `=>` belongs. The other stands
inside a bracket a zero-width closer closes, on a line after the bracket's: the lexer kept that
line inside the bracket by indentation alone ([Later: parser-driven recovery for unclosed
brackets](#later-parser-driven-recovery-for-unclosed-brackets)). An error inside the bracket on its
own line is kept, since the line the bracket opens on is the source's, `f(1 +// 2` included.

The dropped error can be a second mistake at the same place. In `x = f(a if`, the parser expects
an expression at the zero-width `)`, and only the `UnclosedBracket` is reported.

Only its empty span marks a zero-width closer. A consumer that needs to know a bracket is
synthesized, such as a formatter or an AST span, has nothing else to read.

#### Later: parser-driven recovery for unclosed brackets

The second layout pass decides where a bracket should have closed from indentation alone. An
indented line after the opener stays inside the bracket, so here the bracket closes before
`def g` and the grammar reports `return` as well:

```text
def f(x:          →  def f ( x : return x )      UnclosedBracket at `(`
    return x                                     grammar error at `return`
def g():             def g ( ) : …
```

The parser knows more: the point at which a bracketed list cannot continue, here `return`. Ruff's
Python parser uses that point. It pulls tokens from its lexer one at a time, and when a bracketed
list fails it asks the lexer to re-read the last newline inside the bracket as a statement boundary
and lex onward from there.

Chumsky parses a token slice built before parsing begins (`parse_module`), and it backtracks, so
the grammar has no point at which to ask the lexer for different tokens. Two designs keep the
idea without that:

- **Re-parse.** Parse; when the first grammar error falls inside a bracket the lexer reported
  unclosed, lex again with that bracket closed before the error's line, and parse again. At most
  one round per unclosed bracket.
- **A pull parser.** Replace the Chumsky grammar with a hand-written parser that pulls tokens, as
  Ruff's does.

A third design fixes the diagnostics and leaves the tokens alone. On a grammar error, CPython's
`_PyPegen_tokenize_full_source_to_check_for_errors` (`Parser/pegen_errors.c`) tokenizes the rest
of the source. If the tokenizer fails, at the end of input included, while a bracket opened on a
line before the grammar error's line is open, it replaces the grammar error with "'(' was never
closed" at that bracket. Here the analogue drops a grammar error that falls between an
`UnclosedBracket` and its zero-width closer, on a later line than the bracket. In the example
above it removes the error at `return`, and `return x` stays inside `f`'s parameter list.

The third is implemented ([One diagnostic per lexical error](#one-diagnostic-per-lexical-error)),
which leaves `return x` inside `f`'s parameter list but reports only the unclosed bracket. A
recovery corpus case where the second layout pass closes a bracket at the wrong line is the
evidence for the first two.

### Recovery API

Both public parse functions return `ParseResult<T>`:

```rust
pub struct ParseResult<T> {
    pub value: Option<T>,
    pub errors: Vec<ParseError>,
}
```

`value` and `errors` are independent outputs. Lexical errors come first in `errors`, and parsing
runs after them. An unrecovered grammar failure returns no AST. Recovery can return an AST
containing `Expr::Error` or `Stmt::Error`. A `validate` rule can instead report a custom error while
retaining an ordinary node; a nonempty error list does not imply that the AST contains a hole.

For example, `parse_expression(file, "1 +")` has no AST.
`is_ok()` requires both a value and no errors. `into_result()` rejects any recorded error;
if both outputs are empty, it synthesizes a parse error at `0..0`.

### Threading partial ASTs through to lowering

`run_frontend` in `src/ccl/context.rs` accumulates parse errors before examining the AST.
If no module is available, it returns those errors. An empty module gets an empty-program
diagnostic. Otherwise it invokes `lower_program` even when parsing reported errors, lexical errors
included, allowing independent lowering errors to appear in the same response. Lowering sees the
token stream [Lexer recovery](#lexer-recovery) leaves, so a call the lexer closed with a
zero-width closer lowers as an ordinary call.

Lowering replaces recovered statement errors with `TypedExprNode::Error` without duplicating
their parse diagnostics. An `Expr::Error` fails its enclosing statement with
`LoweringError::ParseHole`. Statement recovery replaces the whole statement with a placeholder
and preserves usable annotations and mutable histories. A `Stmt::Error` binds each name its head
binds at the placeholder (`stand_in_for_failed`), so its uses read a poison and report nothing.
An unreadable type, a statement in a loop or transaction block, or a name whose declaration is
unavailable, such as an `await_final` operand, also fails its construct with `ParseHole`. The
frontend suppresses these lowering diagnostics because the parser reports the cause.
Unreadable binding and module names are scoped to their statement block. Leaving a block
restores the outer names on both success and error, so a malformed declaration hides no
independent error in a sibling block.
`LoweringResult` retains its optional value and errors.

The frontend appends lowering errors and returns if no CCL value is available. Past parse, loading
and lowering errors, when every lowering error is one a placeholder stands for, it runs the passes
up to and including inference, adds inference's errors, and stops: no later phase runs on the
result. Inference reports no undetermined type in such a tree, which the left-out statements may be
what determines (`src/ccl/design/type-inference.md`, "An error stops its statement, not the pass").
A lowering error no placeholder stands for stops the frontend after lowering. Bracket recovery can
still change a statement's shape, which lowering then reports: the lexer closes an unclosed bracket
where the statement ends ([Unclosed brackets](#unclosed-brackets)), so in a list written one record
per line, a record missing its `)` is called with the record on the next line.

The returned `Vec<CompileError>` contains stage-tagged errors, not an assertion that all
possible errors were discovered. Regressions include `multiple_parse_errors_all_surface`,
`lex_and_parse_errors_both_surface` and `multiple_lowering_errors_all_surface` in
`src/ccl/context.rs`.

### Error message quality

`ParseErrorInfo` owns source-independent diagnostic data: a primary span, optional custom
message, found token, categorized expected entries, and context labels with spans.
Five mechanisms construct that information:

1. `Token::Display` supplies source-like token names, such as `(` or `integer literal`,
   rather than enum debug names.
2. `labelled` names a production's expected input when it fails at the start.
   `as_context` also records an enclosing production after partial progress.
3. `rich_to_info` collapses complete expected-token categories from `CATEGORIES`.
4. A validation rule can emit `Rich::custom`. Its message replaces the derived
   found/expected text in both single-line and source-context rendering.
5. `rich_to_info` gives a failure at a `->` that the expected set lacks the custom message
   `STRAY_ARROW`. That message names `=>` for function and return types, and `(k, v)` or `k: v`
   for pairs. `->` ends a lambda's binders and reads a field through a reference, `r->f`. The
   grammar has no production for a misplaced arrow, so expected sets list `->` only where one of
   those two fits. Two arrows parse as field reads and still take the message. One follows a
   literal, `[1 -> 10]`, which is no reference; a `validate` on the postfix level emits it. The
   other sits in a `for` statement's or a comprehension's target, which binds names;
   `loop_target` returns it in place of "invalid … target". A dereference built for `r->f` spans
   the arrow, so it ends after its operand, and `arrow_after` finds the arrow that way.

The labeled productions include atoms and the outer expression choice (`expression`),
attribute/lambda names (`identifier`), function and parameter names, the block opener
(`indented block`), and the statement choice (`statement`).
The outer expression and statement labels also contribute contexts.

Category conversion sorts and deduplicates tokens and labels first. It replaces a category
only when every listed member is present; a partial category remains a list of tokens.
The final ordering is labels, categories in table order, remaining tokens, then end-of-input
and other-pattern entries. The category table is not an exhaustive operator list: for example,
`**` is not a member of the current binary-operator category.

Custom messages must be retained independently of the expected set. Otherwise a rule such as
the rejection of `{Int}` could lose its explanation and render only "found end of input".
`custom_grammar_errors_keep_their_message` and
`custom_grammar_errors_render_with_source_context` cover both rendering paths.

### Rendering with `ariadne`

`ParseResult<T>` exposes two output methods:

- `.render_errors(&SourceMap) -> String` — ariadne output with colour disabled
  (for tests, log files, snapshot rendering).
- `.eprint_errors(&SourceMap)` — colour output to stderr (for interactive
  use).

Both build one `Report` per `ParseError`, with a red primary label at
the failure span and one yellow secondary label per `.as_context()`
entry. Lex errors get a single-label report.

Every label span goes through `label_span`, which clamps `end` up to `start`.
ariadne panics on an inverted range, and chumsky produces one for the
`.as_context()` spans of a custom error raised inside a `validate`: the context
records where its labelled parser opened, while the error's own offset has not
advanced past it, so an outer context can arrive as `3..2`. An inverted span
carries a position but no extent, so collapsing it to empty keeps the
"while parsing …" note pointing at the right place instead of aborting the
report.

Example rendering:

```
Error: parse error
   ╭─[input:1:5]
   │
 1 │ if x
   │ ──┬┬┬
   │   ╰──── while parsing statement
   │    ││
   │    ╰─── while parsing expression
   │     │
   │     ╰── found 'newline', expected binary operator, comparison
   │         operator, boolean operator, postfix operation,
   │         'if', '<<', or ':'
───╯
```

The structured `ParseErrorInfo` preserves everything ariadne needs
(primary span, found token, categorised expected set, context spans),
so callers building their own diagnostic UI can render without going
through ariadne.

## Gotchas

Grammar constructors are generic over `I: ValueInput<'src, Token = Token, Span = Span>`.
This avoids naming the mapped token-stream input and recursive parser closure types at each
entry. Every entry point builds its input with `token_input`, so the grammar is instantiated at one
input type. Productions match typed tokens with `just` rather than parsing string keywords.

Every helper returns a `BoxedParser`, and every parser a function binds at its top level is boxed.
A chumsky combinator's type contains its operands' types, so an unboxed chain's type grows with
each combinator in it. Monomorphizing and type-checking those types is most of this crate's compile
time. A box replaces the chain's type with a uniform `Boxed`, at the cost of a dynamic call per
parse step. Two kinds of parser stay unboxed. A small parser that is `Copy` and reused without
cloning, such as `binder()` or `ident_only`, stays unboxed, because a box makes it move-only. The
pieces a block or a `recursive` closure combines into one parser, such as `for_clause` and
`if_clause` in `comp_clauses`, are not boxed one by one; the block's result is.

Each statement family is a function of its own: `control_flow_statements`, `module_statements`
and `declaration_statements`. Each takes the shared parsers it reads as `BoxedParser` arguments and
returns a struct of `StmtParser`s. rustc type-checks a closure as part of the function around it,
so the split is there to keep `statement()`'s `recursive` closure from being one body holding every
statement production.

Boxes also bound the parser's stack use. Re-entering a recursive expression parser does not clone a
concrete type containing every intervening combinator layer. Without boxes at the
recursive/precedence boundaries, four levels of nested calls (`f(f(f(f(1))))`) overflowed a 2 MiB
test thread stack. Boxing does not establish a fixed nesting limit or prove that arbitrary nesting
cannot exhaust the stack. The grammar does not specify a portable maximum nesting depth.

## Testing

- **Unit tests** in `lexer.rs` and `parser.rs` cover individual grammar
  productions and the layout pass; `parser/module_tests.rs` covers the module
  syntax.
- **Lexer recovery** has three suites in `chl-parser/tests/lexer_recovery.rs`:
  - Each source with lexical errors under `chl-parser/tests/lexer_recovery/` has a `.tokens`
    golden holding its tokens, its lexical errors, the errors `parse_module` reports, and its
    statements' kinds. `CAMBRA_BLESS=1` rewrites the goldens.
  - Every `.cambra` file under the repository's `tests/` and `editors/` lexes with no error.
  - A seeded mutation fuzzer (`CAMBRA_FUZZ_SEED`, `CAMBRA_FUZZ_N`) checks the invariants under
    [Lexer recovery](#lexer-recovery) on mutated sources, and that `parse_module` reports the
    lexer's errors first.
- **Integration tests** in `tests/it/chl_parser_roundtrip.rs` parse
  representative CHL programs (joined comprehensions, defer/feed patterns,
  function definitions with `yield`, multi-line bracketed expressions, …) and
  assert the AST shape only at the level required to catch regressions.

Run with `cargo test -p chl-parser` for the unit tests and
`cargo test -p cambra --lib chl_parser_roundtrip::` for the integration tests.
