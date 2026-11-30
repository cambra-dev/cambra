# Reading execution order and readiness in CHL

CHL orders operations by their dependencies. A use of a value names its dependency directly.
A call can also introduce an ordering dependency through a mutable variable or an exception.
A consumer of a collection can depend on one element, a snapshot, or the collection's completion.
This draft proposes ways to expose those distinctions in source and diagnostics.
[Current ordering rules](chl-spec.md#85-ordering-and-concurrency)

## Loop headers

A loop header could infer, check, or impose source-position order. The unkeyed spellings are
provisional.

| Proposed header | Contract |
| --- | --- |
| `for x in xs:` | Infer order from the body's effects, as today. |
| `unordered for x in xs:` | Check that the body requires no source-position order. |
| `ordered for x in xs:` | Run iterations in source-position order. Require orderable positions. |
| `for x in xs ordered per key(x):` | Preserve source-position order among iterations with equal keys. |

Consider a loop whose only statement is `f(x)`. If `f` appends to a feed, the checked unordered
form accepts the call. If `f` writes an induction variable bound outside the loop or can raise out
of the iteration, the check fails. The diagnostic can name the call and the effect. An unmarked
loop in a generic function retains its conditional ordering requirement.
[Ordered loops](chl-spec.md#ordered-loops)

If each iteration runs a transaction updating the same Cell, the checked unordered form still
admits either commit order. The ordered form would let a reservation handler give the last item
to the first eligible request in arrival order. As in Chapel, permission for iterations to overlap
leaves the runtime free to execute them sequentially.
[Chapel's `forall`](https://chapel-lang.org/docs/language/spec/data-parallelism.html#the-forall-statement)

### Source-position order per key

```python
for req in requests ordered per req.sku:
    with begin():
        inventory::reserve(req.sku, req.qty)
```

The key expression groups iterations by equality. The source supplies the order within each
group. Suppose requests arrive as A₁, B₁, A₂, where the letter is the SKU. A₁'s reservation
precedes A₂'s. The header leaves B₁ unordered relative to both A requests.
Transactions for different SKUs that touch the same Cell can still serialize in either order.

The proposed check rejects a body that requires source-position order across keys. For example,
incrementing an ordinary counter declared outside the loop would order all iterations, including
when a helper performs the increment. The diagnostic would name the write that requires that
stronger order.

## Mark a call that can raise

The proposed expression `try validate(req)` marks a call whose capabilities admit an escaping
exception. The existing `try:` and `except` blocks handle exceptions. At a higher-order call, the
instantiated callback capabilities determine whether the call needs the marker.
[CHL exceptions](chl-spec.md#exceptions) · [Swift error handling](https://docs.swift.org/swift-book/LanguageGuide/ErrorHandling.html)

```python
accepted = enabled and try validate(req)
```

If `enabled` is false, the expression yields false even if validation would raise or would wait
indefinitely. If validation raises, its exception follows the enclosing handler rules. A handler
inside the iteration can catch it there. An exception escaping the iteration orders the loop.

## Surface ordering between sibling expressions

One candidate check rejects sibling arguments or operands when their effects require written
order. Suppose `reserve` writes the inventory Cell and `remaining` reads it in the same
transaction. In `make_receipt(reserve(sku), remaining(sku))`, the comma hides which stock value
goes on the receipt. A diagnostic could point to the write and the read and suggest naming each
result in a separate statement.

```python
with begin():
    reservation = reserve(sku)
    left = remaining(sku)
    receipt = make_receipt(reservation, left)
```

The check concerns ordinary sibling expressions. In `k in m.keys() and m[k]! > 0`, the left
operand establishes that the lookup is valid. The syntax of `and`, `or`, and conditional
expressions already identifies which operand selects the next one. A skipped operand need never
produce a value and contributes no effects. Independent pure work may still overlap. The sibling
check would apply within each operand. Whether to make it a lint or a language rule is open.
[Evaluation order](chl-spec.md#evaluation-order-is-unspecified) · [Short-circuiting](chl-spec.md#35-short-circuit-not-and-or)

An alternative under consideration is a `where` block of freely reorderable equations. All
dependencies within it would be visible as uses of names. A reader would still have to trace those
names to find what a result needs. It is open whether that guarantee warrants another body form.
[Lustre equations](https://www-verimag.univ-grenoble-alpes.fr/The-Lustre-Programming-Language-and.html)

## Collection bounds and the availability of a result

A collection's cardinality and its completion answer different questions. An input that admits
at most one element can remain silent indefinitely. An unbounded input can supply a witness for
membership on its first arrival. The proposed analysis tracks boundedness and explains what must
happen for a particular result to become available.

| Result | What can settle it? |
| --- | --- |
| `k in keys` | A matching key establishes presence. A final domain excluding the key establishes absence. |
| `False and (k in keys)` | The first operand settles the expression immediately. |
| A final sum of deposit amounts | Every contributing amount must be available and the set of contributions complete. |
| A balance at a transaction cutoff | Only deposits before the cutoff contribute. Later deposits can continue to arrive. |

The ledger example restricts deposits to the transaction's cutoff before summing them. An editor
query or CLI diagnostic for the reply could identify that cutoff. For an unrestricted sum it
could explain that the reply waits for the deposit endpoint to finish. The same condition should
be traceable through a helper call.
[Ledger program](../tests/programs/ledger_balance/program.cambra) ·
[Membership readiness](chl-spec.md#membership-expressions-decided) · [Absence at a cut](chl-spec.md#absence-at-a-cut-open)

### Which waits are errors?

General termination is undecidable. A diagnostic can still distinguish a proved impossibility,
a sufficient condition such as end-of-input, and a case the analysis cannot settle.

- A required reply unconditionally needs a final sum, and the source contract keeps deposits open
  for the service's lifetime. Rejecting proved non-termination would flag the reply.
- A batch command prints a sum at end-of-input. Its dependency on EOF can be stated even when
  the environment decides whether EOF arrives.
- An interface promises a reply once its declared inputs are available. Requiring a proof at
  that boundary would also reject an implementation whose additional wait cannot be ruled out.

The policy is open. Requiring proof everywhere could reject useful computations. Rejecting only
proved impossibilities admits some waits that never finish. A third option accepts unknowns in
ordinary code and requires proof where an interface promises progress. A cardinality bound alone
would be insufficient evidence for that promise. Beam requires a suitable window or trigger
where a grouping operation consumes an unbounded collection.
[Beam's rule for grouping an unbounded collection](https://beam.apache.org/documentation/programming-guide/#groupbykey-and-unbounded-pcollections)
