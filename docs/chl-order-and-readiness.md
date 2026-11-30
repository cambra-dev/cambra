# Proposed CHL ordering and completion rules

## Loop order

| Loop header (unkeyed spellings provisional) | Rule |
| --- | --- |
| `for x in xs:` | Infer whether the body requires source-position order, as today. |
| `unordered for x in xs:` | Reject a body that requires source-position order, including through a call. |
| `ordered for x in xs:` | Run iterations in source-position order. Require orderable positions. |
| `for req in requests ordered per req.sku:` | Preserve source-position order within each group of equal SKUs. Reject a body that requires source-position order across groups. |

If requests arrive as A₁, B₁, A₂, keyed by SKU, `ordered per` puts A₁ before A₂. B₁ may reserve
stock before, between, or after them. Incrementing a shared induction variable would require order
across SKUs. Updating a shared Cell in a transaction allows either commit order across SKUs.

## Calls that can raise

Require `try` at a call that can raise, including through a callback. In
`enabled and try validate(req)`, validation can raise only when `enabled` is true.
The exception propagates to the enclosing matching `except`.

## Order between arguments and operands

Flag sibling arguments or operands whose effects require written order. Inside one transaction,
if `reserve(sku)` writes the stock that `remaining(sku)` reads, write the calls as separate
statements before passing their results to `make_receipt`.

Allow the selection dependencies expressed by `and`, `or`, and conditionals. In
`k in m.keys() and m[k]! > 0`, the guard establishes that the lookup is valid. Check ordinary
arguments and operands within each branch. Whether a violation is a lint or an error is open.

## Collection boundedness and completion

Track whether a collection is bounded and what input a result needs to become available.
An input limited to one element can stay silent forever. Membership can establish presence on the
first match in an unbounded collection. Establishing absence requires a final domain.

### Which waits are errors?

A final sum over all deposits waits for the deposit source to finish. A balance at a transaction
cutoff requires only the deposits before that cutoff. The choice of checking policy is open.

- Require proof that every demanded result becomes available under its input assumptions.
- Reject a wait only when the compiler proves the demanded result can never become available.
- Require proof at interfaces that promise a result under stated conditions. Allow unknown waits
  elsewhere.
