# Programs

A program prints its last expression. Edit the program and run it again.

```python run
orders = [
    (customer="ada", qty=3),
    (customer="bo", qty=10),
    (customer="ada", qty=1),
]
[sum([o.qty for o in g]) for g in groupby(orders, \o -> o.customer)]
```

```text output
{"ada": 4, "bo": 10}
```

## Refinements

A parameter's type can carry a predicate. The compiler proves every call satisfies it.

```python run id=discount
def percent_off(price: Int, pct: {Int where 0 <= _ and _ <= 100}) => Int:
    price * (100 - pct) // 100

percent_off(200, 10)
```

The program above prints:

```text output
180
```

<!-- try: Discount by 150% | percent_off(200, 10) => percent_off(200, 150) -->

```text error try
refinement
```

<!-- try: Discount by 100% | percent_off(200, 10) => percent_off(200, 100) -->

```text output try
0
```

## Standard input

`stdin()` is a source with one element per line.

```python run
commands = [c for c in stdin() if c != ""]
total := 0
for c in commands:
    if c == "inc":
        total += 1
    elif c == "dec":
        total -= 1
total
```

```text stdin
inc
inc
dec
inc
```

```text output
2
```

## A refused program

There is no `return`. The last expression of a body is its value.

```python run
def sign(n: Int) => Int:
    if n < 0:
        return -1
    1

sign(-4)
```

```text error
last statement must be a bare expression
```

## Several files

A program of several files is one group. The block marked `root` is the file that runs. A module
that another file imports can be checked on its own.

```python check name=pricing.cambra group=shop
pub type Money = Int

pub def Money::plus_fee(self, fee: Int) => Money:
    Money::new(self.extract() + fee)
```

```text output
module pricing
pub type Money = Int
pub Money::plus_fee: (Money, Int) => Money
```

```python run name=main.cambra group=shop root
import pricing use Money

Money::new(100).plus_fee(5).extract()
```

```text output
105
```

<!-- try: Raise the fee | plus_fee(5) => plus_fee(50) -->

## Not running yet

`while` is decided and not implemented:

```python direction
n := 10
while n > 0:
    n -= 3
n
```

A fragment is shown for discussion and never runs:

```python fragment
for req in reserve_route::requests:
    sku = req.body()
```

Other languages are shown as code:

```bash
cambra check pricing.cambra
```

Back to the [index](README.md), or on to [services](02-services.md#a-service).
