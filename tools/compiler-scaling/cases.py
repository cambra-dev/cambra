"""Generate compiler workloads with one independent dimension varied per series."""
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Case:
    name: str
    axis: str
    variant: str
    size: int
    phase: str
    file: Path
    tier: str
    timeout_s: int
    rss_mib: int


def sequence(n, dependent, export=False):
    lines = ["x0 = 0"]
    lines += [f"x{i} = x{i - 1} + 1" if dependent else f"x{i} = {i}" for i in range(1, n + 1)]
    lines.append(f"pub result = x{n}" if export else f"x{n}")
    return "\n".join(lines)


def boxed(depth, reads):
    lines = ["type Bag = List(Int)", "def f(k):", "    b0 = Bag::new(box([v * k for v in [1, 2]]))"]
    for i in range(1, depth + 1):
        below = f"b{i - 1}.extract()"
        more = f" + sum({below})" * (reads - 1)
        lines.append(f"    b{i} = Bag::new(box([x + 1{more} for x in {below}]))")
    lines += [f"    [z + 1 for z in b{depth}.extract()]", "sum(f(1))"]
    return "\n".join(lines)


def call_dag(depth, fanout, annotated):
    arg = "x: Int" if annotated else "x"
    ret = " => Int" if annotated else ""
    lines = [f"def f0({arg}){ret}:", "    x + 1"]
    for i in range(1, depth + 1):
        lines += [f"def f{i}({arg}){ret}:", "    " + " + ".join([f"f{i - 1}(x)"] * fanout)]
    lines.append(f"f{depth}(1)")
    return "\n".join(lines)


def instantiations(n, distinct):
    lines = ["def id(x):", "    x"]
    for i in range(n):
        field = f"k{i}" if distinct else "k"
        lines.append(f"a{i} = id((v=1, {field}=2)).v")
    lines.append(" + ".join(f"a{i}" for i in range(n)))
    return "\n".join(lines)


def binder_width(n):
    args = ", ".join(f"a{i}" for i in range(n))
    values = ", ".join("1" for _ in range(n))
    return f"def f({args}):\n    a0\nf({values})"


def product_width(n):
    values = ", ".join(str(i) for i in range(n))
    return f"def id(x):\n    x\nid(({values})).0"


def family(depth):
    sig = "(K, V: K => Type, g: (k: K) |=> V(k)) => Int requires forall (k: K) V(k) <: _ |=> Int:"
    lines = ["def f0" + sig, "    sum([sum([x for x in grp]) for grp in g])"]
    for i in range(1, depth + 1):
        lines += [f"def f{i}" + sig, f"    f{i - 1}(g) + f{i - 1}(g)"]
    lines.append(f"f{depth}([box([1, 2]), box([3])])")
    return "\n".join(lines)


def higher_order(depth, effect, fanout=2):
    lines = ["stock: Cell(Int) := 0", "def work(n: Int):"]
    lines += ["    with begin():", "        stock := stock + n"] if effect else ["    ()"]
    lines += ["def a0(f, x):", "    f(x)"]
    for i in range(1, depth + 1):
        # Each call but the last is a discarded statement, which `_ =` states.
        lines += [f"def a{i}(f, x):"] + [f"    _ = a{i - 1}(f, x)"] * (fanout - 1)
        lines += [f"    a{i - 1}(f, x)"]
    lines.append(f"a{depth}(work, 1)")
    return "\n".join(lines)


def raises(n):
    lines = ["def f0(x):", "    raise x"]
    for i in range(1, n + 1):
        lines += [f"def f{i}(x):", f"    f{i - 1}(x)"]
    lines += ["y = try:", f"        f{n}(3)", "    except Int as e:", "        e + 1", "y"]
    return "\n".join(lines)


def filters(depth):
    expr = "[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]"
    for i in range(1, depth + 1):
        expr = f"[x for x in {expr} if x > {i}]"
    return f"sum({expr})"


def module_root(n, topology):
    if topology == "chain":
        return f"import m{n - 1}\npub result = m{n - 1}::f(1)"
    imports = "\n".join(f"import m{i}" for i in range(n))
    result = " + ".join(f"m{i}::f(1)" for i in range(n))
    return f"{imports}\npub result = {result}"


def generate(repo: Path, directory: Path) -> list[Case]:
    cases = directory / "cases"
    rows: list[Case] = []

    def add(axis, variant, size, source, phases=("infer",), tier="core", limit=25):
        name = f"{axis}-{variant}-{size}"
        file = cases / name / "program.cambra"
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(source.strip() + "\n", encoding="utf-8")
        for phase in phases:
            rows.append(Case(f"{name}-{phase}", axis, variant, size, phase, file, tier, limit, 3500))

    def tier(extended):
        return "extended" if extended else "core"

    for n in (25, 100, 400, 800):
        for dependent in (False, True):
            phases = ("infer", "pre-infer", "inline", "planning") if n == 400 else ("infer",)
            add("sequence_length", "dependent" if dependent else "independent", n,
                sequence(n, dependent), phases, tier(n == 800), limit=35)
    for n in (100, 400, 800, 1600):
        add("module_sequence", "dependent_export", n, sequence(n, True, True),
            ("check",), tier(n >= 800), limit=45)

    for depth in (0, 1, 2, 3, 4):
        phases = ("infer", "planning", "pre-infer") if depth == 2 else ("infer",)
        add("collection_depth", "two_reads", depth, boxed(depth, 2), phases, tier(depth == 4))
    for reads in (1, 3, 4, 6):
        add("collection_fanout", "depth2", reads, boxed(2, reads), tier=tier(reads >= 4))
    for depth in (1, 3):
        for reads in (1, 3):
            add("collection_interaction", f"reads{reads}", depth, boxed(depth, reads), tier="extended")

    for depth in (2, 4, 6, 8):
        for annotated in (True, False):
            phases = ("infer", "planning") if depth == 4 else ("infer",)
            add("call_depth", "annotated" if annotated else "generic", depth,
                call_dag(depth, 2, annotated), phases, tier(depth == 8))
    for n in (1, 3, 4):
        add("call_fanout", "generic_depth4", n, call_dag(4, n, False))

    for n in (1, 8, 32, 64):
        for distinct in (True, False):
            add("instantiation_count", "distinct_shapes" if distinct else "same_shape", n,
                instantiations(n, distinct), tier=tier(n == 64))

    for n in (2, 8, 32, 128):
        add("structural_width", "binder_arity", n, binder_width(n), tier=tier(n == 128))
        add("structural_width", "product_width", n, product_width(n), tier=tier(n == 128))

    for depth in (0, 1, 2, 3):
        add("family_depth", "bounded", depth, family(depth), tier=tier(depth == 3), limit=30)

    for depth in (0, 1, 3, 5):
        for effect in (True, False):
            add("higher_order_depth", "transaction" if effect else "pure", depth,
                higher_order(depth, effect), tier=tier(depth == 5))
    for effect in (True, False):
        for fanout in (1, 2, 3):
            add("higher_order_fanout", "transaction" if effect else "pure", fanout,
                higher_order(1, effect, fanout), tier=tier(fanout == 3), limit=20)

    # Isolate the transactional write from higher-order inference.
    add("transaction_control", "direct", 1, """stock: Cell(Int) := 0
def work(n: Int):
    with begin():
        stock := stock + n
work(1)""")
    for label, code in (
        ("top_write", "with begin():\n    stock := 1"),
        ("top_update", "with begin():\n    stock := stock + 1"),
        ("function_write", "def work(n: Int):\n    with begin():\n        stock := n\nwork(1)"),
        ("declaration_only", "await_final(stock)"),
    ):
        add("transaction_control", label, 1, "stock: Cell(Int) := 0\n" + code, limit=15)

    for depth in (1, 3, 6):
        add("raise_depth", "generic_chain", depth, raises(depth), tier=tier(depth == 6))
    for depth in (2, 4, 8):
        add("filter_depth", "nested", depth, filters(depth), tier=tier(depth == 8))

    for n in (2, 8, 32):
        tests = " and ".join(f"_ >= {-i}" for i in range(n))
        add("refinement_width", "conjunction", n, f"def f(x: {{Int where {tests}}}) => Int:\n    x\nf(1)",
            tier=tier(n == 32), limit=20)
        value = "0"
        for i in range(n):
            value = f"({i} if x == {i} else {value})"
        add("branch_width", "conditional", n, f"def f(x):\n    {value}\nf(1)",
            tier=tier(n == 32), limit=20)
    for n in (2, 3, 5):
        generators = " ".join(f"for x{i} in [1, 2, 3]" for i in range(n))
        guards = " ".join(f"if x{i} == x0" for i in range(1, n))
        add("join_width", "equal_keys", n, f"sum([x0 {generators} {guards}])",
            ("infer", "planning"), tier(n == 5), limit=20)

    for topology in ("chain", "breadth"):
        for n in (2, 8, 24):
            add("module_topology", topology, n, module_root(n, topology),
                ("check",), tier(n >= 8), limit=30)
            module_dir = cases / f"module_topology-{topology}-{n}"
            for i in range(n):
                if topology == "chain" and i:
                    text = f"import m{i - 1}\npub def f(x: Int) => Int:\n    m{i - 1}::f(x) + 1\n"
                else:
                    text = "pub def f(x: Int) => Int:\n    x + 1\n"
                (module_dir / f"m{i}.cambra").write_text(text, encoding="utf-8")

    for name in ("generator_pipeline", "join_then_groupby", "polymorphic", "groupby_filtered_rollup"):
        source = (repo / "tests" / "programs" / name / "program.cambra").read_text(encoding="utf-8")
        add("fixture", name, 1, source, ("infer", "planning"))

    return rows
