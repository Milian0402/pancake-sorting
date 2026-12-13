"""Enumerate the order, repair, and ordinary proof obligations."""

from math import comb


def combine(a, b):
    if len(a) == 1:
        return a[0][1]
    m = len(a) // 2
    l = sum(x[0] for x in a[:m])
    r = sum(x[0] for x in a[m:])
    return f"(combine (a:={b}) (b:={l}) (c:={r})\n  {combine(a[:m], b)} {combine(a[m:], b + l)})"


def estimate(line):
    h, f, c = line.split(",")
    _u, w, _k = [ord(v) - 65 for v in h]
    n = f.count("A")
    ways = (
        1
        if w == 0
        else sum(
            comb(z + n - 1, z) * comb(z, y)
            for z in range(1, 5)
            for y in range(z + 1)
            if z * 8 + 2 * y == w
        )
    )
    return max(1, ways) * (len(c) + 2)


HEADER = """namespace Pancakes.Direct.Trio
set_option maxHeartbeats 0
set_option maxRecDepth 8192
"""


def rulesets(proof, data):
    rules = (data / "compact.txt").read_text().splitlines()
    for i in range((len(rules) + 71) // 72):
        p = proof / f"Direct/Checks/Rules{i:02}.lean"
        prev = "Direct.RuleBook" if i < 2 else f"Direct.Checks.Rules{i - 2:02d}"
        h = f"import {prev}\n" + HEADER
        base = 72 * i
        size = min(72, len(rules) - base)
        parts = []
        a = 0
        while a < size:
            e = a
            tot = 0
            while e < size and e - a < 10 and (e == a or tot + estimate(rules[base + e]) <= 460):
                tot += estimate(rules[base + e])
                e += 1
            name = f"part{i}_{a}"
            h += f"theorem {name} : audit {base + a} {e - a} := by decide +kernel\n"
            parts.append((e - a, name))
            a = e
        h += f"theorem part{i} : audit {base} {size} :=\n  {combine(parts, base)}\nend Pancakes.Direct.Trio\n"
        p.write_text(h)


def ordinary(directory):
    name = "Bodies"
    source = "Direct.Assemble"
    namespace = "Pancakes.Direct.Kernel"
    batches = 392
    lanes = 3
    base = directory / "Direct"
    folder = base / "Checks"
    folder.mkdir(exist_ok=True)
    names = []
    for i in range(batches):
        label = f"{name}{i:03d}"
        parent = source if i < lanes else names[i - lanes]
        body = f"""import {parent}
open {namespace}

set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_elab batch {i} {batches} 1000000
"""
        (folder / (label + ".lean")).write_text(body)
        names.append(f"Direct.Checks.{label}")


def build(source, output):
    ordinary(output)
    rulesets(output, source)
    s = (source / "Direct" / "OrderData.lean").read_text()
    checks = output / "Direct" / "Checks"
    groups = [
        u.strip().rstrip(",").removesuffix("]]") + ("]" if u.endswith("]]") else "")
        for u in s[s.index("def structures") : s.index("def due")].strip().splitlines()[1:]
    ]
    assert len(groups) == 29
    end = "end Pancakes.Direct.Trio\n"
    for i, g in enumerate(groups):
        name = f"Order{i:02d}"
        parent = "Direct.OrderData" if i < 2 else f"Direct.Checks.Order{i - 2:02d}"
        (checks / (name + ".lean")).write_text(
            f"import {parent}\n"
            + HEADER
            + f"theorem case{i} : checkedShape {g} := by decide +kernel\n"
            + end
        )
