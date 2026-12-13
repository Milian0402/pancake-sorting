"""Compile the archived 18/11 solutions to a small concrete matcher.

Usage: python3 make_cases.py path/to/published_18_11_certificate.txt.gz > cases.inc
Only the pinned archive is supported. Requires Python 3.10+ and no packages.
"""

import gzip
import hashlib
import itertools
import re
import sys
from pathlib import Path

DIGEST = "2803b31bab51d5748047374bd5944cf6848d9b0f3246da1add2385573c81b982"


def cases(path):
    data = gzip.decompress(Path(path).read_bytes())
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("Unexpected case file")
    for section in data.decode("ascii").strip().split("\n\n"):
        title, *states, score = section.splitlines()
        name = title.strip("()")
        assert len(states) == int(re.search(r"f: (\d+)", score)[1]) + 1
        yield name, states


def tokens(state):
    return state.replace("|", " ").split()


def compile_one(name, states):
    # Every name is a maximal run. A gap may contain zero or more spectators.
    parts = tokens(states[0])
    runs = [x for x in parts if x != "_"]
    assert parts[-1] == "_" and len(runs) <= 12
    location = {
        x: (i, int(j != 0)) for i, t in enumerate(runs) for j, x in enumerate(t) if x.isupper()
    }
    bonds = [
        (a, location[chr(ord(x) + 1)])
        for x, a in location.items()
        if chr(ord(x) + 1) in location and location[chr(ord(x) + 1)][0] != a[0]
    ]
    touches = []
    i = 0
    for a, b in itertools.pairwise(parts):
        if a != "_":
            if b != "_":
                touches.append((i, i + 1))
            i += 1
    # Bind the top and the two anchor runs in stack order. Their types and
    # the two outside neighbor relations are already known from Algorithm A.
    x = int(name[0])
    first, second = {3: "AC", 8: "AD", 9: "DA"}[x]
    order = [0, location[first][0], location[second][0]]
    assert order[0] < order[1] < order[2]
    assert runs[0] == ("B" if x == 3 else "B~C")
    assert all(
        runs[location[z][0]].endswith(z) and ("~" in runs[location[z][0]]) == (z != "D")
        for z in [first, second]
    )
    assert sum(a[0] == 0 or b[0] == 0 for a, b in bonds) == 2
    bonds = [(a, b) for a, b in bonds if a[0] and b[0]]
    path = []
    while len(order) != len(runs):
        # Extend an already matched run by physical contact or a target edge.
        choices = []
        for j, i in enumerate(order):
            for a, b in touches:
                if i == a and b not in order:
                    choices.append(((0 if j == 1 else 1, j, 0), b, 0, j, (a, b)))
                if i == b and a not in order:
                    choices.append(((2, j, 1), a, 1, j, (a, b)))
            for e in bonds:
                for (a, sa), (b, sb) in (e, e[::-1]):
                    if i == a and b not in order:
                        choices.append(
                            ((3 + int(len(runs[i]) == 1), j, sa), b, 2 + sb, j * 2 + sa, e)
                        )
        _, v, op, src, edge = min(choices)
        (touches if op < 2 else bonds).remove(edge)
        lo = order.index(max(i for i in order if i < v))
        hi = order.index(min((i for i in order if i > v), default=-1)) if v < max(order) else 255
        path.append((op, src, lo, hi, int("~" in runs[v])))
        order.append(v)

    def endp(arg):
        i, s = arg
        return 2 * order.index(i) + s

    checks = [(0, 2 * order.index(a) + 1, 2 * order.index(b)) for a, b in touches]
    checks += [(1, endp(a), endp(b)) for a, b in bonds]
    # Original tokens own lengths given by differences of physical ranks.
    # A symbolic reversal permutes tokens and a contraction joins two tokens.
    # Keep these lengths even when a physical flip creates an extra adjacency.
    terms = []
    i = 0
    for part in parts:
        if part == "_":
            lo, hi = endp((i - 1, 1)), (24 if i == len(runs) else endp((i, 0)))
        else:
            lo, hi = endp((i, 0)), endp((i, 1))
            i += 1
        terms.append([(hi, 1), (lo, -1)])
    cuts = []
    for before, after in itertools.pairwise(states):
        k = len(before.split("|")[0].split())
        assert len(terms) == len(tokens(before)) and 0 < k <= len(terms)
        coeff = [0] * 25
        for term in itertools.chain.from_iterable(terms[:k]):
            coeff[term[0]] += term[1]
        coeff[0] = 0
        assert all(abs(a) <= 1 for a in coeff)
        cuts.append(
            tuple(sum(1 << i for i, c in enumerate(coeff) if c == sign) for sign in (1, -1))
        )
        terms[:k] = terms[k - 1 :: -1]
        if len(terms) != len(tokens(after)):
            terms[k - 1 : k + 1] = [terms[k - 1] + terms[k]]
        assert len(terms) == len(tokens(after))
    return (x, int(name[2])), path, checks, cuts


def emit_rows(rows, n_inputs, n_rules, heading):
    groups, nodes, steps, rules, tests, masks, names = {}, [], [], [], [], [], []
    count = 0
    for name, states in rows:
        count += 1
        if name == "9-1c-p" or len(name) == 1:
            continue  # induction, or a direct GP case
        (x, y), path, checks, cuts = compile_one(name, states)
        node = groups.setdefault(10 * x + y, {})
        for edge in path:
            node = node.setdefault(edge, {})
        node.setdefault(None, []).append((name, checks, cuts))
    assert count == n_inputs

    def flatten(node):
        index = len(nodes)
        nodes.append(None)
        outgoing = [(*e, flatten(target)) for e, target in node.items() if e is not None]
        leaves = node.get(None, [])
        nodes[index] = (len(steps), len(outgoing), len(rules), len(leaves))
        steps.extend(outgoing)
        for name, checks, cuts in leaves:
            names.append(name)
            rules.append((len(tests), len(checks), len(masks), len(cuts)))
            tests.extend(checks)
            masks.extend(cuts)
        return index

    root = [flatten(groups[k]) if k in groups else -1 for k in range(100)]
    assert len(names) == n_rules and max(map(len, [nodes, steps, rules, tests, masks])) < 65535
    print("//", heading)
    print("constexpr int groups[] = {", ",".join(map(str, root)), "};")
    for typename, var, entries in [
        ("Node", "nodes", nodes),
        ("Step", "steps", steps),
        ("Rule", "rules", rules),
        ("Test", "checks", tests),
        ("Mask", "cuts", masks),
    ]:
        print("constexpr", typename, var + "[] = {")
        for row in entries:
            print("{" + ",".join(map(str, row)) + "},")
        print("};")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable validation when compiling the case table")
    emit_rows(
        cases(sys.argv[1]), 2296, 2289, f"Numerical decision table derived from SHA256 {DIGEST}"
    )
