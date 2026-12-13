"""Build-time refinements for incomplete concrete matches in the 2009 comparison.

Each row starts with a compound configuration. Explore one additional
target contact and possible empty physical gaps. Only include the row
if its word pays for itself using the 18/11 potential. No benchmark inputs
or timings are read. The resulting table is separate from the archive.
"""

from itertools import combinations, pairwise, product

from make_cases import emit_rows


def base_rows():
    # In x-1, the block or singleton at the first anchor is followed by I.
    # H is the singleton neighbor of I. Put H in each available region.
    # The 8-1a region already has its own unconditional archived word.
    anchors = {3: ("B", "~A", "~C"), 8: ("B~C", "~A", "D"), 9: ("B~C", "D", "~A")}
    for x, pos in product(anchors, (1, 3, 4)):
        if (x, pos) == (8, 1):
            continue
        top, first, last = anchors[x]
        row = [top, first, "I", last]
        row.insert(pos, "H")
        tokens = [top]
        for run in row[1:]:
            if run != "I":
                tokens.append("_")
            tokens.append(run)
        yield f"{x}-1", (*tokens, "_")
    # Include the 8-1b placement where the next singleton G after B~C
    # already neighbors H, and the 8-8c placement with I~J after ~A.
    yield "8-1", ("B~C", "G", "_", "~A", "I", "_", "H", "_", "D", "_")
    yield "8-8", ("B~C", "_", "K", "_", "~A", "I~J", "_", "~H", "_", "D", "_")


def neighbors(p):
    for i, t in enumerate(p):
        if t.startswith("~"):
            yield (*p[:i], "S" + t, *p[i + 1 :]), "T"
    for start, end in ("HG", "GF", "IJ", "DE", "KL"):
        if start in p and not any(end in t for t in p):
            yield p, end


def extensions(p):
    yield p
    for q, letter in neighbors(p):
        for i, t in enumerate(q):
            if t.startswith("~"):
                yield (*q[:i], letter + t, *q[i + 1 :])
            if t == "_":
                for run in (letter, letter + "~", "~" + letter):
                    yield (*q[:i], "_", run, *q[i:])
    # D may itself neighbor H or I. Rename the H,I pair to encode that edge.
    if "D" in p and "I" in p and "G" not in p:
        for i, h in ("EF", "FE"):
            yield tuple(i if x == "I" else h if x == "H" else x for x in p)


def touches(p):
    """Specialize only unsolved placements by making more runs touch."""
    gaps = [i for i, x in enumerate(p[:-1]) if x == "_"]
    solved = []
    for count in range(len(gaps) + 1):
        for subset in combinations(gaps, count):
            if any(t.issubset(subset) for t in solved):
                continue
            row = tuple(t for i, t in enumerate(p) if i not in subset)
            if any(linked(a[-1], b[0]) for a, b in pairwise(row)):
                continue  # These two runs would already be joined.
            word = find_word(row)
            if word:
                solved.append(set(subset))
                yield states(row, word)


def linked(a, b):
    return a.isupper() and b.isupper() and abs(ord(a) - ord(b)) == 1


def budget(root):
    # Even merging every connected component into one run cannot pay
    # for more turns than this. Isolated runs and spectators cancel out.
    components = list(range(len(root)))

    def find(i):
        while components[i] != i:
            i = components[i]
        return i

    for i, run in enumerate(root):
        for j in range(i):
            if any(abs(a - b) == 1 for a in run for b in root[j]):
                components[find(i)] = find(j)
    groups = {}
    for i, (a, b) in enumerate(root):
        groups.setdefault(find(i), []).append(18 if a == b else 24)
    return sum(sum(g) - 24 for g in groups.values() if len(g) > 1) // 11


def find_word(parts):
    # An unknown endpoint or intervening interval never earns a join.
    def label(c):
        return ord(c) if c.isupper() else 0

    root = tuple((label(t[0]), label(t[-1])) for t in parts)
    seen = {}

    def visit(row, left, surplus):
        if seen.get(row, 0) >= left or len(seen) >= 50000:
            return None
        seen[row] = left
        l, r = row[0]
        # At most 24 - 11 points of surplus per remaining flip.
        for j, (u, v) in enumerate(row[1:], 1):
            if abs(l - u) != 1:
                continue
            balance = surplus + 13 - 6 * ((l == r) + (u == v))
            if balance >= 0:
                return (j,)
            if balance + 13 * (left - 1) < 0:
                continue
            new = tuple((s, b) for b, s in reversed(row[1:j])) + ((r, v),) + row[j + 1 :]
            if word := visit(new, left - 1, balance):
                return (j, *word)
        if surplus - 11 + 13 * (left - 1) >= 0:
            for j in range(1, len(row) + 1):
                if (j < len(row) and abs(l - row[j][0]) == 1) or (j == 1 and l == r):
                    continue
                new = tuple((s, b) for b, s in reversed(row[:j])) + row[j:]
                if word := visit(new, left - 1, surplus - 11):
                    return (j, *word)
        return None

    return visit(root, min(10, budget(root)), 0)


def states(parts, path):
    """Reconstruct symbolically and check payment independently before encoding."""

    def value(p):
        return sum(24 if "~" in t else 18 for t in p if t != "_")

    sequence = []
    row = list(parts)
    for k in path:
        assert 1 <= k <= len(row)
        sequence.append(" ".join(row[:k]) + "| " + " ".join(row[k:]))
        row[:k] = [t[::-1] for t in reversed(row[:k])]
        if k < len(row) and linked(row[k - 1][-1], row[k][0]):
            row[k - 1 : k + 1] = [row[k - 1][0] + "~" + row[k][-1]]
    sequence.append(" ".join(row))
    assert 0 < len(path) <= 10 and value(parts) - value(row) >= 11 * len(path)
    return sequence


def generate():
    for name, row in base_rows():
        for placement in extensions(row):
            for sequence in touches(placement):
                yield name, sequence


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable validation when generating refinements")
    emit_rows(
        generate(), 577, 577, "Supplementary concrete cases, generated by make_refinements.py"
    )
