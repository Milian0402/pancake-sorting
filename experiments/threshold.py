"""Enumerate the exceptional inputs for a four- or five-point suffix saving."""

import sys, gzip, json
from pathlib import Path
from collections import Counter, defaultdict

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "base"))
from finish import key_and_lengths, maximal_runs
from replay21 import records
from verify21 import measure, unpack
import check_pancake as chk
from landings import gen, inflate
from verify import precursors


def dangerous(saving):
    table = json.load(gzip.open(HERE / "base" / "small.json.gz", "rt"))
    if saving == 5:
        table.update(json.load(gzip.open(HERE / "short.json.gz")))
    bad = defaultdict(list)
    for u in range(2, 7):
        for r in gen(u, u == 6):
            b = sum(len(a) > 1 for a in r)
            if not b:
                continue
            groups = maximal_runs(sum(r, []))
            cost = 4 if len(groups) == 1 else len(table[key_and_lengths(groups)[0]])
            if 21 * u + 7 * b - 13 * cost < saving:
                bad[u, b].append((cost, r))
    bad[1, 1].append((4, [[0, 1]]))
    return bad


def collect(rows, inv, saving):
    bad = dangerous(saving)
    print("Dangerous units", {k: len(v) for k, v in bad.items()}, flush=True)
    total = Counter()
    need = {}
    for s, w in rows:
        a, b, d = measure(s, w)
        c = a + b
        slack = 21 * a + 28 * b - 13 * d
        assert slack >= 0 and c >= 1
        if slack >= 24 + saving:
            continue
        parts, e = unpack(s)
        x, y = chk.counts(parts)
        for (u, l), bucket in bad.items():
            B = l + b
            m = u + c
            S = m - B
            if m < 7 or B < max(2, y) or S < x:
                continue
            psi = 21 * S + 28 * B
            cap = (psi - saving) // 13
            if psi % 13 != saving - 1 or (13 * S + 17 * B - 2) // 8 <= cap:
                continue
            if not any(d + cost > cap for cost, r in bucket):
                continue
            post = chk.replay(parts, e, w)
            for cost, r in bucket:
                if d + cost <= cap:
                    continue
                total["patterns"] += 1
                for rs in inv(parts, e, post, r):
                    assert len(rs) == m and sum(len(q) > 1 for q in rs) == B
                    k = key_and_lengths(rs)[0]
                    total[m, B] += 1
                    need[k] = min(cap, need.get(k, cap))
    print("Candidates", dict(total), "distinct", len(need), flush=True)
    return need


def original():
    return [(s, w) for s, w in records() if not chk.adjacent(*unpack(s))]


def test(plan, need):
    assert set(plan) == set(need)
    for k, c in need.items():
        t, free = json.loads(k)
        assert len(plan[k]) <= c
        for j in plan[k]:
            assert 1 <= j <= len(t)
            t[:j] = [abs(x) if abs(x) in free else -x for x in t[:j][::-1]]
        assert t == list(range(1, len(t) + 1))


if __name__ == "__main__":
    import argparse
    from exceptions_db import verify_all

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("saving", type=int, choices=[4, 5])
    parser.add_argument(
        "--output-order",
        action="store_true",
        help="use the alternative inverse enumeration",
    )
    args = parser.parse_args()
    rows = original()
    assert len(rows) == 99270
    need = collect(rows, inflate if args.output_order else precursors, args.saving)
    name = "strong" if args.saving == 4 else "fifth"
    verify_all(name, test, need)
    print("All exceptional plans verified.")
