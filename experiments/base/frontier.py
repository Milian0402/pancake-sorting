"""Sensitivity of the supplied plans to a change in linear weights.
No result here is needed by the 21/13 sorter.
"""

import check_pancake as chk
from verify21 import measure, state, key, unpack
from replay21 import records
from collections import Counter
import gzip, json
from finish import HOME


def verify8(s, v):
    if v == "impossible":
        assert chk.adjacent(*unpack(s))
    elif isinstance(v, list):
        a, b, d = measure(s, v)
        assert a + b >= 1 and d >= 1 and 8 * a + 11 * b >= 5 * d
    elif "gap" in v:
        for k, q in chk.peek(s, v["gap"], v["side"]):
            verify8(q, v[k])
    else:
        qs = chk.observe(s, v["observe"])
        assert {key(q) for q in qs} == v["children"].keys()
        for q in qs:
            verify8(q, v["children"][key(q)])


def run():
    h = Counter()
    bad = Counter()
    for s, w in records():
        if chk.adjacent(*chk.unpack(s)):
            continue
        a, b, d = measure(s, w)
        h[a, b, d] += 1
        if 8 * a + 11 * b < 5 * d:
            bad[key(s)] += 1
    print("Total nonexcluded words", sum(h.values()))
    print(
        "Tight for 21/13",
        [(k, v) for k, v in sorted(h.items()) if 21 * k[0] + 28 * k[1] == 13 * k[2]],
    )
    for A, B, C in [(29, 39, 18), (8, 11, 5)]:
        deficits = Counter(
            {(s, b, d): n for (s, b, d), n in h.items() if A * s + B * b < C * d}
        )
        print((A, B, C), "deficits", sum(deficits.values()), sorted(deficits.items()))
    with gzip.open(HOME / "next8.json.gz", "rt") as f:
        trial = json.load(f)
    assert bad.keys() == trial.keys()
    left = Counter()
    for k, v in trial.items():
        s = state(k)
        if v is None:
            left[len(s[1])] += 1
        else:
            verify8(s, v)
    print(
        "8/5 distinct shortfalls",
        len(bad),
        "repaired",
        len(bad) - sum(left.values()),
        "remaining",
        sum(left.values()),
    )
    print("Remaining by number of known links", sorted(left.items()))


if __name__ == "__main__":
    run()
