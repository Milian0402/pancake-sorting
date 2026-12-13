"""Role of the shorter plans in the second enumeration."""

import gzip
import json
from threshold import HERE, gen
from finish import apply, key_and_lengths, maximal_runs, lift
from verify import stretch

t = json.load(gzip.open(HERE / "short.json.gz", "rt"))
original = json.load(gzip.open(HERE / "base/small.json.gz", "rt"))
assert t.keys() <= original.keys()
checked = set()
for m in range(2, 7):
    for r in gen(m):
        k = key_and_lengths(r)[0]
        if k not in t:
            continue
        plan = t[k]
        assert len(plan) < len(original[k])
        for p in (sum(r, []), stretch(r)):
            key, sz = key_and_lengths(maximal_runs(p))
            assert key == k
            assert apply(p, lift(plan, sz)) == list(range(len(p)))
        checked.add(k)
assert checked == t.keys()
print(len(t), "shorter endings checked at both lengths")
