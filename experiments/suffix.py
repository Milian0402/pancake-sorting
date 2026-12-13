"""Checked four- and five-point suffix savings away from small run counts."""

import json, gzip, sys
from pathlib import Path
from functools import lru_cache

HOME = Path(__file__).resolve().parent
sys.path.insert(0, str(HOME / "base"))
import sort21 as engine
import exceptions_db
from finish import lift, shorten, certified, maximal_runs, key_and_lengths


@lru_cache(maxsize=3)
def table(name):
    with gzip.open(HOME / (name + ".json.gz"), "rt") as f:
        return json.load(f)


def endgame(p):
    runs = maximal_runs(p)
    if len(runs) > 1:
        key, sz = key_and_lengths(runs)
        moves = table("short").get(key)
        if moves is not None:
            return shorten(lift(moves, sz))
    return certified(p)


def suffix(p, required=5):
    """Use only with at least seven maximal runs and at least one block."""
    p = list(p)
    s, b, psi = engine.numbers(p)
    assert b >= 1 and s + b >= 7 and required in (4, 5)
    cap = (psi - required) // 13
    seq = []
    while True:
        s, b, w = engine.numbers(p)
        m = s + b
        if m <= 6:
            seq.extend(endgame(p))
            break
        budget = cap - len(seq)
        if (w - 3) // 13 <= budget:
            seq.extend(engine.certified(p))
            break
        if (13 * s + 17 * b - 2) // 8 <= budget:
            seq.extend(certified(p))
            break
        saving = w - 13 * budget - 12  # residue 3 or 4 requires a margin of 4 or 5
        assert saving in (4, 5)
        if (m, b) in ((10, 2), (14, 3), (10, 4), (14, 5)):
            k, sz = key_and_lengths(maximal_runs(p))
            v = exceptions_db.get("strong" if saving == 4 else "fifth", k)
            if v is not None:
                seq.extend(lift(v, sz))
                break
        p, moves = engine.engine().episode(p)
        seq.extend(moves)
    seq = shorten(seq)
    assert len(seq) <= cap
    return seq
