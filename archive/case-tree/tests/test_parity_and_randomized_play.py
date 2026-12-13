"""Replays the lemmas and the randomized player of notebook/parity-and-randomized-play.md."""
from __future__ import annotations

import random
import shutil
import subprocess
from collections import Counter
from pathlib import Path

import pytest

from attach_strategy import choose3
from unit_game import complete_sort, initial_units, outer_neighbour, physical, unit_flip

ROOT = Path(__file__).resolve().parents[1]


def extremal(stack, n):
    pos = {v: i for i, v in enumerate(stack)}
    return {v: int((pos[(v - 1) % n] < pos[v]) == (pos[(v + 1) % n] < pos[v])) for v in range(n)}


def test_join_bit_at_block_tops():
    """Lemma P1: the outer neighbour of the top value is a top end iff it is not extremal."""
    rng = random.Random(4)
    seen = Counter()
    for _ in range(120):
        n = rng.choice([12, 16, 24, 40])
        units = initial_units(rng.sample(range(n), n))
        stats = Counter()
        while any(k == 'F' for k, _ in units):
            if units[0][0] == 'B':
                seg = units[0][1]
                q = outer_neighbour(seg, seg[0], n)
                c = extremal(physical(units), n)
                assert c[seg[0]] == 1
                kind, sq = next(u for u in units if q in u[1])
                if kind == 'B' and len(sq) < n:
                    assert (sq[0] == q) == (c[q] == 0) and (sq[-1] == q) == (c[q] == 1)
                    seen[c[q]] += 1
            word, _ = choose3(units, n, stats)
            for f in word:
                units = unit_flip(units, f(units), n)
    assert seen[0] > 50 and seen[1] > 50


def test_bit_moves_only_at_one_sided_values():
    """Lemma P2: a prefix flip toggles c(v) exactly when v and exactly one neighbour are in the prefix."""
    rng = random.Random(6)
    for _ in range(3000):
        n = rng.randint(4, 30)
        S = rng.sample(range(n), n)
        k = rng.randint(1, n)
        before, after = extremal(S, n), extremal(S[:k][::-1] + S[k:], n)
        inside = set(S[:k])
        for v in range(n):
            one = v in inside and (((v - 1) % n in inside) != ((v + 1) % n in inside))
            assert (before[v] != after[v]) == one


@pytest.fixture(scope="module")
def campaign(tmp_path_factory):
    compiler = shutil.which("cc")
    if compiler is None:
        pytest.skip("a C compiler is required")
    out = tmp_path_factory.mktemp("campaign") / "unit_game_campaign"
    subprocess.run([compiler, "-O2", "-std=c11", str(ROOT / "src" / "unit_game_campaign.c"),
                    "-o", str(out), "-lm"], check=True)
    return out


def test_rand3_plays_are_unit_game_plays(campaign):
    rng = random.Random(5)
    for _ in range(20):
        n = rng.choice([12, 20, 40, 80])
        P = rng.sample(range(n), n)
        for seed in (1, 2):
            out = subprocess.run([str(campaign), 'tape', f'rand3_{seed}'] + [str(x) for x in P],
                                 capture_output=True, text=True, check=True).stdout.split()
            debt, cuts = int(out[1]), [int(x) for x in out[7:]]
            assert complete_sort(P, cuts)['debt'] == debt


def test_ends8_plays_are_unit_game_plays(campaign):
    rng = random.Random(8)
    for _ in range(10):
        n = rng.choice([20, 40, 80])
        P = rng.sample(range(n), n)
        out = subprocess.run([str(campaign), 'tape', 'ends8'] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        debt, cuts = int(out[1]), [int(x) for x in out[7:]]
        assert complete_sort(P, cuts)['debt'] == debt


def test_positions_without_well_oriented_pairs():
    """Lemma S1: with no well-oriented pair, every upper block faces with its top value,
    and each block is upper in at most one pair; all-block positions then face away."""
    from attach_strategy import well_oriented_pairs
    from unit_game import tadj
    rng = random.Random(9)
    checked = 0

    def pairs(units, n):
        blocks = [(i, s) for i, (k, s) in enumerate(units) if k == 'B']
        out = []
        for x, (a, A) in enumerate(blocks):
            for b, W in blocks[x + 1:]:
                if len(set(A) | set(W)) == n:
                    continue
                for ea in {A[0], A[-1]}:
                    for eb in {W[0], W[-1]}:
                        if tadj(ea, eb, n) and (outer_neighbour(A, ea, n) == eb):
                            out.append((a, A, ea, b, W, eb))
        return out

    for _ in range(150):
        n = rng.choice([12, 16, 24, 40])
        units = initial_units(rng.sample(range(n), n))
        stats = Counter()
        while True:
            if not well_oriented_pairs(units, n):
                ps = pairs(units, n)
                uppers = Counter()
                for a, A, ea, b, W, eb in ps:
                    assert ea == A[0]                  # the upper block faces with its top value
                    uppers[a] += 1
                    if all(k == 'B' for k, _ in units):
                        assert eb == W[-1]             # all-block: the lower faces with its bottom value
                assert all(v <= 1 for v in uppers.values())
                checked += len(ps)
            if not any(k == 'F' for k, _ in units):
                break
            word, _ = choose3(units, n, stats)
            for f in word:
                units = unit_flip(units, f(units), n)
    assert checked > 100


def durable_pairs(units, n):
    """{(frozenset upper, frozenset lower): class} for target-consecutive blocks standing
    directly on top of each other."""
    out = {}
    for i in range(len(units) - 1):
        (ku, U), (kl, L) = units[i], units[i + 1]
        if ku != 'B' or kl != 'B' or len(set(U) | set(L)) == n:
            continue
        for ue, uk in ((U[0], 'T'), (U[-1], 'B')):
            for le, lk in ((L[0], 'T'), (L[-1], 'B')):
                if outer_neighbour(U, ue, n) == le:
                    out[(frozenset(U), frozenset(L))] = uk + lk
    return out


def test_landings_never_separate_durable_pairs():
    """Lemma D1 on every plain landing (drop exactly 1) of attach3 plays."""
    from unit_game import unit_nu, unit_of
    rng = random.Random(13)
    checked = 0
    for _ in range(120):
        n = rng.choice([16, 24, 40, 60])
        units = initial_units(rng.sample(range(n), n))
        stats = Counter()
        while any(k == 'F' for k, _ in units):
            word, tag = choose3(units, n, stats)
            for f in word:
                k = f(units)
                if (k < len(units) and units[0][0] == 'F' and units[k][0] == 'F'
                        and units[k][1][0] == units[0][1][0] ^ 1):
                    before = durable_pairs(units, n)
                    inside = {frozenset(s) for _, s in units[:k]}
                    nu = unit_nu(units)
                    after_units = unit_flip(units, k, n)
                    if nu - unit_nu(after_units) == 1:
                        after = durable_pairs(after_units, n)
                        new_block = frozenset((units[0][1][0], units[k][1][0]))
                        for (U, L), c in before.items():
                            if U in inside and L in inside:
                                swap = {'BB': 'TT', 'TT': 'BB', 'TB': 'TB'}[c]
                                assert after.get((L, U)) == swap
                            else:
                                assert after.get((U, L)) == c
                        fresh = [key for key in after if key not in before and key[::-1] not in before]
                        assert len(fresh) <= 2 and all(new_block in key for key in fresh)
                        checked += 1
                units = unit_flip(units, k, n)
    assert checked > 500


def test_parking_plays_are_unit_game_plays(campaign):
    rng = random.Random(12)
    for _ in range(15):
        n = rng.choice([12, 20, 40, 80])
        P = rng.sample(range(n), n)
        out = subprocess.run([str(campaign), 'tape', 'park:rand3_3'] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        debt, cuts = int(out[1]), [int(x) for x in out[7:]]
        assert complete_sort(P, cuts)['debt'] == debt
