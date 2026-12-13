"""Replays Lemma T and the randomized run player of notebook/randomized-run-game.md."""
from __future__ import annotations

import random
import shutil
import subprocess
from pathlib import Path

import pytest

from unit_game import all_block_phase, atom_word, finish_cyclic_run, runs

ROOT = Path(__file__).resolve().parents[1]


def tadj(a, b, n):
    return (a - b) % n in (1, n - 1)


def run_list(S, n):
    out, cur = [], [S[0]]
    for a, b in zip(S, S[1:]):
        if tadj(a, b, n):
            cur.append(b)
        else:
            out.append(cur)
            cur = [b]
    out.append(cur)
    return out


def glue_available(S, n):
    top, x = set(run_list(S, n)[0]), S[0]
    pos = {v: i for i, v in enumerate(S)}
    for y in ((x + 1) % n, (x - 1) % n):
        k = pos[y]
        if y not in top and k > 0 and not tadj(S[k - 1], y, n):
            return True
    return False


def is_trap(S, n, ui):
    R = run_list(S, n)
    u = R[ui]
    run_of = {v: i for i, r in enumerate(R) for v in r}
    for w in ((u[-1] + 1) % n, (u[-1] - 1) % n):
        if w in u:
            continue
        W = R[run_of[w]]
        if len(W) < 2 or (W[0] if run_of[w] < ui else W[-1]) != w:
            return False
    return True


def test_lemma_T():
    rng = random.Random(7)
    checks = 0
    for _ in range(300):
        n = rng.choice([8, 12, 20, 40])
        S = rng.sample(range(n), n)
        for _ in range(rng.randint(0, 3 * n)):
            R = run_list(S, n)
            k = rng.choice([sum(len(r) for r in R[:i]) for i in range(1, len(R) + 1)])
            if k >= 2:
                S = S[:k][::-1] + S[k:]
        R = run_list(S, n)
        if len(R) < 2:
            continue
        ends = [sum(len(r) for r in R[:i + 1]) for i in range(len(R))]
        for i in range(len(R)):
            T = S[:ends[i]][::-1] + S[ends[i]:]
            assert glue_available(T, n) == (not is_trap(S, n, i))
            checks += 1
        assert sum(is_trap(S, n, i) for i in range(len(R))) <= 2 * sum(len(r) >= 2 for r in R)
    assert checks > 2000


@pytest.fixture(scope="module")
def run_game(tmp_path_factory):
    compiler = shutil.which("cc")
    if compiler is None:
        pytest.skip("a C compiler is required")
    out = tmp_path_factory.mktemp("rg") / "run_game"
    subprocess.run([compiler, "-O2", "-std=c11", str(ROOT / "src" / "run_game.c"), "-o", str(out),
                    "-lm"], check=True)
    return out


def test_randomized_plays_sort(run_game):
    rng = random.Random(21)
    for _ in range(25):
        n = rng.choice([10, 20, 40, 80])
        P = rng.sample(range(n), n)
        who = rng.choice(['rgr', 'rgt'])
        out = subprocess.run([str(run_game), 'tape', f'{who}_{rng.randint(1, 99)}'] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        best, t, r = int(out[1]), int(out[5]), int(out[7])
        cuts = [int(x) for x in out[9:]]
        Q = list(P)
        for k in cuts:
            Q = Q[:k][::-1] + Q[k:]
        assert len(runs(Q, n)) == r and t + 2 * r == best
        p2, R = all_block_phase(atom_word([('B', list(s)) for s in runs(Q, n)], n), Q)
        S = list(P)
        for k in cuts + p2 + finish_cyclic_run(R):
            S = S[:k][::-1] + S[k:]
        assert S == list(range(n))
