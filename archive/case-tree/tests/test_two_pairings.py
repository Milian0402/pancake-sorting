"""Replays the proved statements and the stored numbers of notebook/two-pairings.md."""
from __future__ import annotations

import json
import random
import shutil
import subprocess
from pathlib import Path

import pytest

from unit_game import (all_block_phase, atom_word, complete_sort, finish_cyclic_run, hunter_nu,
                       runs)

ROOT = Path(__file__).resolve().parents[1]
SUMMARY = ROOT / 'data' / 'unit_game' / 'two_pairings_summary.json'


def apply(S, word):
    S = list(S)
    for k in word:
        S = S[:k][::-1] + S[k:]
    return S


def compile_tool(tmp_path_factory, name):
    compiler = shutil.which("cc")
    if compiler is None:
        pytest.skip("a C compiler is required")
    out = tmp_path_factory.mktemp(name) / name
    subprocess.run([compiler, "-O2", "-std=c11", str(ROOT / "src" / f"{name}.c"), "-o", str(out),
                    "-lm"], check=True)
    return out


@pytest.fixture(scope="module")
def campaign(tmp_path_factory):
    return compile_tool(tmp_path_factory, "unit_game_campaign")


@pytest.fixture(scope="module")
def run_game(tmp_path_factory):
    return compile_tool(tmp_path_factory, "run_game")


def batch_flips(r):
    """Chunk counts of the batching word (section 4)."""
    if r == 1:
        return [1, 3, 2]
    ks = [2 * r - 1, 2 * r + 1, 2 * r]
    for j in range(r - 1):
        ks += [2 * r + 1 - j, 2 * r - 1 - j]
    return ks


def test_batching_identity():
    for r in range(1, 8):
        st = [('A0', 1)]
        for i in range(1, r + 1):
            st += [(f'X{i}', 1), (f'A{i}', 1)]
        for k in batch_flips(r):
            st = [(a, -s) for a, s in reversed(st[:k])] + st[k:]
        want = [f'X{r}'] + [f'A{i}' for i in range(r, -1, -1)] + [f'X{i}' for i in range(1, r)]
        assert [a for a, _ in st] == want and all(s == 1 for _, s in st)
        assert len(batch_flips(r)) == 2 * r + 1


def test_run_bound_on_run_game_plays(run_game):
    """Theorem R: after any play prefix, Theorem 2.1 on the runs plus at most 4 flips sorts."""
    rng = random.Random(5)
    for _ in range(40):
        n = rng.choice([8, 10, 16, 24, 40])
        P = rng.sample(range(n), n)
        for who in ('greedy', 'lookH4', 'group2_0', 'group3_1'):
            out = subprocess.run([str(run_game), 'tape', who] + [str(x) for x in P],
                                 capture_output=True, text=True, check=True).stdout.split()
            best, nu0, t, r = int(out[1]), float(out[3]), int(out[5]), int(out[7])
            cuts = [int(x) for x in out[9:]]
            Q = apply(P, cuts)
            assert len(runs(Q, n)) == r and len(cuts) == t and t + 2 * r == best
            assert nu0 == hunter_nu(P)
            p2, R = all_block_phase(atom_word([('B', list(s)) for s in runs(Q, n)], n), Q)
            assert len(p2) <= 2 * r
            assert apply(P, cuts + p2 + finish_cyclic_run(R)) == list(range(n))


def test_second_pairing_words_sort_the_original_stack(campaign):
    """Corollary R.1: the unit-game word for P + 1 also takes P to one cyclic run."""
    summary = json.loads(SUMMARY.read_text())
    for row in summary['stacks'][:6]:
        P = row['stack']
        n = len(P)
        Q = [(v + 1) % n for v in P]
        out = subprocess.run([str(campaign), 'validate'], input=' '.join(map(str, Q)) + '\n',
                             capture_output=True, text=True, check=True).stdout
        line = next(x for x in out.splitlines() if x.split()[0] == 'attach3').split()
        debt, cuts = int(line[1]), [int(x) for x in line[2:]]
        res = complete_sort(Q, cuts)
        assert res['debt'] == debt
        pre = res['word'][:res['phase1'] + res['phase2']]
        R = apply(P, pre)
        assert len(runs(R, n)) == 1
        word = pre + finish_cyclic_run(R)
        assert apply(P, word) == list(range(n))
        assert len(word) <= hunter_nu(Q) + debt + 4


def test_stored_debts_under_both_pairings(campaign):
    summary = json.loads(SUMMARY.read_text())
    for row in summary['stacks']:
        P = [str(x) for x in row['stack']]
        for who, (a, b) in row['debts'].items():
            got_a = int(subprocess.run([str(campaign), 'play', who] + P, capture_output=True,
                                       text=True, check=True).stdout)
            got_b = int(subprocess.run([str(campaign), 'play', 'alt:' + who] + P,
                                       capture_output=True, text=True, check=True).stdout)
            assert (got_a, got_b) == (a, b), (row['name'], who)


def test_batch8_plays_are_unit_game_plays(campaign):
    summary = json.loads(SUMMARY.read_text())
    for row in summary['stacks'][:4]:
        P = row['stack']
        out = subprocess.run([str(campaign), 'tape', 'batch8'] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        debt, cuts = int(out[1]), [int(x) for x in out[7:]]
        assert complete_sort(P, cuts)['debt'] == debt
