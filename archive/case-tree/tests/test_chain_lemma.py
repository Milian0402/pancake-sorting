"""Small reruns for research/2026-11-10-chain-lemma: chains of glues after a restart.

The C and C++ programs are rebuilt and run on their small cases; the explicit patterns of the note are
replayed with a separate Python implementation.
"""
from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'research' / '2026-11-10-chain-lemma' / 'src'
DATA = ROOT / 'research' / '2026-11-10-chain-lemma' / 'data'

pytestmark = pytest.mark.skipif(shutil.which('cc') is None or shutil.which('c++') is None,
                                reason='needs a C and a C++ compiler')


def build(tmp_path, name):
    src = SRC / name
    out = tmp_path / src.stem
    if src.suffix == '.cpp':
        cmd = ['c++', '-O2', '-std=c++17', '-o', str(out), str(src)]
    else:
        cmd = ['cc', '-O2', '-o', str(out), str(src), '-lm']
    subprocess.run(cmd, check=True, capture_output=True)
    return out


def run(exe, *args, stdin=None, ok=(0,)):
    r = subprocess.run([str(exe), *map(str, args)], input=stdin, capture_output=True, text=True)
    assert r.returncode in ok, r.stderr
    return r.stdout


# ---------- an independent chain evaluator ----------

def best_chain(stack, cyclic, dirt_above=None, lo=None, hi=None, cap=12):
    """Best value of a glue-only chain from the top. Values outside [lo, hi] do not exist; a top that has
    such a neighbour counts as an escape (returns None). dirt_above: value of the pancake under the old top.
    The search stops once a chain reaches cap, so results below cap are exact."""
    n = len(stack)
    lo = min(stack) if lo is None else lo
    hi = max(stack) if hi is None else hi

    def adj(a, b):
        return (a - b) % n in (1, n - 1) if cyclic else abs(a - b) == 1

    best = 0

    def go(p, acc):
        nonlocal best
        best = max(best, acc)
        if best >= cap:
            return False
        te = 0
        while te + 1 < n and adj(p[te], p[te + 1]):
            te += 1
        if te == n - 1:
            return False
        top = p[0]
        for w in (top + 1, top - 1):
            if cyclic:
                w %= n
            elif w < lo or w > hi:
                return True                       # the chain leaves the tile
            if te > 0 and w == p[1]:
                continue
            if w == dirt_above:
                continue
            q = p.index(w)
            if adj(p[q - 1], p[q]):
                continue
            wsingle = not (q + 1 < n and adj(p[q], p[q + 1]))
            gain = 1 if (te == 0 and wsingle) else (7 if (te == 0 or wsingle) else 13)
            if go(p[:q][::-1] + p[q:], acc + gain):
                return True
            if best >= cap:
                return False
        return False

    escaped = go(list(stack), 0)
    return None if escaped else best


def test_pattern_with_old_top_is_worth_three():
    # after the restart: 1 6 3 0 5 2 # 4, the old top # sits directly above 4
    assert best_chain([1, 6, 3, 0, 5, 2, 4], cyclic=False, dirt_above=4) == 3
    # the same seven pancakes without the old top are not a trap: a chain pays or leaves the tile
    free = best_chain([1, 6, 3, 0, 5, 2, 4], cyclic=False)
    assert free is None or free >= 12


def test_cyclic_15_bad_views_replay():
    rows = [list(map(int, line.split())) for line in (DATA / 'cyclic15_bad_views.txt').read_text().splitlines() if line.strip()]
    assert len(rows) == 22
    values = sorted(best_chain(r, cyclic=True) or 0 for r in rows)
    assert values == [7] * 8 + [11] * 14
    for r in rows:                                   # every other restart point pays
        for i in range(1, 15):
            if (r[0] - r[(i + 1) % 15]) % 15 in (1, 14) and i + 1 < 15:
                continue
            assert (best_chain(r[:i + 1][::-1] + r[i + 1:], cyclic=True) or 0) >= 12


def test_chainmin_small(tmp_path):
    exe = build(tmp_path, 'chainmin.c')
    for n, stacks in ((9, 4106), (10, 38274), (11, 393410)):
        out = run(exe, n, 0)
        assert f'n={n} stacks={stacks}' in out
        assert not any(line.strip().startswith(f'best={b} ') for line in out.splitlines() for b in range(12))
    out = run(exe, 11, 0, 1000)                      # exact minimum at 11 pancakes is 12
    assert '  best=12 : 2' in out


def test_closed_tiles_small(tmp_path):
    exe = build(tmp_path, 'tiletrap2.c')
    least = {}
    for m in (9, 10):
        vals = []
        for first in range(m):
            out = run(exe, m, first, 0, 40)
            assert 'traps=0' in out
            if 'minbest=' in out:
                vals.append(int(out.split('minbest=')[1].split()[0]))
        least[m] = min(vals)
    assert least == {9: 37, 10: 31}


def test_tiledirt_agrees(tmp_path):
    exe = build(tmp_path, 'tiledirt.c')
    assert 'with dirt 3 at 1 6 3 0 5 2 4 (dirt above 4)' in run(exe, 7)
    out = run(exe, 9)
    assert 'without dirt 37' in out and 'with dirt 3' in out


def test_symbolic_search_small(tmp_path):
    exe = build(tmp_path, 'badviews.cpp')
    assert 'U=3 nodes=49 win leaves=25 bad views=0' in run(exe, 3, 0, 'nobot')
    assert 'U=4 nodes=975 win leaves=564 bad views=0' in run(exe, 4, 0, 'nobot')
    assert 'U=3 nodes=2369 win leaves=1369 bad views=0' in run(exe, 3, 0)
