"""Replays the gap potential and the repair player of notebook/gap-potential.md."""
from __future__ import annotations

import json
import os
import random
import shutil
import subprocess
from pathlib import Path

import pytest

from unit_game import all_block_phase, atom_word, finish_cyclic_run, runs

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data' / 'unit_game' / 'repair_attacks.json'


def g(L):
    return 0 if L <= 0 else (L - 1) // 2


def test_gap_potential_steps():
    """Lemma G: how one glue changes good + sum of g over the gaps."""
    for L in range(3, 120):
        end = 1 + g(L - 1) - g(L)
        assert end == (1 if L % 2 == 0 else 0)
        for j in range(1, L - 1):
            d = 1 + g(j) + g(L - 1 - j) - g(L)
            assert d == (-1 if L % 2 == 1 and j % 2 == 0 else 0)
        for i in range(2, L - 1):           # a single value with two single neighbours
            assert max(1 + g(j) + g(L - 1 - j) - g(L) for j in (i - 1, i)) == 0
        assert 1 + g(1) + g(L - 2) - g(L) == 0   # the forced split next to a long run
    for L in range(1, 200):
        assert g(L) >= (L - 2) / 2


def abstract_value(N, p):
    """The gap game: the adversary picks the position, the player keeps the parity with
    probability p (p = 1: the parity rule; p = 1/2: no preference in odd gaps)."""
    V = [0.0] * (N + 1)
    for L in range(3, N + 1):
        best = min(1 + V[L - 1], 1 + V[1] + V[L - 2], 1 + (V[L - 1] + V[1] + V[L - 2]) / 2)
        for i in range(2, L - 1):
            a, b = V[i - 1] + V[L - i], V[i] + V[L - 1 - i]
            if L % 2:
                opt, bad = (a, b) if (i - 1) % 2 else (b, a)
                val = p * opt + (1 - p) * bad
            else:
                val = (a + b) / 2
            best = min(best, 1 + val)
        V[L] = best
    return V


def test_abstract_gap_game():
    V = abstract_value(200, 1.0)
    assert all(abs(V[L] - g(L)) < 1e-9 for L in range(201))
    W = abstract_value(400, 0.5)
    assert 0.39 < W[400] / 400 < 0.40


@pytest.fixture(scope="module")
def run_game(tmp_path_factory):
    compiler = shutil.which("cc")
    if compiler is None:
        pytest.skip("a C compiler is required")
    out = tmp_path_factory.mktemp("gp") / "run_game"
    subprocess.run([compiler, "-O2", "-std=c11", str(ROOT / "src" / "run_game.c"), "-o", str(out),
                    "-lm"], check=True)
    return out


def tadj(a, b, n):
    return (a - b) % n in (1, n - 1)


def gap_pieces(S, n, e):
    """Unglued value-edges to the left and right of the unglued edge e inside its gap."""
    pos = {v: i for i, v in enumerate(S)}
    glued = lambda f: abs(pos[f % n] - pos[(f + 1) % n]) == 1
    left = right = 0
    while left < n - 1 and not glued(e - left - 1):
        left += 1
    while left + right < n - 1 and not glued(e + right + 1):
        right += 1
    return left, right


def test_repair_plays(run_game):
    """Replays repair plays: they never cut inside a run, sort after Theorem 2.1, the counts
    agree, wasted flips are at most bad glues plus uncharged flips (Theorem 1), and the
    parity players lose potential only at repairs."""
    rng = random.Random(11)
    for _ in range(60):
        n = rng.choice([8, 12, 20, 40, 80])
        P = rng.sample(range(n), n)
        mode = rng.choice(range(10))
        out = subprocess.run([str(run_game), 'reptape', str(mode), str(rng.randint(1, 99))] +
                             [str(x) for x in P], capture_output=True, text=True, check=True).stdout.split()
        good, bad, waste, unch = int(out[1]), int(out[3]), int(out[5]), int(out[7])
        cuts = [int(x) for x in out[11:]]
        S, cg, cb, cw, split_loss = list(P), 0, 0, 0, 0
        r0 = len(runs(S, n))
        for k in cuts:
            assert k == n or not tadj(S[k - 1], S[k], n)          # a run boundary
            r = len(runs(S, n))
            if k < n and tadj(S[0], S[k], n):
                a, b = S[0], S[k]
                e = a if (b - a) % n == 1 else b
                left, right = gap_pieces(S, n, e)
                L = left + right + 1
                if L >= 3:
                    cg += 1
                    if L < n and 1 + g(left) + g(right) - g(L) < 0:
                        split_loss += 1
                else:
                    cb += 1
            S = S[:k][::-1] + S[k:]
            r2 = len(runs(S, n))
            assert r2 in (r, r - 1)
            cw += r2 == r
        assert len(runs(S, n)) == 1
        assert (cg, cb, cw) == (good, bad, waste)
        if mode in (4, 5):
            assert split_loss == 0
        assert waste <= bad + unch + 1
        assert len(cuts) == r0 - 1 + waste
        p2, R = all_block_phase(atom_word([('B', list(s)) for s in runs(S, n)], n), S)
        T = list(P)
        for k in cuts + p2 + finish_cyclic_run(R):
            T = T[:k][::-1] + T[k:]
        assert T == list(range(n))
        assert len(cuts) + len(p2) + len(finish_cyclic_run(R)) <= 2 * (r0 - 1) - good + unch + 6


def test_stored_attack_table(run_game):
    data = json.loads(DATA.read_text())
    for name, mode in [('against_mode4', '4'), ('against_mode4', '5'), ('against_mode3', '3'),
                       ('random_200', '2')]:
        P = [str(x) for x in data['stacks'][name]]
        out = subprocess.run([str(run_game), 'repstat', mode, str(data['seeds'])] + P,
                             capture_output=True, text=True, check=True).stdout
        bound = float(out.split('bound ')[1].split()[0])
        flips = float(out.split('flips ')[1].split()[0])
        row = data['table'][name][mode]
        assert (bound, flips) == (row['bound'], row['flips'])


def sum_g(S, n):
    pos = {v: i for i, v in enumerate(S)}
    glued = [abs(pos[v] - pos[(v + 1) % n]) == 1 for v in range(n)]
    if not any(glued):
        return 0
    start, total, L = glued.index(True), 0, 0
    for i in range(1, n + 1):
        if not glued[(start + i) % n]:
            L += 1
        else:
            total += g(L)
            L = 0
    return total


def test_never_losing_plays(run_game):
    """Section 8: replays plays of the never-losing player, recomputes every step value of
    Phi = glues - wasted flips + sum of g, and checks t = 2 (r_0 - 1) - Phi_end, that Phi
    did not decrease, and the resulting bound on a complete sort."""
    rng = random.Random(4)
    stacks = [rng.sample(range(n), n) for n in (9, 16, 24, 40, 60) for _ in range(3)]
    for P in stacks:
        n = len(P)
        out = subprocess.run([str(run_game), 'nltape', '6', str(rng.randint(1, 50))] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        losses, cuts = int(out[1]), [int(x) for x in out[7:]]
        S, r0 = list(P), len(runs(P, n))
        phi = sum_g(S, n)
        fresh = r0 == n                  # no adjacencies: Phi is counted from the first glue on
        phi0 = None if fresh else phi
        for k in cuts:
            assert k == n or not tadj(S[k - 1], S[k], n)
            glue = k < n and tadj(S[0], S[k], n)
            before = sum_g(S, n)
            S = S[:k][::-1] + S[k:]
            phi += (1 + sum_g(S, n) - before) if glue else -1
            if phi0 is None:
                assert glue
                phi0 = phi
        assert len(runs(S, n)) == 1
        assert len(cuts) == 2 * (r0 - 1) - phi
        if losses == 0:
            assert phi >= phi0
            p2, R = all_block_phase(atom_word([('B', list(s)) for s in runs(S, n)], n), S)
            f = len(cuts) + len(p2) + len(finish_cyclic_run(R))
            assert f <= 2 * (r0 - 1) - phi0 + 6
            assert 2 * (r0 - 1) - phi0 <= 1.5 * n + 1


def test_small_stuck_positions_have_short_non_losing_repairs(run_game):
    """Every stack of 8 pancakes whose top is stuck has a sequence of at most 4 flips at run
    boundaries, ending with a glue, whose values add up to at least 0."""
    out = subprocess.run([str(run_game), 'exhaustsafe', '8', '6'], capture_output=True, text=True,
                         check=True).stdout
    assert 'n=8 stuck stacks by the least D: 1:0 2:312 3:44 4:2 5:0 6:0 >6:0' in out


def test_k_safe_plays(run_game):
    """Section 8: plays of the K-safe player (K = 8) replayed as complete sorting words; when no
    stuck position failed K-safety, the potential lost at most (r_0 - 1)/8 + 3 points."""
    rng = random.Random(8)
    for n in (12, 20, 30, 50):
        P = rng.sample(range(n), n)
        out = subprocess.run([str(run_game), 'kstape', '3', '8', str(rng.randint(1, 50))] +
                             [str(x) for x in P], capture_output=True, text=True, check=True).stdout.split()
        unsafe, cuts = int(out[5]), [int(x) for x in out[7:]]
        S, r0 = list(P), len(runs(P, n))
        phi = sum_g(S, n)
        phi0 = None if r0 == n else phi
        for k in cuts:
            assert k == n or not tadj(S[k - 1], S[k], n)
            glue = k < n and tadj(S[0], S[k], n)
            before = sum_g(S, n)
            S = S[:k][::-1] + S[k:]
            phi += (1 + sum_g(S, n) - before) if glue else -1
            if phi0 is None:
                phi0 = phi
        assert len(runs(S, n)) == 1 and len(cuts) == 2 * (r0 - 1) - phi
        if unsafe == 0:
            assert phi >= phi0 - (r0 - 1) / 8 - 3


def test_small_stuck_stacks_are_8_safe(run_game):
    out = subprocess.run([str(run_game), 'exhaustksafe', '9', '8', '16'], capture_output=True,
                         text=True, check=True).stdout
    assert 'n=9 K=8 depth=16: 2158 stuck stacks, 0 not K-safe' in out



def glue_available(S, n):
    R = runs(S, n)
    top, x = set(R[0]), S[0]
    pos = {v: i for i, v in enumerate(S)}
    for y in ((x + 1) % n, (x - 1) % n):
        k = pos[y]
        if y not in top and k > 0 and not tadj(S[k - 1], y, n):
            return True
    return False


def presentation(S, n):
    """After a glue: 1 if the top run is long and its top value's outer neighbour is the top of
    another long run (the junction glues next), 2 if that neighbour is the bottom (stalled)."""
    R = runs(S, n)
    top = list(R[0])
    if len(top) < 2 or len(R) == 1:
        return 0
    x = S[0]
    w = next(y for y in ((x + 1) % n, (x - 1) % n) if y not in top)
    W = next(list(r) for r in R if w in r)
    if len(W) < 2:
        return 0
    return 1 if W[0] == w else 2


def test_coin_bound(run_game):
    """Section 9, Theorem C: in a repair play, counted from the first glue on for a stack
    without adjacencies, the step values add up to at least
    (natural junction presentations) - (stalled ones) - (glues worth -1) - 1."""
    rng = random.Random(10)
    for _ in range(40):
        n = rng.choice([12, 20, 40, 80])
        P = rng.sample(range(n), n)
        mode = rng.choice([3, 5, 7, 9, 13, 14, 15, 16, 17])
        out = subprocess.run([str(run_game), 'reptape', str(mode), str(rng.randint(1, 99))] +
                             [str(x) for x in P], capture_output=True, text=True, check=True).stdout.split()
        cuts = [int(x) for x in out[11:]]
        S = list(P)
        fresh = len(runs(P, n)) == n
        total = nat = stall = minus = lone = 0
        for i, k in enumerate(cuts):
            glue = k < n and tadj(S[0], S[k], n)
            before = sum_g(S, n)
            if glue:
                a, b = S[0], S[k]
                e = a if (b - a) % n == 1 else b
                left, right = gap_pieces(S, n, e)
                L = left + right + 1
                if 3 <= L < n and 1 + g(left) + g(right) - g(L) < 0:
                    minus += 1
            S = S[:k][::-1] + S[k:]
            if glue:
                if not (fresh and i == 0):
                    total += 1 + sum_g(S, n) - before
                pr = presentation(S, n)
                nat += pr == 1
                stall += pr == 2
                R = runs(S, n)
                if len(R) > 1 and len(R[0]) == 1 and not glue_available(S, n):
                    lone += 1              # a single value on top with no glue (section 11)
            else:
                total -= 1
        assert len(runs(S, n)) == 1
        assert total >= nat - stall - lone - minus - 1, (mode, n, total, nat, stall, lone, minus)


def test_coin_can_be_biased(run_game):
    """Section 9: on the stack grown against it, the parity player (mode 5) stalls at almost
    every junction presentation."""
    data = json.loads(DATA.read_text())
    P = [str(x) for x in data['stacks']['coin_against_mode5']]
    out = subprocess.run([str(run_game), 'repstat', '5', '16'] + P, capture_output=True, text=True,
                         check=True).stdout
    line = next(x for x in out.splitlines() if x.startswith('junction presentations')).split()
    natural, stalled = float(line[5]), float(line[7].rstrip(";"))
    assert stalled > 10 * natural


def test_restart_coin_stays_fair(run_game):
    """Section 10: on the stack grown against the random-restart player, fresh seeds keep
    stalled - natural + stuck single values below 0.1 per pancake."""
    data = json.loads(DATA.read_text())
    P = [str(x) for x in data['stacks']['coin_against_mode13']]
    out = subprocess.run([str(run_game), 'repstat', '13', '32'] + P, capture_output=True, text=True,
                         check=True, env={**os.environ, 'SEEDOFF': '1000'}).stdout.splitlines()
    pres = next(x for x in out if x.startswith('junction presentations')).split()
    natural, stalled = float(pres[5]), float(pres[7].rstrip(';'))
    lone = float(next(x for x in out if x.startswith('random restarts')).split('values ')[1].split(';')[0].rstrip(')'))
    assert stalled - natural + lone < 0.1


def test_first_exposure_multiplicity():
    """Section 11, Lemma I: from any position, a run is brought to the top by the first glue after
    a wasted flip at a run boundary for at most four (flip, glue option) pairs."""
    rng = random.Random(12)
    worst = 0
    for _ in range(300):
        n = rng.choice([8, 12, 20, 30])
        S = rng.sample(range(n), n)
        for _ in range(rng.randint(0, 2 * n)):
            R = runs(S, n)
            ends = [sum(len(r) for r in R[:i + 1]) for i in range(len(R))]
            k = rng.choice([e for e in ends if e >= 2] or [n])
            S = S[:k][::-1] + S[k:]
        R = runs(S, n)
        ends = [sum(len(r) for r in R[:i + 1]) for i in range(len(R))]
        count = {}
        for k in ends:
            if k < 2 or (k < n and tadj(S[0], S[k], n)):
                continue                                    # not a wasted flip
            T = S[:k][::-1] + S[k:]
            top, pos = set(runs(T, n)[0]), {v: i for i, v in enumerate(T)}
            for y in {(T[0] + 1) % n, (T[0] - 1) % n}:
                j = pos[y]
                if y in top or j == 0 or tadj(T[j - 1], y, n):
                    continue
                U = T[:j][::-1] + T[j:]
                E = frozenset(runs(U, n)[0])
                count[E] = count.get(E, 0) + 1
        if count:
            worst = max(worst, max(count.values()))
    assert 3 <= worst <= 4


def test_untouched_partner_decides_the_outcome():
    """Section 12: if neither the restart nor the glue after it moved the partner run, the first
    junction presentation is natural exactly when the partner end was its run's top before."""
    from restart_analysis import first_presentation, flip as rflip, options, restarts
    rng = random.Random(13)
    checked = 0
    for _ in range(200):
        n = rng.choice([12, 20, 30])
        S = rng.sample(range(n), n)
        for _ in range(rng.randint(n, 3 * n)):
            R = runs(S, n)
            ends = [sum(len(r) for r in R[:i + 1]) for i in range(len(R))]
            S = rflip(S, rng.choice([e for e in ends if e >= 2] or [n]))
        for k1 in restarts(S, n):
            T = rflip(S, k1)
            for k2 in options(T, n):
                res = first_presentation(S, n, k1, k2)
                if res is None or not res[1]:
                    continue
                U = rflip(T, k2)
                x = U[0]
                top = set(runs(U, n)[0])
                w = next(v for v in ((x + 1) % n, (x - 1) % n) if v not in top)
                W0 = next(list(r) for r in runs(S, n) if w in r)
                assert (res[0] == 'natural') == (W0[0] == w)
                checked += 1
    assert checked > 50


def test_hidden_choice_mixture(run_game):
    """Section 13: on the stack grown against the hidden choice of four strategies, fresh seeds
    keep every strategy's stalled - natural + glues worth -1 + unpaid stuck single values below
    the stack's allowance of 0.149 n, and their average below 0.1 n."""
    data = json.loads(DATA.read_text())
    P = [str(x) for x in data['stacks']['coin_against_mix']]
    losses = []
    for mode in ('5', '7', '9', '13'):
        out = subprocess.run([str(run_game), 'repstat', mode, '8'] + P, capture_output=True, text=True,
                             check=True, env={**os.environ, 'SEEDOFF': '1000'}).stdout.splitlines()
        pres = next(x for x in out if x.startswith('junction presentations')).split()
        loss = float(pres[7].rstrip(';')) - float(pres[5]) + float(pres[11].rstrip(';'))
        if mode == '13':
            loss += float(next(x for x in out if x.startswith('random restarts')).split('values ')[1].split(';')[0])
        losses.append(loss)
    assert max(losses) < 0.149 and sum(losses) / 4 < 0.1


def test_inverse_word_sorts_the_stack(run_game):
    """Section 14: a complete sorting word for the inverse stack, read backwards, sorts the stack
    (prefix reversals are involutions), so a player may sort whichever of the two is easier."""
    rng = random.Random(14)
    for _ in range(20):
        n = rng.choice([8, 16, 30, 60])
        P = rng.sample(range(n), n)
        Q = [0] * n
        for i, v in enumerate(P):
            Q[v] = i
        out = subprocess.run([str(run_game), 'reptape', '13', str(rng.randint(1, 99))] + [str(x) for x in Q],
                             capture_output=True, text=True, check=True).stdout.split()
        cuts = [int(x) for x in out[11:]]
        S = list(Q)
        for k in cuts:
            S = S[:k][::-1] + S[k:]
        p2, R = all_block_phase(atom_word([('B', list(r)) for r in runs(S, n)], n), S)
        word = cuts + p2 + finish_cyclic_run(R)
        T = list(Q)
        for k in word:
            T = T[:k][::-1] + T[k:]
        assert T == list(range(n))
        T = list(P)
        for k in reversed(word):
            T = T[:k][::-1] + T[k:]
        assert T == list(range(n))



def test_self_inverse_stack_still_breaks_a_player(run_game):
    """Section 14: stacking the attack on mode 8 on top of its inverse gives a stack that is its
    own inverse, on which mode 8's coin loss (4 fresh seeds) exceeds the allowance of Theorem C."""
    data = json.loads(DATA.read_text())
    P = data['stacks']['against_mode8']
    n = len(P)
    D = [n + P[i] for i in range(n)] + [0] * n
    for i in range(n):
        D[n + P[i]] = i
    m = 2 * n
    assert all(D[D[i]] == i for i in range(m))
    out = subprocess.run([str(run_game), 'repstat', '8', '4'] + [str(x) for x in D], capture_output=True,
                         text=True, check=True, env={**os.environ, 'SEEDOFF': '1000'}).stdout.splitlines()
    pres = next(x for x in out if x.startswith('junction presentations')).split()
    loss = float(pres[7].rstrip(';')) - float(pres[5]) + float(pres[11].rstrip(';'))
    r0 = len(runs(D, m))
    allowance = 18 / 11 - (2 * (r0 - 1) - sum_g(D, m)) / m
    assert loss > allowance


def test_junction_state_moves():
    """Lemma J2 and section 15: a flip at a run boundary that does not glue a junction moves its
    state by (bt tt)(bb tb) if it reverses only the upper run, by (bb tt) if it reverses both,
    and not at all otherwise. Each move is a permutation of the four states, so a uniformly
    random cut moves the state by a doubly stochastic matrix."""
    from restart_analysis import junction_states, flip as rflip
    upper_only = {'bt': 'tt', 'tt': 'bt', 'bb': 'tb', 'tb': 'bb'}
    both = {'bb': 'tt', 'tt': 'bb', 'bt': 'bt', 'tb': 'tb'}
    rng = random.Random(15)
    checked = 0
    for _ in range(300):
        n = rng.choice([12, 20, 30])
        S = rng.sample(range(n), n)
        for _ in range(rng.randint(n, 3 * n)):
            R = runs(S, n)
            ends = [sum(len(r) for r in R[:i + 1]) for i in range(len(R))]
            S = rflip(S, rng.choice([e for e in ends if e >= 2] or [n]))
        R = runs(S, n)
        ends = [sum(len(r) for r in R[:i + 1]) for i in range(len(R))]
        before = junction_states(S, n)
        pos = {v: i for i, v in enumerate(S)}
        for k in [e for e in ends if e >= 2]:
            after = junction_states(rflip(S, k), n)
            for e, st in before.items():
                if e not in after:
                    continue                           # the flip glued this junction
                ends_pos = sorted([pos[e], pos[(e + 1) % n]])
                run_end = lambda p: next(x for x in ends if x > p)      # cut just below the run
                upper_in = run_end(ends_pos[0]) <= k
                lower_in = run_end(ends_pos[1]) <= k
                want = both[st] if lower_in else upper_only[st] if upper_in else st
                assert after[e] == want
                checked += 1
    assert checked > 1000


def test_each_junction_stalls_at_most_once(run_game):
    """Section 17: the always-fix players (modes 16 and 17) glue the junction behind every stuck
    long top run within the next three flips, so no junction stalls twice."""
    from restart_analysis import junction_states
    rng = random.Random(17)
    stalls_seen = 0
    for _ in range(20):
        n = rng.choice([20, 40, 80])
        P = rng.sample(range(n), n)
        mode = rng.choice(['16', '17'])
        out = subprocess.run([str(run_game), 'reptape', mode, str(rng.randint(1, 99))] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        cuts = [int(x) for x in out[11:]]
        S, stalled, pending = list(P), set(), []
        for i, k in enumerate(cuts):
            glue = k < n and tadj(S[0], S[k], n)
            S = S[:k][::-1] + S[k:]
            pending = [(e, d) for e, d in pending if e in junction_states(S, n)]
            assert all(i - d <= 3 for e, d in pending)
            if glue and presentation(S, n) == 2:
                x = S[0]
                top = set(runs(S, n)[0])
                w = next(v for v in ((x + 1) % n, (x - 1) % n) if v not in top)
                e = x if (w - x) % n == 1 else w
                assert e not in stalled
                stalled.add(e)
                pending.append((e, i))
                stalls_seen += 1
    assert stalls_seen > 20


def test_always_fix_player_is_broken(run_game):
    """Section 17: on the stack grown against it, the always-fix player with random glue choices
    (mode 17) stalls at almost every first presentation even with fresh seeds."""
    data = json.loads(DATA.read_text())
    P = [str(x) for x in data['stacks']['coin_against_mode17']]
    out = subprocess.run([str(run_game), 'repstat', '17', '8'] + P, capture_output=True, text=True,
                         check=True, env={**os.environ, 'SEEDOFF': '1000'}).stdout.splitlines()
    pres = next(x for x in out if x.startswith('junction presentations')).split()
    natural, stalled = float(pres[5]), float(pres[7].rstrip(';'))
    assert stalled > 10 * natural


def test_repaid_restarts_bound(run_game):
    """Section 18, Theorem C': for the restart players the step values add up to at least
    N + R - S - L - B - 1, where R counts wasted flips whose next glue is worth at least +1."""
    rng = random.Random(18)
    for _ in range(30):
        n = rng.choice([12, 20, 40, 80])
        P = rng.sample(range(n), n)
        mode = rng.choice(['13', '14', '15'])
        out = subprocess.run([str(run_game), 'reptape', mode, str(rng.randint(1, 99))] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        cuts = [int(x) for x in out[11:]]
        S = list(P)
        fresh = len(runs(P, n)) == n
        total = nat = stall = lone = minus = repaid = 0
        after_waste = False
        for i, k in enumerate(cuts):
            glue = k < n and tadj(S[0], S[k], n)
            before = sum_g(S, n)
            if glue:
                a, b = S[0], S[k]
                e = a if (b - a) % n == 1 else b
                left, right = gap_pieces(S, n, e)
                L = left + right + 1
                if 3 <= L < n and 1 + g(left) + g(right) - g(L) < 0:
                    minus += 1
            S = S[:k][::-1] + S[k:]
            if glue:
                v = 1 + sum_g(S, n) - before
                if not (fresh and i == 0):
                    total += v
                if after_waste and v >= 1:
                    repaid += 1
                pr = presentation(S, n)
                nat += pr == 1
                stall += pr == 2
                R = runs(S, n)
                if len(R) > 1 and len(R[0]) == 1 and not glue_available(S, n):
                    lone += 1
            else:
                total -= 1
            after_waste = not glue
        assert len(runs(S, n)) == 1
        assert total >= nat + repaid - stall - lone - minus - 1, (mode, n, total, nat, repaid, stall, lone, minus)


def test_repaid_wastes_bound_any_player(run_game):
    """Section 19, Theorem C'': in every play that never cuts inside a run, the step values add
    up to at least N + R - W - B, where W counts wasted flips and R those whose next glue is
    worth at least +1."""
    rng = random.Random(19)
    for _ in range(40):
        n = rng.choice([12, 20, 40, 80])
        P = rng.sample(range(n), n)
        mode = rng.choice(['3', '5', '7', '9', '11', '12', '13', '15', '16'])
        out = subprocess.run([str(run_game), 'reptape', mode, str(rng.randint(1, 99))] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        cuts = [int(x) for x in out[11:]]
        S = list(P)
        fresh = len(runs(P, n)) == n
        total = nat = minus = repaid = wasted = 0
        after_waste = False
        for i, k in enumerate(cuts):
            assert k == n or not tadj(S[k - 1], S[k], n)
            glue = k < n and tadj(S[0], S[k], n)
            before = sum_g(S, n)
            S = S[:k][::-1] + S[k:]
            if glue:
                v = 1 + sum_g(S, n) - before
                if not (fresh and i == 0):
                    total += v
                minus += v < 0
                repaid += after_waste and v >= 1
                nat += presentation(S, n) == 1
            else:
                total -= 1
                wasted += 1
            after_waste = not glue
        assert len(runs(S, n)) == 1
        assert total >= nat + repaid - wasted - minus, (mode, n, total, nat, repaid, wasted, minus)


def test_lemma_h_and_lemma_r_exhaustive(run_game):
    """Section 20: Lemma H agrees with a search over all lifts on every stuck stack of 9 with top
    value 0, Lemma R holds at every fully hostile one, and the Python version written from the
    rules finds the same stacks."""
    import hostile_analysis as ha
    out = subprocess.run([str(run_game), 'hlemma', '9'], capture_output=True, text=True, check=True).stdout
    assert out.strip() == ('n=9: 2158 stuck stacks, 138 fully hostile, 0 disagreements with Lemma H; '
                           'Lemma R holds at 138')
    stuck = hostile = 0
    for S in ha.all_stacks(9):
        if ha.stuck(S):
            stuck += 1
            h = ha.hostile(S)
            hostile += h
            assert h == ha.hostile_by_lemma(S)
            if h:                                    # Lemma R: flipping the top run alone glues
                assert ha.glues(ha.flip(S, len(ha.runs(S)[0])))
    assert (stuck, hostile) == (2158, 138)


def test_restart_chain_chances(run_game):
    """Section 21: the largest chance, over every fully hostile stack of 10 with top value 0, that a
    uniform restart's next stuck position is fully hostile, by number of runs, from the C code and
    from the Python version; and the chance 631/1088 of the stored stack found by hill climbing."""
    from fractions import Fraction
    import hostile_analysis as ha
    out = subprocess.run([str(run_game), 'chainex', '10'], capture_output=True, text=True, check=True).stdout
    c = {}
    for line in out.splitlines():
        if 'fully hostile, restart chain' in line:
            r = int(line.split('runs ')[1].split(':')[0])
            c[r] = float(line.split(' max ')[1].split(' at')[0])
    best = {}
    for S in ha.all_stacks(10):
        if ha.hostile(S):
            q = sum(p * ha.next_hostile(ha.after(S, cuts)) for cuts, _, p in ha.moves(S))
            r = len(ha.runs(S))
            best[r] = max(best.get(r, Fraction(0)), q)
    assert set(best) == set(c)
    assert all(abs(float(best[r]) - c[r]) < 1e-3 for r in best)
    assert best[7] == Fraction(1, 4) and best[8] == Fraction(4, 7)
    S = json.loads(DATA.read_text())['stacks']['long_restart_chain']
    assert ha.hostile(S)
    assert sum(p * ha.next_hostile(ha.after(S, cuts)) for cuts, _, p in ha.moves(S)) == Fraction(631, 1088)


def counts(text, before, after):
    return float(text.split(before)[1].split(after)[0])


def test_mode11_move_list_and_adversarial_coins(run_game):
    """Section 21: replaying mode 11 from its move list matches mode 11 (other seeds, so up to
    sampling noise), and on the stored stack an adversary that picks the coins forces several
    times more fully hostile positions than the coins do, mostly through the restarts."""
    stacks = json.loads(DATA.read_text())['stacks']
    P = [str(x) for x in stacks['hostile_against_mode11']]
    a = subprocess.run([str(run_game), 'm11play', '64'] + P, capture_output=True, text=True, check=True).stdout
    b = subprocess.run([str(run_game), 'repstat', '11', '64'] + P, capture_output=True, text=True, check=True,
                       env={**os.environ, 'SEEDOFF': '1000'}).stdout
    assert abs(counts(a, 'fully hostile ', ' natural') - counts(b, 'random restarts ', ' per n')) < 0.01
    assert abs(counts(a, 'natural ', ' flips') - counts(b, 'natural presentations ', ',')) < 0.02
    A = [str(x) for x in stacks['adversarial_coins_mode11']]
    fair = subprocess.run([str(run_game), 'repstat', '11', '64'] + A, capture_output=True, text=True, check=True,
                          env={**os.environ, 'SEEDOFF': '1000'}).stdout
    assert counts(fair, 'random restarts ', ' per n') < 0.03

    def adversary(mask):
        out = subprocess.run([str(run_game), 'advcoin', '0', '16', '60', '4'] + A, capture_output=True, text=True,
                             check=True, env={**os.environ, 'ADVMASK': str(mask)}).stdout
        lines = out.strip().splitlines()
        return sum(counts(x, 'fully hostile ', ' natural') for x in lines) / len(lines)
    assert adversary(7) > 0.15
    assert adversary(4) > 0.08 > adversary(3)


def test_hostile_positions_do_not_add_up(run_game):
    """Section 21: four shifted copies of the 40-pancake stack annealed against mode 11 meet about
    as many fully hostile positions per play as one copy, not four times as many."""
    G = json.loads(DATA.read_text())['stacks']['hostile_against_mode11_40']

    def per_play(P):
        out = subprocess.run([str(run_game), 'repstat', '11', '64'] + [str(x) for x in P], capture_output=True,
                             text=True, check=True, env={**os.environ, 'SEEDOFF': '1000'}).stdout
        return counts(out, 'random restarts ', ' per n') * len(P)
    one = per_play(G)
    four = per_play([v + 40 * i for i in range(4) for v in G])
    assert one > 1 and four < 1.5 * one


def test_flips_are_start_cost_plus_potential_loss(run_game):
    """Section 21: in plays of mode 11, with its own coins and with an adversary picking them, the
    run-game flips equal start_cost plus the potential loss (minus the total of step values)."""
    stacks = json.loads(DATA.read_text())['stacks']
    for name, mask in (('adversarial_coins_mode11', '0'), ('adversarial_coins_mode11', '7'), ('random_200', '0')):
        P = [str(x) for x in stacks[name]]
        out = subprocess.run([str(run_game), 'advcoin', '0', '4', '20', '3'] + P, capture_output=True, text=True,
                             check=True, env={**os.environ, 'ADVMASK': mask}).stdout
        for line in out.strip().splitlines():
            assert abs(counts(line, 'flips ', ';') - counts(line, 'start_cost + loss = ', ' n')) < 1e-3


def restart_chains(S):
    """Section 22, independent of the C code: for every uniform restart (a lift followed by a glue) at
    the stuck stack S, the possible chains of glues up to the next stuck position under mode 11's glue
    rule, as (probability, length, total step value) with the restart's -1 included."""
    from fractions import Fraction
    import hostile_analysis as ha
    n = len(S)
    rs = [k for k in ha.boundaries(S) if ha.glues(ha.flip(S, k))]
    out = []

    def walk(T, p, length, value):
        if len(ha.runs(T)) <= 1 or ha.stuck(T):
            out.append((p, length, value))
            return
        for (k,), _, q in ha.moves(T):
            walk(ha.flip(T, k), p * q, length + 1, value + ha.edge_value(T, ha.edge_of(T[0], T[k], n)))
    for k in rs:
        walk(ha.flip(S, k), Fraction(1, len(rs)), 0, -1)
    return out


def test_chain_bounds_fail_at_single_positions(run_game):
    """Section 22: the reversed-pair ladder 0 2 1 4 3 ... is stuck and every restart is followed by a
    chain of exactly one glue, at any size; and the stuck stack 0 1 4 8 9 3 6 7 5 2 has expected chain
    value -1 (restart and chain together), as the exhaustive C scan reports."""
    import hostile_analysis as ha
    for k in (5, 8, 12):
        n = 2 * k
        S = [0] + [v for i in range(1, k - 1) for v in (2 * i, 2 * i - 1)]
        S += [v for v in range(n) if v not in S]
        assert ha.stuck(S) and len(ha.runs(S)) == k
        assert all(length == 1 for _, length, _ in restart_chains(S))
    S = [0, 1, 4, 8, 9, 3, 6, 7, 5, 2]
    assert ha.stuck(S)
    assert sum(p * v for p, _, v in restart_chains(S)) == -1
    out = subprocess.run([str(run_game), 'chainlenpos'] + [str(x) for x in S], capture_output=True, text=True,
                         check=True).stdout
    assert 'restart -1.0000' in out


def test_flips_are_glues_plus_stuck_positions(run_game):
    """Section 22: in plays of modes 11 and 13 no two wasted flips are consecutive, so the run-game
    flips are the r_0 - 1 glues plus one wasted flip per stuck position."""
    rng = random.Random(22)
    for _ in range(20):
        n = rng.choice([12, 20, 40, 80])
        P = rng.sample(range(n), n)
        mode = rng.choice(['11', '13'])
        out = subprocess.run([str(run_game), 'reptape', mode, str(rng.randint(1, 99))] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        cuts = [int(x) for x in out[11:]]
        S, glues, prev_waste = list(P), 0, False
        for k in cuts:
            glue = k < n and tadj(S[0], S[k], n)
            assert glue or not prev_waste
            glues += glue
            prev_waste = not glue
            S = S[:k][::-1] + S[k:]
        assert len(runs(S, n)) == 1 and glues == len(runs(P, n)) - 1


def glue_kind(T, k):
    """Section 23: 'J' junction, 'S' split worth 0, 'E' end of an even gap, 'O' end of an odd gap,
    'B' split of an odd gap into two even gaps (worth -1)."""
    import hostile_analysis as ha
    n = len(T)
    l, r = ha.sides(T, ha.edge_of(T[0], T[k], n))
    L = l + r + 1
    if L == 1 or L >= n:
        return 'J'
    if l == 0 or r == 0:
        return 'O' if L % 2 else 'E'
    return 'S' if L % 2 == 0 or l % 2 else 'B'


def closed_ladder_with_gap(n):
    """Section 23: pairs (16 15) (18 17) ... (n-2 n-3) (0 n-1) on top, then the single values 11 to 14
    between the pairs (2 1) (9 10) (7 8) (4 3) (6 5)."""
    S = [v for j in range(8, (n - 2) // 2 + 1) for v in (2 * j, 2 * j - 1)]
    return S + [0, n - 1, 11, 2, 1, 14, 9, 10, 7, 8, 12, 4, 3, 6, 5, 13]


def test_no_credit_by_glue_type_works():
    """Section 23: at every size, the ladder's restarts are followed by one glue ending an even gap,
    and the closed ladder with a gap of 5 is fully hostile with every restart followed by one glue
    worth 0 (a split with chance 9/16, the end of an odd gap with chance 7/16). With non-negative
    credits this forces alpha >= 23/32 > 7/11."""
    from collections import Counter
    from fractions import Fraction
    import hostile_analysis as ha

    def first_glues(S):
        rs = [k for k in ha.boundaries(S) if ha.glues(ha.flip(S, k))]
        kinds = Counter()
        for k in rs:
            T = ha.flip(S, k)
            for (k2,), _, q in ha.moves(T):
                U = ha.flip(T, k2)
                assert ha.stuck(U)                    # the chain is that one glue
                kinds[glue_kind(T, k2)] += Fraction(1, len(rs)) * q
        return kinds
    for k in (8, 12, 20):
        n = 2 * k
        S = [0] + [v for i in range(1, k - 1) for v in (2 * i, 2 * i - 1)]
        S += [v for v in range(n) if v not in S]
        assert first_glues(S) == Counter({'E': 1})
    for n in (20, 30, 44):
        S = closed_ladder_with_gap(n)
        assert sorted(S) == list(range(n)) and ha.hostile(S) and len(ha.runs(S)) == (n - 20) // 2 + 12
        assert first_glues(S) == Counter({'S': Fraction(9, 16), 'O': Fraction(7, 16)})
    # alpha + gamma >= 1, alpha - 9/16 beta - 7/16 gamma >= 1 and alpha + beta >= 0 give alpha >= 23/32
    assert Fraction(1) + Fraction(7, 16) == 2 * Fraction(23, 32) and Fraction(23, 32) > Fraction(7, 11)


def test_stuck_positions_are_single_tops_or_junction_stalls(run_game):
    """Section 24: in plays of modes 11 and 13, every stuck position has a single value on top or a
    long top run whose top faces a junction (a gap of length 1); every junction is glued exactly once;
    and the junction glues number at most (glues + initial gaps) / 2."""
    import hostile_analysis as ha
    rng = random.Random(24)
    for _ in range(16):
        n = rng.choice([20, 40, 80])
        P = rng.sample(range(n), n)
        mode = rng.choice(['11', '13'])
        out = subprocess.run([str(run_game), 'reptape', mode, str(rng.randint(1, 99))] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        cuts = [int(x) for x in out[11:]]
        S = list(P)
        gaps0 = None
        glued_junctions, glues, single, stalls = [], 0, 0, 0
        for k in cuts:
            if ha.stuck(S):
                top = ha.runs(S)[0]
                if len(top) == 1:
                    single += 1
                else:
                    x = S[0]
                    y = next(v for v in ((x + 1) % n, (x - 1) % n) if v not in top)
                    l, r = ha.sides(S, ha.edge_of(x, y, n))
                    assert l + r + 1 == 1                 # the stalled edge is a junction
                    stalls += 1
            if k < n and tadj(S[0], S[k], n):
                e = ha.edge_of(S[0], S[k], n)
                l, r = ha.sides(S, e)
                if l + r + 1 < n and gaps0 is None:
                    gaps0 = len(ha.gap_lengths(S))
                if l + r + 1 == 1:
                    assert e not in glued_junctions
                    glued_junctions.append(e)
                glues += 1
            S = S[:k][::-1] + S[k:]
        if gaps0 is None:
            gaps0 = 0
        wastes = len(cuts) - glues
        assert wastes == single + stalls
        assert 2 * len(glued_junctions) <= glues + gaps0 + 1


def test_pair_formations_are_never_free_repairs(run_game):
    """Section 25: in plays of mode 11, a glue of two single values right after a wasted flip only ever
    follows a fully hostile position (free repairs glue valuable edges, never two single values);
    hence the natural glues number at least the pair formations minus those after restarts, the
    junction glues number at most the pair formations plus the initial gaps plus one, and the stuck
    positions obey the bound of section 25 for the realized stalls per junction."""
    import hostile_analysis as ha
    rng = random.Random(25)
    stored = json.loads(DATA.read_text())['stacks']
    cases = [rng.sample(range(n), n) for n in (20, 40, 80) for _ in range(4)]
    cases += [stored['adversarial_coins_mode11']] * 6 + [stored['hostile_against_mode11']] * 4
    seen_after_restart = 0
    for P in cases:
        n = len(P)
        out = subprocess.run([str(run_game), 'reptape', '11', str(rng.randint(1, 99))] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        cuts = [int(x) for x in out[11:]]
        S = list(P)
        gaps0 = None
        glues = pairs = pairs_r = junctions = single = stalls = natural = 0
        prev_waste = prev_hostile = False
        for k in cuts:
            stuck = ha.stuck(S)
            if stuck:
                if len(ha.runs(S)[0]) == 1:
                    single += 1
                else:
                    stalls += 1
                hostile_now = ha.hostile(S)
            if k < n and tadj(S[0], S[k], n):
                l, r = ha.sides(S, ha.edge_of(S[0], S[k], n))
                L = l + r + 1
                if L < n and gaps0 is None:
                    gaps0 = len(ha.gap_lengths(S))
                glues += 1
                natural += not prev_waste
                if L < n and l > 0 and r > 0:            # a pair formation: two single values
                    pairs += 1
                    if prev_waste:
                        assert prev_hostile
                        pairs_r += 1
                if L == 1:
                    junctions += 1
                prev_waste = False
            else:
                assert stuck
                prev_waste, prev_hostile = True, hostile_now
            S = S[:k][::-1] + S[k:]
        gaps0 = gaps0 or 0
        assert len(cuts) - glues == single + stalls and natural == glues - single - stalls
        assert natural >= pairs - pairs_r
        assert junctions <= pairs + gaps0 + 1
        if junctions:
            sigma = stalls / junctions
            assert single + stalls <= (sigma * (glues + gaps0 + 1 + pairs_r) + single) / (1 + sigma) + 1e-9
        seen_after_restart += pairs_r
    assert seen_after_restart > 0


def test_parity_rule_never_glues_for_minus_one(run_game):
    """Section 26, Lemma B: at every position of 9 pancakes (top value 0) where a glue worth -1 is
    available, one worth at least 0 is too, and mode 11's glue rule never picks the -1 (Python and C
    agree); and in plays of mode 11 the stuck positions number at most G/2 + H + (gaps_0 + E_0 + 2)/2."""
    import hostile_analysis as ha
    n, offered, picked = 9, 0, 0
    for S in ha.all_stacks(n):
        ks = ha.glues(S)
        if not ks:
            continue
        vals = [ha.edge_value(S, ha.edge_of(S[0], S[k], n)) for k in ks]
        if min(vals) < 0:
            offered += 1
            assert max(vals) >= 0
        picked += sum(ha.edge_value(S, ha.edge_of(S[0], S[k], n)) < 0 for (k,), _, _ in ha.moves(S))
    assert (offered, picked) == (2564, 0)
    out = subprocess.run([str(run_game), 'lemmab', '9'], capture_output=True, text=True, check=True).stdout
    assert '2564 offer a glue worth -1, 2564 of those also offer one worth >= 0; mode 11 picks one worth -1 at 0' in out
    rng = random.Random(26)
    stored = json.loads(DATA.read_text())['stacks']
    cases = [rng.sample(range(m), m) for m in (20, 40, 80) for _ in range(4)]
    cases += [stored['adversarial_coins_mode11']] * 4 + [stored['hostile_against_mode11']] * 2
    for P in cases:
        m = len(P)
        out = subprocess.run([str(run_game), 'reptape', '11', str(rng.randint(1, 99))] + [str(x) for x in P],
                             capture_output=True, text=True, check=True).stdout.split()
        S = list(P)
        glues = wastes = hostile = 0
        start = None
        for k in [int(x) for x in out[11:]]:
            if k < m and tadj(S[0], S[k], m):
                l, r = ha.sides(S, ha.edge_of(S[0], S[k], m))
                if l + r + 1 < m and start is None:
                    gl = ha.gap_lengths(S)
                    start = (len(gl), sum(1 for L in gl if L % 2 == 0), glues)
                assert l + r + 1 >= m or 1 + ha.g(l) + ha.g(r) - ha.g(l + r + 1) >= 0     # Lemma B
                glues += 1
            else:
                wastes += 1
                hostile += ha.hostile(S)
            S = S[:k][::-1] + S[k:]
        gaps0, even0, before = start
        assert wastes <= (glues - before) / 2 + hostile + (gaps0 + even0 + 2) / 2


def test_stalls_per_junction_against_its_own_attack(run_game):
    """Section 27: on the stack grown against the stalls-per-junction condition of section 25, mode
    11's own coins on seeds the search never used give well under one stall per junction, far
    inside the threshold of about 7/4."""
    P = [str(x) for x in json.loads(DATA.read_text())['stacks']['sigma_against_mode11_160']]
    out = subprocess.run([str(run_game), 'jstalls', '16', '1'] + P, capture_output=True, text=True, check=True).stdout
    first = out.splitlines()[0]
    junctions, stalls = int(first.split()[0]), int(first.split(', ')[1].split()[0])
    assert junctions > 600 and stalls / junctions < 0.8


def test_escape_chances(run_game):
    """Section 28: the exact chance, over all of mode 11's coins, that the play from a fully hostile
    stack meets no further one is at least 3/7 for every fully hostile stack of 10 pancakes (top value
    0), reached at 0 1 3 6 8 9 2 4 7 5, and the C tool's Monte Carlo estimate agrees there."""
    from fractions import Fraction
    import hostile_analysis as ha
    worst = min(ha.escape(S) for S in ha.all_stacks(10) if ha.hostile(S))
    S = [0, 1, 3, 6, 8, 9, 2, 4, 7, 5]
    assert worst == Fraction(3, 7) == ha.escape(S)
    out = subprocess.run([str(run_game), 'escape', '0', '20000'] + [str(x) for x in S], capture_output=True,
                         text=True, check=True).stdout
    assert abs(float(out.split('escape chance ')[1].split()[0]) - 3 / 7) < 0.02


def test_escape_identity(run_game):
    """Section 29: exactly over mode 11's coins, for every stack of 9 pancakes (top value 0), the expected
    sum of the escape chances of the fully hostile positions met equals the chance of meeting one; and
    by sampling on a stored stack, the number met per play matches that chance divided by the mean
    escape chance."""
    import hostile_analysis as ha
    reachable = 0
    for S in ha.all_stacks(9):
        A, B, C = ha.hostile_stats(S)
        assert B == C and A >= B
        reachable += B > 0
    assert reachable == 1110
    P = [str(x) for x in json.loads(DATA.read_text())['stacks']['long_restart_chain']]
    out = subprocess.run([str(run_game), 'escape', '64', '64'] + P, capture_output=True, text=True, check=True).stdout
    line = [x for x in out.splitlines() if x.startswith('identity')][0]
    per_play = float(line.split('per play ')[1].split(';')[0])
    predicted = float(line.split('mean escape chance ')[1].split()[0])
    assert abs(per_play - predicted) < 0.15


def test_restarts_over_every_boundary_do_not_help(run_game):
    """Section 30: restarting over every run boundary, traps included, does not lower the number of fully
    hostile positions per play on the stored stack long_restart_chain (64 plays, the same seeds)."""
    P = [str(x) for x in json.loads(DATA.read_text())['stacks']['long_restart_chain']]

    def per_play(flag):
        out = subprocess.run([str(run_game), 'escape', '64', '8'] + P, capture_output=True, text=True, check=True,
                             env={**os.environ, 'ALLRESTART': flag}).stdout
        line = [x for x in out.splitlines() if x.startswith('identity')][0]
        return float(line.split('per play ')[1].split(';')[0])
    assert per_play('1') >= per_play('0') - 0.05
