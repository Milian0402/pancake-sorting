from __future__ import annotations

import itertools
import json
import random
from pathlib import Path

import pytest

from check_unit_game import (accounting_case, attachment_rich, best_local, blocked_top,
                             c1, c2_case, gadget, gadget_case, half_free, lone_and_pure,
                             two_flip_join_case)
from unit_game import complete_sort, hunter_nu, initial_units, unit_flip, unit_nu, unit_of

ROOT = Path(__file__).resolve().parents[1]


def replay(P, word):
    """Independent physical replay of a sorting word."""
    S = list(P)
    for k in word:
        assert 1 <= k <= len(S)
        S[:k] = reversed(S[:k])
    return S


def test_unit_nu_is_hunter_nu_exhaustively_through_eight():
    for n in (2, 4, 6, 8):
        for P in itertools.permutations(range(n)):
            assert unit_nu(initial_units(list(P))) == hunter_nu(list(P))


@pytest.mark.parametrize("seed", range(4))
@pytest.mark.parametrize("merge", ["cut", "all"])
def test_accounting_on_random_and_attachment_rich_stacks(seed, merge):
    rng = random.Random(seed)
    for _ in range(60):
        n = rng.choice(range(10, 33, 2))
        for P in (rng.sample(range(n), n), attachment_rich(n, rng)):
            r = accounting_case(P, merge)
            assert replay(P, r['word']) == list(range(n))
            assert len(r['word']) <= r['nu0'] + r['debt'] + 4


def test_two_flip_joins_on_well_oriented_pairs():
    rng = random.Random(12)
    joins = sum(two_flip_join_case(attachment_rich(rng.choice(range(8, 33, 2)), rng))
                for _ in range(400))
    assert joins > 300


def test_stuck_top_block_is_not_blocked():
    # [2,3] on top: top-side exterior 1 is the bottom end of [0,1], bottom-side
    # exterior 4 is the bottom end of [5,4]. Two moves join [2,3] and [5,4].
    P = [2, 3, 6, 0, 1, 7, 5, 4]
    units = initial_units(P)
    u = unit_flip(units, len(units), 8)            # reverse through [5,4]
    u = unit_flip(u, unit_of(u, 2), 8)            # reverse everything above [3,2]
    assert unit_nu(units) - unit_nu(u) == 2
    assert ('B', [5, 4, 3, 2]) in u


def test_c2_is_neutral_in_the_full_merge_game():
    rng = random.Random(13)
    tested = 0
    while tested < 300:
        tested += c2_case(attachment_rich(rng.choice(range(8, 33, 2)), rng))


def test_attached_value_of_proposition_4_1_is_an_ordinary_free_unit():
    P = [7, 5, 1, 2, 3, 0, 4, 6]
    units = initial_units(P)
    assert ('F', [1]) in units and ('B', [2, 3]) in units
    r = accounting_case(P, 'cut')
    assert (len(r['word']), r['nu0'], r['debt']) == (7, 11, 0)
    r = accounting_case(P, 'all')
    assert (len(r['word']), r['nu0'], r['debt']) == (7, 11, -2)


def test_only_cut_bonds_are_recognised():
    # 3 sits on 4: physically a cross pair, in the unit game two free units.
    P = [0, 3, 4, 6, 1, 7, 2, 5]
    units = initial_units(P)
    assert units[1] == ('F', [3]) and units[2] == ('F', [4])
    after = unit_flip(units, 4, 8)     # brings 6 up, 0 lands on 1: a partner bond at the cut
    assert ('B', [0, 1]) in after
    assert ('F', [3]) in after and ('F', [4]) in after


def test_gadget_canonical_trace():
    states = gadget_case([5, 0, 2, 4, 9, 6, 3, 7, 1, 8])
    assert states[-1] == [3, 2, 0, 5, 4, 9, 6, 7, 1, 8]
    assert [hunter_nu(s) for s in states] == [15, 14, 13, 12]
    assert all(lone_and_pure(s) for s in states)
    assert blocked_top(states[-1]) and half_free(states[-1])


def test_gadget_strong_instance_has_no_paying_continuation_within_four_flips():
    states = gadget_case([1, 6, 10, 0, 5, 8, 3, 11, 2, 7, 4, 9])
    assert best_local(states[-1], 4) == -1


def test_gadget_random_fillings():
    rng = random.Random(99)
    for _ in range(300):
        gadget_case(gadget(rng.choice(range(10, 41, 2)), rng))


def test_probe_certificates_replay():
    doc = json.loads((ROOT / "data" / "unit_game" / "probe_instances.json").read_text())
    for row in doc['instances']:
        P = row['stack']
        for name in ('myopic', 'rollout', 'beam'):
            r = complete_sort(P, row[name]['phase1'])
            assert replay(P, r['word']) == list(range(len(P)))
            assert r['debt'] == row[name]['debt']
            assert len(r['word']) == row[name]['total']
    hard = doc['instances'][0]
    assert hard['myopic']['debt'] - hard['B0'] == 4 and hard['F0'] == 12
    assert hard['beam']['total'] < 18 * len(hard['stack']) / 11 < hard['myopic']['total']
    assert all(row['rollout']['debt'] <= 0 and row['beam']['debt'] <= 0
               for row in doc['instances'])


def test_myopic_player_reproduces_recorded_word():
    from probe_unit_game import myopic_play
    doc = json.loads((ROOT / "data" / "unit_game" / "probe_instances.json").read_text())
    row = doc['instances'][0]
    debt, cuts = myopic_play(row['stack'])
    assert (debt, cuts) == (row['myopic']['debt'], row['myopic']['phase1'])


def test_c1_requires_separated_partner():
    with pytest.raises(AssertionError):
        c1([0, 1, 2, 3])
