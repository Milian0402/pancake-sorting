from __future__ import annotations

import json
from pathlib import Path

from attach_strategy import play as attach_play, well_oriented_pairs
from check_phi_moves import macros, main as phi_moves_main
from probe_unit_game import free_units, phi, phi_play, phi_step
from unit_game import complete_sort, initial_units

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "unit_game" / "attach_instances.json"


def replay(P, word):
    S = list(P)
    for k in word:
        assert 1 <= k <= len(S)
        S[:k] = reversed(S[:k])
    return S


def test_phi_move_table_on_random_positions(capsys):
    phi_moves_main(3000, 7)
    seen = json.loads(capsys.readouterr().out)
    for tag in ('C1', 'C2', 'attach', 'attach-below', 'Prop4-BB', 'Prop4-BT'):
        assert seen.get(tag, 0) > 0


def test_attach_instances_replay():
    doc = json.loads(DATA.read_text())
    for row in doc['instances']:
        P = row['stack']
        for name in ('attach', 'phi', 'phi_disciplined'):
            r = complete_sort(P, row[name]['phase1'])
            assert replay(P, r['word']) == list(range(len(P)))
            assert (r['debt'], len(r['word'])) == (row[name]['debt'], row[name]['total'])


def test_players_reproduce_recorded_words():
    doc = json.loads(DATA.read_text())
    for row in doc['instances']:
        P = row['stack']
        assert attach_play(P)[1] == row['attach']['phase1']
        assert phi_play(P)[1] == row['phi']['phase1']
        assert phi_play(P, True)[1] == row['phi_disciplined']['phase1']


def test_phi_losses_sit_at_the_patterns_of_corollary_9():
    doc = json.loads(DATA.read_text())
    for row in doc['instances']:
        P = row['stack']
        n = len(P)
        units = initial_units(P)
        while free_units(units):
            _, seq, after, _ = phi_step(units, n)
            if len(seq) - (phi(units, n) - phi(after, n)) > 0:
                tags = {t for t, _, _ in macros(units, n)}
                assert tags <= {'E1 cash-on-arrival', 'E2 cash-below-top',
                                'E3 attach-credited-pair'}
                assert not well_oriented_pairs(units, n)
            units = after


def test_attach_coupling_check(capsys):
    from check_attach_coupling import main as coupling_main
    coupling_main(400, 3)
    seen = json.loads(capsys.readouterr().out)
    assert seen['other two-move attaches'] == 0
    for key, count in seen.items():
        if key.startswith(('surfaces', 'partner-arrives')):
            assert not key.endswith('none')
