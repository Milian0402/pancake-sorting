from __future__ import annotations

import json
from pathlib import Path

from attach_ledger import SUMMARY, build_summary
from attach_strategy import choose, choose2, choose3, choose_look, choose_look8, look_variant, play

ROOT = Path(__file__).resolve().parents[1]
CHOOSERS = {'attach': choose, 'attach2': choose2, 'attach3': choose3, 'look': choose_look,
            'look8': choose_look8, 'join': look_variant(1), 'pay1': look_variant(2),
            'flipc2': look_variant(3)}


def test_repaired_players_reproduce_stored_words():
    """The stored words are replayed as complete sorting words by the slow
    tests/test_unit_game_campaign_certificates.py."""
    rows = []
    for name in ('attach_repair_instances.json', 'look_instances.json', 'look_variant_instances.json'):
        rows += json.loads((ROOT / 'data' / 'unit_game' / name).read_text())['instances']
    for r in rows:
        for who, (debt, word) in r['plays'].items():
            d, cuts, _ = play(r['stack'], chooser=CHOOSERS[who])
            assert (d, cuts) == (debt, word), (r['name'], who)


def test_ledger_summary_is_current():
    out = build_summary()
    assert json.loads(json.dumps(out)) == json.loads(SUMMARY.read_text())
    # Propositions A, A' and A'': only the attach moves have positive debt, exactly 2.
    for who, tags in out['positive_debt_macros']['by_player'].items():
        assert set(tags) <= {'attach +2', 'attach-K +2'}, who
    # The chain lemma: no block lies above both value neighbours when nothing is well oriented.
    assert out['chain_lemma']['blocks_above_both_neighbours'] == 0
    # attach2 cashes every attachment its attach move creates on the grown stacks.
    for name, s in out['players']['attach2'].items():
        assert all(' -> cashed by ' in fate for fate in s['attach_fates']), name
