from __future__ import annotations

import json

from check_stuck_lookahead import SUMMARY, main


def test_bonding_cut_and_lift_and_land_lemmas():
    out = main()
    assert out == json.loads(SUMMARY.read_text())
    c = out['counts']
    assert c['bonding-cut positions checked'] > 1000 and c['stuck tops'] > 20
    assert 'bonding-cut violations' not in c
    assert 'lifted block with a bonding cut' not in c
    assert 'landing that does not drop by exactly 1' not in c
    assert 'exposed unit not as predicted' not in c
