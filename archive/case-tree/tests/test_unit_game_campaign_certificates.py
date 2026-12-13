from __future__ import annotations

import json
from pathlib import Path

import pytest

from unit_game import complete_sort

ROOT = Path(__file__).resolve().parents[1]


@pytest.mark.slow
@pytest.mark.parametrize("name", ["campaign_instances.json", "attach_repair_instances.json",
                                  "look_instances.json", "look_variant_instances.json"])
def test_campaign_certificates_replay(name):
    doc = json.loads((ROOT / "data" / "unit_game" / name).read_text())
    for row in doc['instances']:
        P = row['stack']
        for name, (debt, word) in row['plays'].items():
            r = complete_sort(P, word)
            S = list(P)
            for k in r['word']:
                S[:k] = reversed(S[:k])
            assert S == list(range(len(P)))
            assert r['debt'] == debt
