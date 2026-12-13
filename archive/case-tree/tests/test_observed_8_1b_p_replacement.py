from __future__ import annotations

import json

from build_observed_8_1b_p_replacement import build_certificate
from verify_observed_8_1b_p_independent import verify_certificate


def test_observation_closes_the_hard_8_1b_p_leaf(tmp_path):
    certificate = build_certificate()
    assert certificate["summary"] == {
        "leaf": "8-1b-p",
        "observation_endpoint": 3,
        "outcomes": 19,
        "terminal_branches": 19,
        "minimum_slack": 92,
        "maximum_slack": 894,
        "maximum_flips": 7,
        "observations": 1,
        "minimum_net_margin_micro": 5880,
    }

    path = tmp_path / "observed-8-1b-p.json"
    path.write_text(json.dumps(certificate, indent=2, sort_keys=True) + "\n")
    checked = verify_certificate(path)
    assert checked["verified"] is True
    assert checked["outcomes"] == 19
    assert checked["minimum_slack"] == 92
    assert checked["minimum_net_margin_micro"] == 5880
