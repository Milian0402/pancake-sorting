from __future__ import annotations

import json

from build_observed_one_return_9_9i_certificate import build_certificate
from verify_observed_one_return_9_9i_independent import verify_certificate


def test_observed_one_return_certificate_is_total_and_independent(tmp_path):
    certificate = build_certificate()
    assert certificate["observation_endpoint"] == 9
    assert certificate["summary"] == {
        "observed_child_count": 20,
        "terminal_branch_count": 20,
        "minimum_continuation_slack": 92,
        "maximum_continuation_slack": 688,
        "maximum_continuation_flips": 8,
        "maximum_observations": 1,
        "minimum_net_margin_micro": 5176,
    }

    path = tmp_path / "observed-one-return.json"
    path.write_text(json.dumps(certificate, indent=2, sort_keys=True) + "\n")
    report = verify_certificate(path)
    assert report == {
        "verified": True,
        "observation_endpoint": 9,
        "children": 20,
        "terminal_branches": 20,
        "minimum_continuation_slack": 92,
        "maximum_continuation_flips": 8,
        "maximum_observations": 1,
        "minimum_net_margin_micro": 5176,
    }
