from __future__ import annotations

import json

from build_all_exact_one_return_9_9i_certificate import build_certificate
from verify_all_exact_one_return_9_9i_independent import verify_certificate


def test_all_exact_return_modes_close_after_one_traversal(tmp_path):
    certificate = build_certificate()
    assert certificate["summary"] == {
        "mode_count": 12,
        "fixed_mode_count": 11,
        "observed_mode_count": 1,
        "terminal_branch_count": 31,
        "minimum_continuation_slack": 92,
        "maximum_continuation_slack": 688,
        "maximum_continuation_flips": 8,
        "maximum_observations": 1,
        "maximum_total_flips": 14,
        "minimum_net_margin_micro": 5176,
    }

    path = tmp_path / "all-exact-one-return.json"
    path.write_text(json.dumps(certificate, indent=2, sort_keys=True) + "\n")
    checked = verify_certificate(path)
    assert checked["verified"] is True
    assert checked["mode_count"] == 12
    assert checked["terminal_branch_count"] == 31
    assert checked["minimum_net_margin_micro"] == 5176
