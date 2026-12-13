from __future__ import annotations

import json

from audit_one_return_9_9i_escape import build_report
from verify_one_return_9_9i_credit import verify_credit


def test_one_return_escape_has_bounded_state_credit(tmp_path):
    report = build_report(maximum_depth=12)
    path = tmp_path / "one-return-9-9i.json"
    path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")

    result = verify_credit(path)
    assert result["verified"]
    assert result["ordinary_credit"] == 11
    assert result["catalyst_credit"] == 0
    assert result["return_reduced_score"] == 0
    assert result["maximum_reduced_score"] == 0
    assert result["minimum_two_edge_margin"] >= 0
