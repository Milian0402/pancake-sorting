from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from audit_one_return_9_9i_escape import build_report
from verify_one_return_9_9i_escape import verify_report


def test_fixed_whole_gap_one_return_route_is_exactly_refuted(tmp_path):
    report = build_report()
    assert report["status"] == "fixed-whole-gap-one-return-route-refuted"
    assert report["blocked_mode"] == "core-g0-oldE-g0"
    assert report["quotient_states_exhausted"] == 327_155
    assert report["best_continuation_slack"] == -11
    assert report["required_continuation_slack"] == 11
    assert report["combined_margin"] == -22

    path = tmp_path / "one-return-9-9i-refutation.json"
    path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    checked = verify_report(path)
    assert checked["verified"]
    assert checked["best_continuation_slack"] == -11
