from __future__ import annotations

import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from compile_persistent_9_9i_controller_fragment import compile_fragment
from verify_persistent_9_9i_controller_fragment import verify_fragment
from verify_persistent_9_9i_universe import verify


DATA = ROOT / "data"


def test_independent_universe_rebuilds_all_modes_and_observations() -> None:
    report = verify(DATA)
    assert report["modes"] == 286
    assert report["fixed_modes"] == 279
    assert report["observed_modes"] == 7
    assert report["observed_children"] == 191
    assert report["minimum_raw_slack"] == 92
    assert report["batch_minimum_net_micro"] == 4472
    assert report["maximum_path_depth"] <= 8


def test_independent_verifier_does_not_import_constructor_logic() -> None:
    source = (ROOT / "src" / "verify_persistent_9_9i_universe.py").read_text(
        encoding="utf-8"
    )
    banned = (
        "audit_persistent_9_9i_modes",
        "from cyclic_cases import",
        "from verify_gap_end_certificates import",
        "build_persistent_9_9i_certificate",
    )
    assert all(name not in source for name in banned)


def test_stateful_fragment_round_trips_through_independent_verifier(
    tmp_path: Path,
) -> None:
    fragment = compile_fragment(DATA)
    output = tmp_path / "fragment.json"
    output.write_text(json.dumps(fragment, indent=2, sort_keys=True) + "\n")
    report = verify_fragment(output, DATA)
    assert report["cycles"] == 470
    assert report["minimum_target_credit_micro_at_100"] == 4472
    assert report["open_ports"] == 3
    assert report["zero_flip_rank_verified"] is True


def test_fragment_verifier_fails_closed_on_promoted_open_port(tmp_path: Path) -> None:
    fragment = compile_fragment(DATA)
    fragment["open_ports"][0]["status"] = "closed"
    output = tmp_path / "tampered.json"
    output.write_text(json.dumps(fragment, indent=2, sort_keys=True) + "\n")
    with pytest.raises(AssertionError, match="silently promoted"):
        verify_fragment(output, DATA)
