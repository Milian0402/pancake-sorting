from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_root_case_classifier import (
    collect_root_case_audit,
    validate_symbolic_decision_partition,
)
from verify_root_case_classifier import verify


def test_root_classifier_is_total_and_unique() -> None:
    audit = collect_root_case_audit()

    assert audit.complete
    assert audit.permutation_count == 409_104
    assert audit.terminal_count == 78
    assert audit.nonterminal_count == 409_026
    assert dict(audit.case_counts) == {
        1: 279_528,
        2: 17_638,
        3: 7_654,
        4: 73_652,
        5: 15_316,
        6: 2_592,
        7: 3_384,
        8: 5_962,
        9: 3_300,
    }


def test_endpoint_role_partition_is_symbolically_total_and_unique() -> None:
    assert validate_symbolic_decision_partition() == (True, True)


def test_independent_root_classifier_reproduces_the_census() -> None:
    report = verify()

    assert report["verified"]
    assert report["classification_total"]
    assert report["classification_unique"]
    assert report["root_coverage_independently_derived"]
