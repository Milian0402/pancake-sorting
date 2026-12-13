from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_executable_coverage_routes import (  # noqa: E402
    collect_executable_coverage_audit,
)
from verify_executable_coverage_routes import verify  # noqa: E402


def test_every_coverage_route_has_a_physical_zero_flip_target() -> None:
    audit = collect_executable_coverage_audit()
    assert audit.phase1_obligation_count == 4_386
    assert audit.joint_class_obligation_count == 11
    assert len(audit.edges) == 4_397
    assert audit.direct_elastic_edge_count == 4_284
    assert audit.direct_witness_edge_count == 81
    assert audit.surplus_redispatch_edge_count == 32
    assert audit.joint_unique_target_count == 11
    assert audit.joint_ambiguous_target_count == 0
    assert audit.induction_target_count == 0
    assert dict(audit.target_kind_counts) == {
        "dispatch_node": 94,
        "macro_leaf": 4_271,
        "root_case": 32,
    }
    assert audit.complete


def test_independent_executable_coverage_verifier_matches() -> None:
    report = verify()
    assert report["verified"] is True
    assert report["typed_edges"] == 4_397
    assert report["direct_elastic"] == 4_284
    assert report["direct_witness"] == 81
    assert report["surplus_redispatch"] == 32
    assert report["induction_targets"] == 0
    assert report["coverage_routes_embedded_as_executable_edges"] is True
