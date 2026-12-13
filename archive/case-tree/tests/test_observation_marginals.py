from __future__ import annotations

import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_observation_marginals import (
    MAX_MULTI_NODES,
    MAX_OBLIGATIONS,
    MAX_ROLES,
    LeafWitnessIndex,
    _shape_subsumes,
    collect_observation_marginal_audit,
)


@lru_cache(maxsize=1)
def audit():
    return collect_observation_marginal_audit(
        ROOT / "data" / "published_18_11_certificate.txt.gz"
    )


def test_parent_derived_marginal_census_is_bounded_and_fail_closed() -> None:
    result = audit()

    assert result.multi_node_count == 28
    assert result.renamed_node_count == 6
    assert result.role_count == 69
    assert result.expected_cell_count == 3_124
    assert result.observed_cell_count == 415
    assert result.omitted_cell_count == 2_709
    assert result.elastic_count == 827
    assert result.witnessed_count == 1_882
    assert result.surplus_count == 0
    assert len(result.routes) == 2_709
    assert result.unresolved == ()
    assert result.complete


def test_every_omitted_marginal_has_an_explicit_route() -> None:
    route_kinds = Counter(route.route_kind for route in audit().routes)

    assert route_kinds == {"gap_elasticity": 827, "witness": 1_882}
    assert len({route.route_id for route in audit().routes}) == 2_709


def test_witness_shape_filter_only_rejects_impossible_object_counts() -> None:
    assert _shape_subsumes(
        ("singleton", "gap", "block"),
        ("singleton", "gap", "singleton", "block"),
    )
    assert not _shape_subsumes(
        ("block", "gap", "block"),
        ("block", "gap", "singleton"),
    )

    index = LeafWitnessIndex({("leaf",): ("A", "_", "C~")})
    assert index.find(("D", "_", "E", "F~")) is not None
    assert index.find(("C", "_", "D")) is None


def test_resource_caps_are_pinned() -> None:
    assert MAX_MULTI_NODES == 64
    assert MAX_ROLES == 160
    assert MAX_OBLIGATIONS == 20_000
