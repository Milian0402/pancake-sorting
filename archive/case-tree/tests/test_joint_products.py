from __future__ import annotations

import sys
from functools import lru_cache
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_joint_products import (
    MAX_COORDINATES,
    MAX_ORDERINGS_PER_COORDINATE,
    MAX_STRATA,
    collect_joint_product_audit,
    insertion_orders,
    realize_coordinate,
)
from audit_near_record_p2 import replay as replay_repair


@lru_cache(maxsize=1)
def audit():
    return collect_joint_product_audit(
        ROOT / "data" / "published_18_11_certificate.txt.gz"
    )


def test_full_joint_coordinate_census_is_bounded_and_fail_closed() -> None:
    result = audit()

    assert result.multi_node_count == 28
    assert result.renamed_node_count == 6
    assert result.stratum_count == 36
    assert result.coordinate_count == 614
    assert result.realization_count == 633
    assert result.direct_count == 526
    assert result.witnessed_count == 20
    assert result.surplus_count == 0
    assert result.repair_count == 0
    assert result.erasure_count == 0
    assert result.mixed_count == 28
    assert result.incompatible_count == 40
    assert result.unbuildable == ()
    assert result.unresolved == ()
    assert result.coordinates_complete
    assert result.atomic_bonds_validated
    assert not result.observation_schema_validated
    assert not result.complete


def test_resource_caps_are_pinned() -> None:
    assert MAX_STRATA == 64
    assert MAX_COORDINATES == 10_000
    assert MAX_ORDERINGS_PER_COORDINATE == 120

    cell = ("gap", 0, "singleton", "float")
    operations = tuple((role, cell, None) for role in "ABCDEF")
    with pytest.raises(ValueError, match="insertion orders"):
        insertion_orders(operations)


def test_every_same_anchor_order_is_realized() -> None:
    coordinate = (
        ("X", ("gap", 0, "singleton", "float")),
        ("Y", ("gap", 0, "singleton", "float")),
    )
    operations = tuple((role, cell, None) for role, cell in coordinate)

    assert len(insertion_orders(operations)) == 2
    assert realize_coordinate(("_",), coordinate, ()) == (
        ("_", "X", "_", "Y", "_"),
        ("_", "Y", "_", "X", "_"),
    )


def test_fusion_precedes_same_anchor_gap_insertion() -> None:
    coordinate = (
        ("X", ("gap", 1, "singleton", "top")),
        ("Y", ("fuse", 1, "left")),
    )
    operations = tuple((role, cell, None) for role, cell in coordinate)

    assert insertion_orders(operations) == (
        (
            ("Y", ("fuse", 1, "left"), None),
            ("X", ("gap", 1, "singleton", "top"), None),
        ),
    )
    assert realize_coordinate(("B", "_", "~A"), coordinate, ()) == (
        ("B", "X", "_", "Y~A"),
    )


def test_mandatory_bond_is_inserted_as_one_atomic_object() -> None:
    coordinate = (
        ("I", ("gap", 0, "left-end", "float")),
        ("J", ("gap", 0, "right-end", "float")),
    )

    assert realize_coordinate(("_",), coordinate, (("I", "J"),)) == (
        ("_", "I~J", "_"),
    )


def test_emitted_routes_cover_all_of_their_realizations() -> None:
    result = audit()

    assert len(result.routes) == 574
    assert all(len(route.source_node) > 1 for route in result.routes)
    assert all(route.source_node != ("9", "1") for route in result.routes)
    assert all(route.realizations_checked >= 1 for route in result.routes)
    assert all(not route.executable for route in result.routes)


def test_backtracking_subsumption_removes_ad_hoc_joint_routes() -> None:
    routes = audit().routes

    assert not [route for route in routes if route.route_kind == "erasure"]
    assert not [route for route in routes if route.route_kind == "repair"]
    assert all(
        route.route_kind == "child"
        for route in routes
        if route.source_node in {
            ("3", "1", "c", "j", "i"),
            ("3", "3", "h"),
        }
    )


def test_repair_macro_replays_independently_at_18_over_11() -> None:
    state = "B~C _ ~Q _ P~A I _ D _ H _"
    replayed = replay_repair(state, (3, 4), (18, 24, 11))

    assert (
        replayed.delta_singletons,
        replayed.delta_blocks,
        replayed.flips,
        replayed.gain,
    ) == (0, -1, 2, 2)
