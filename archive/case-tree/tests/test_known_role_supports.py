from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_known_role_supports import (
    collect_known_role_support_audit,
    erase_parent_placeholders,
    optional_bond_matchings,
)


def audit():
    if not hasattr(audit, "result"):
        audit.result = collect_known_role_support_audit()
    return audit.result


def test_every_known_role_support_product_is_discharged() -> None:
    result = audit()

    assert result.node_count == 29
    assert result.alias_overapprox_node_count == 7
    assert result.raw_role_count == 72
    assert result.support_count == 232
    assert result.coordinate_count == 2_670
    assert result.realization_count == 5_353
    assert result.direct_count == 1_631
    assert result.witnessed_count == 702
    assert result.surplus_count == 0
    assert result.mixed_count == 77
    assert result.incompatible_count == 260
    assert len(result.routes) == 2_410
    assert result.unresolved == ()
    assert result.complete


def test_positional_aliases_are_conservatively_overapproximated() -> None:
    result = audit()

    assert result.positional_alias_dependence_eliminated
    assert not result.role_universe_validated
    assert (("9", "1"), ("G", "H", "I")) in result.full_supports
    assert (
        ("8", "8"),
        ("E", "H", "I", "J", "K", "S"),
    ) in result.full_supports


def test_optional_fresh_bonds_are_disjoint_and_exhaustive() -> None:
    coordinate = (
        ("A", ("gap", 1, "left-end", "float")),
        ("B", ("gap", 1, "right-end", "float")),
        ("C", ("gap", 1, "left-end", "float")),
    )
    assert optional_bond_matchings(coordinate) == (
        (),
        (("A", "B"),),
        (("C", "B"),),
    )


def test_parent_aliases_are_relaxed_before_raw_roles_are_crossed() -> None:
    assert erase_parent_placeholders(
        ("B~C", "_", "D", "#1", "_", "~A", "_")
    ) == ("B~C", "_", "D", "_", "~A", "_")

def test_every_coordinate_has_one_fail_closed_disposition() -> None:
    result = audit()

    assert len({route.route_id for route in result.routes}) == len(result.routes)
    assert len(result.routes) + result.incompatible_count == result.coordinate_count
    assert all(route.realizations_checked > 0 for route in result.routes)
