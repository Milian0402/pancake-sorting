from __future__ import annotations

import sys
from pathlib import Path

import pytest


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from audit_observation_role_universe import (
    collect_observation_role_universe_audit,
    construct_component,
    independent_bond_matchings,
)
from audit_known_role_supports import optional_bond_matchings


def audit():
    if not hasattr(audit, "result"):
        audit.result = collect_observation_role_universe_audit()
    return audit.result


def test_constructed_observation_role_universe_is_closed() -> None:
    result = audit()

    assert result.node_count == 128
    assert result.role_count == 171
    assert result.component_count == 155
    assert result.anchored_component_count == 128
    assert result.free_component_count == 27
    assert result.maximum_roles_at_one_node == 6
    assert result.selector_schedules_well_founded
    assert result.endpoint_cell_vocabulary_complete
    assert result.support_powersets_complete
    assert result.fresh_bond_matchings_complete
    assert not result.historical_generator_recovered
    assert result.failures == ()
    assert result.role_universe_validated


def test_every_role_is_constructed_once_from_context_or_an_earlier_role() -> None:
    result = audit()
    by_node_component = {}
    for row in result.constructors:
        key = (row.source_node, row.component)
        prior = by_node_component.setdefault(key, [])
        assert row.role not in prior
        if row.selector_kind == "topmost_eligible_endpoint":
            assert row.source_role is None
            assert row.construction_index == 0
            assert row.on_failure == "component_absent"
            assert row.excluded_roles
        else:
            assert row.selector_kind == "target_neighbor"
            assert row.source_role is not None
            assert row.excluded_roles == ()
            assert row.on_failure == "role_absent"
            if row.source_role in row.component:
                assert row.source_role in prior
        prior.append(row.role)
    assert sum(len(roles) for roles in by_node_component.values()) == 171


def test_component_with_two_context_anchors_is_rejected() -> None:
    with pytest.raises(ValueError, match="multiple context anchors"):
        construct_component(("test",), ("B",), ("A", "C"))


def test_free_components_exclude_every_earlier_component() -> None:
    result = audit()
    roots_by_node = {}
    for row in result.constructors:
        if row.construction_index == 0:
            roots_by_node.setdefault(row.source_node, []).append(row)

    for roots in roots_by_node.values():
        roots.sort(key=lambda row: row.component_index)
        assert [row.component_index for row in roots] == list(range(len(roots)))
        earlier_roles = set()
        saw_free = False
        for row in roots:
            if row.selector_kind == "topmost_eligible_endpoint":
                saw_free = True
                assert earlier_roles <= set(row.excluded_roles)
            else:
                assert not saw_free
            earlier_roles.update(row.component)


def test_bond_generator_matches_independent_power_set_definition() -> None:
    coordinate = (
        ("A", ("gap", 1, "left-end", "float")),
        ("B", ("gap", 1, "right-end", "float")),
        ("C", ("gap", 1, "left-end", "float")),
    )
    assert set(optional_bond_matchings(coordinate)) == independent_bond_matchings(
        coordinate
    )
