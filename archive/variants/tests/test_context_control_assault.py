from __future__ import annotations

import csv
import sys
from dataclasses import dataclass
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from verify_published_certificate import pinned_start  # noqa: E402
from context_control_assault import (  # noqa: E402
    DEFAULT_LEAF,
    NoTerminatingPolicy,
    SearchConfig,
    leaf_names_from_results,
    make_solver,
    select_terminating_policy,
    selected_leaf_names,
    translate_published_leaf,
)
from cyclic_cases import ANON, free_endpoints  # noqa: E402


def test_p1_leaf_translation_retains_hidden_block_ends() -> None:
    case = translate_published_leaf(pinned_start(DEFAULT_LEAF))
    assert case.tokens[0] == (0, 1)
    assert case.tokens[3] == (3, ANON)
    assert case.tokens[5] == (ANON, 4)
    assert sum(token is not None for token in case.tokens) == 9
    assert len(case.edges) == 5
    assert free_endpoints(case)


def test_results_selection_is_status_scoped(tmp_path: Path) -> None:
    path = tmp_path / "results.tsv"
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=["name", "status"],
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(
            [
                {"name": "a", "status": "cracked"},
                {"name": "b", "status": "holds"},
                {"name": "c", "status": "resource_limit"},
            ]
        )
    assert leaf_names_from_results(path, {"holds"}) == ["b"]
    assert selected_leaf_names([], path, {"holds", "resource_limit"}) == [
        "b",
        "c",
    ]


def test_default_leaf_is_the_exact_p1_obstruction() -> None:
    assert selected_leaf_names([], None, {"holds"}) == [DEFAULT_LEAF]


def test_context_solver_uses_clean_zero_cost_bookkeeping() -> None:
    case = translate_published_leaf(pinned_start(DEFAULT_LEAF).replace("|", " "))
    config = SearchConfig(
        18,
        24,
        11,
        token_cap=12,
        credit_cap_flips=4,
        explore_budget=100,
        batch=8,
    )
    assert config.weights().micro_charge() == 0
    solver = make_solver([case], config)
    assert len(solver.root_ids) == 1
    root = solver.root_ids[0]
    solver.expand(root)
    actions = solver.raw_actions[root]
    assert actions is not None
    assert any(action.kind == "anonymize" for action in actions)
    assert any(action.kind == "observe" for action in actions)
    assert all(action.cost == 0 for action in actions if not action.flips)


@dataclass(frozen=True)
class FakeOutcome:
    case: str
    drop: int = 0


@dataclass(frozen=True)
class FakeAction:
    name: str
    flips: int
    outcomes: tuple[FakeOutcome, ...]
    cost: int = 0

    def label(self) -> str:
        return self.name


class FakeGame:
    def __init__(self, actions: dict[str, list[FakeAction]]) -> None:
        self.actions = actions
        self.states = {name: name for name in actions}

    @staticmethod
    def state_id(case: str) -> str:
        return case


def physical(name: str, *targets: str) -> FakeAction:
    return FakeAction(
        name,
        1,
        tuple(FakeOutcome(target, drop=1) for target in targets),
        cost=1,
    )


def logical(name: str, *targets: str) -> FakeAction:
    return FakeAction(name, 0, tuple(FakeOutcome(target) for target in targets))


def test_termination_policy_ranks_bookkeeping_before_a_physical_cycle() -> None:
    game = FakeGame(
        {
            "setup": [logical("observe:0", "flip")],
            "flip": [physical("flip:1", "setup")],
        }
    )
    policy, rank = select_terminating_policy(
        game,
        {"setup": 0, "flip": 0},
        ["setup"],
        sink_test=lambda _state: False,
    )
    assert policy == {"flip": "flip:1", "setup": "observe:0"}
    assert rank == {"flip": 0, "setup": 1}


def test_termination_policy_rejects_a_pure_zero_flip_scc() -> None:
    game = FakeGame(
        {
            "a": [logical("observe:0", "b")],
            "b": [logical("forget:1", "a")],
        }
    )
    with pytest.raises(NoTerminatingPolicy) as caught:
        select_terminating_policy(
            game,
            {"a": 0, "b": 0},
            ["a"],
            sink_test=lambda _state: False,
        )
    assert caught.value.missing_roots == ("a",)


def test_termination_policy_rejects_physical_escape_to_zero_flip_trap() -> None:
    game = FakeGame(
        {
            "root": [physical("flip:1", "trap")],
            "trap": [logical("observe:0", "trap")],
        }
    )
    with pytest.raises(NoTerminatingPolicy):
        select_terminating_policy(
            game,
            {"root": 0, "trap": 0},
            ["root"],
            sink_test=lambda _state: False,
        )