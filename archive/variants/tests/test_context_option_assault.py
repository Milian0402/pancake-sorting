from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from context_control_assault import SearchConfig  # noqa: E402
from context_option_assault import (  # noqa: E402
    compile_published_option,
    make_option_solver,
    published_cut,
    run_one,
)
from verify_context_option import derive_published_option  # noqa: E402
from verify_published_certificate import Case as PublishedCase  # noqa: E402


def simple_published_case() -> PublishedCase:
    return PublishedCase(
        "simple",
        ("B~A| C _", "A~B~C _"),
        0,
        -1,
        1,
        -7,
    )


def control_config() -> SearchConfig:
    return SearchConfig(
        18,
        24,
        11,
        token_cap=4,
        credit_cap_flips=4,
        explore_budget=100,
        batch=8,
    )


def test_published_cut_includes_the_first_object_boundary() -> None:
    assert published_cut("B~A| C _") == 1


def test_atomic_option_matches_independent_primitive_expansion() -> None:
    published = simple_published_case()
    config = control_config()
    weights = config.weights()
    generated = compile_published_option(published, weights)
    derived = derive_published_option(
        published,
        config.singleton,
        config.block,
        config.flip_cost,
        weights.scale,
    )
    assert generated.flips == 1
    assert generated.cost == weights.flip_charge()
    assert {
        (outcome.case, outcome.drop) for outcome in generated.outcomes
    } == set(derived.values())


def test_simple_control_option_closes_and_verifies(tmp_path: Path) -> None:
    report = run_one(
        simple_published_case(),
        control_config(),
        tmp_path / "simple.tsv",
    )
    assert report["verdict"] == "feasible"
    option = report["option"]
    verification = option["verification"]
    assert verification["context_option_verified"] is True
    assert verification["published_option_replayed"] is True
    assert verification["returns"] >= 1


def test_progress_successor_is_a_fixed_reserve_sink() -> None:
    published = simple_published_case()
    config = control_config()
    solver, root_case, option = make_option_solver(published, config)
    progress = [
        outcome.case
        for outcome in option.outcomes
        if sum(token is not None for token in outcome.case.tokens)
        < sum(token is not None for token in root_case.tokens)
    ]
    assert progress
    child = solver.intern(progress[0])
    assert solver.sink[child] is True
    assert solver.high[child] == solver.reserve
    assert solver.low[child] == solver.reserve
