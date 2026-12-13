from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from anchored_physical_runtime import (
    History,
    LocalShape,
    ProjectedClose,
    ProjectedHiddenAdvance,
    ProjectedVisibleAdvance,
    RuntimeState,
    build_label_cycle,
    fully_visible_window,
    verify_runtime,
)


def test_runtime_advances_actual_history_before_projection() -> None:
    cycle = build_label_cycle(
        (
            LocalShape.FORWARD_BLOCK,
            LocalShape.SINGLETON,
            LocalShape.REVERSE_BLOCK,
        )
    )
    history = History.initial(cycle)
    window = fully_visible_window(cycle)

    first = RuntimeState(history, window).projected_step()
    assert isinstance(first, ProjectedVisibleAdvance)
    assert first.physical.bond.source_identity == history.current.identity
    assert first.physical.bond.target_identity == first.physical.next_component.identity
    assert first.physical.after.visited[-1] == first.physical.next_component

    hidden_identity = first.physical.after.remaining[0].identity
    hidden_window = window.forget(hidden_identity)
    hidden = RuntimeState(first.physical.after, hidden_window).projected_step()
    assert isinstance(hidden, ProjectedHiddenAdvance)
    assert hidden.physical.next_component.identity == hidden_identity
    assert hidden.physical.after.remaining == ()

    close_window = fully_visible_window(cycle)
    close = RuntimeState(hidden.physical.after, close_window).projected_step()
    assert isinstance(close, ProjectedClose)
    assert close.physical.bond.target_identity == cycle.anchor.identity
    assert close.physical.bond.target_port == cycle.anchor.incoming_port


def test_runtime_regression_exercises_every_physical_class() -> None:
    report = verify_runtime(maximum_components=6)
    assert report["cycles"] > 0
    assert report["visible_advances"] > 0
    assert report["hidden_advances"] > 0
    assert report["exact_wraparound_closures"] > 0
    assert report["forgetting_history_checks"] > 0
    assert report["histories_constructed"] > 0
    assert report["histories_advanced"] > 0
    assert report["fresh_visible_identity_checks"] > 0
    assert report["fresh_hidden_identity_checks"] > 0
    assert report["full_traversal_closure_checks"] > 0
    assert report["one_component_closure_checks"] == 3
    assert report["block_opposite_port_checks"] == 2
    assert report["forgetting_identity_checks"] > 0
    assert report["stable_identity_before_projection"]
    assert report["history_advanced_after_every_nonclosure"]
    assert report["canonical_ids_used_as_physical_identity"] is False
