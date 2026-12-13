#!/usr/bin/env python3
"""Compile the certified persistent 9-9i batch into a stateful controller.

The emitted graph is the complete controller for the branch on which two
successive archived 9-9i actions both return to the exact fine source. It is
not the complete pancake controller: non-returning outcomes and other hidden
P2 leaves remain interfaces for the repaired global graph.
"""

from __future__ import annotations

import argparse
import csv
import json
from dataclasses import asdict, dataclass
from pathlib import Path

from verify_persistent_9_9i_independent import (
    EXPECTED_POLICY,
    OBSERVATION_COST_MICRO,
    ONE_RETURN_DEBT_MICRO,
    SCALE,
    expand_endpoint,
    first_return_histories,
    load_cases,
    load_paths,
    modes_with_sources,
    verify,
    verify_word,
)


@dataclass(frozen=True, slots=True)
class ControllerEdge:
    source: str
    target: str
    kind: str
    action: str
    outcome: str
    physical_flips: int
    observation_cost_micro: int
    net_gain_micro: int
    rank_before: int
    rank_after: int


def compile_edges(data_dir: Path) -> tuple[ControllerEdge, ...]:
    # Run the independent proof gate before emitting any executable policy.
    verify(data_dir)
    mode_rows = modes_with_sources()
    modes = tuple(case for case, _sources in mode_rows)
    fixed = load_paths(
        data_dir / "persistent_9_9i_two_return_fixed_paths.tsv"
    )
    observed_cases = load_cases(
        data_dir / "persistent_9_9i_two_return_observed_cases.tsv"
    )
    observed_paths = load_paths(
        data_dir / "persistent_9_9i_two_return_observed_paths.tsv"
    )

    rows: list[ControllerEdge] = []
    entry = "persistent-9-9i:entry"
    exit_state = "persistent-9-9i:batch-exit"

    for history_name, _core_gap, _old_e_gap in first_return_histories():
        target = f"persistent-9-9i:return-1:{history_name}"
        rows.append(
            ControllerEdge(
                source=entry,
                target=target,
                kind="exact-fine-return",
                action="published-9-9i",
                outcome=history_name,
                physical_flips=6,
                observation_cost_micro=0,
                net_gain_micro=-ONE_RETURN_DEBT_MICRO,
                rank_before=4,
                rank_after=3,
            )
        )

    for index, (_case, sources) in enumerate(mode_rows):
        target = f"persistent-9-9i:return-2:exact-double-{index}"
        for history_name in sources:
            rows.append(
                ControllerEdge(
                    source=(
                        "persistent-9-9i:return-1:" + history_name
                    ),
                    target=target,
                    kind="exact-fine-return",
                    action="published-9-9i",
                    outcome=(
                        f"{history_name}->exact-double-{index}"
                    ),
                    physical_flips=6,
                    observation_cost_micro=0,
                    net_gain_micro=-ONE_RETURN_DEBT_MICRO,
                    rank_before=3,
                    rank_after=2,
                )
            )

    for index, case in enumerate(modes):
        mode_id = f"exact-double-{index}"
        source = f"persistent-9-9i:return-2:{mode_id}"
        if index not in EXPECTED_POLICY:
            depth, cuts = fixed[mode_id]
            slack = verify_word(case, cuts).slack
            rows.append(
                ControllerEdge(
                    source=source,
                    target=exit_state,
                    kind="fixed-word",
                    action=",".join(map(str, cuts)),
                    outcome=mode_id,
                    physical_flips=depth,
                    observation_cost_micro=0,
                    net_gain_micro=slack * SCALE,
                    rank_before=2,
                    rank_after=0,
                )
            )
            continue

        endpoint = EXPECTED_POLICY[index]
        observation = (
            f"persistent-9-9i:observe:{mode_id}@e{endpoint}"
        )
        rows.append(
            ControllerEdge(
                source=source,
                target=observation,
                kind="target-neighbor-observation",
                action=f"observe-endpoint-{endpoint}",
                outcome=f"{mode_id}@e{endpoint}",
                physical_flips=0,
                observation_cost_micro=OBSERVATION_COST_MICRO,
                net_gain_micro=-OBSERVATION_COST_MICRO,
                rank_before=2,
                rank_after=1,
            )
        )
        for child_index, _child in enumerate(
            expand_endpoint(case, endpoint)
        ):
            child_id = f"{mode_id}@e{endpoint}@c{child_index}"
            parent, child = observed_cases[child_id]
            if parent != f"{mode_id}@e{endpoint}":
                raise AssertionError(
                    f"stored observation parent changed for {child_id}"
                )
            depth, cuts = observed_paths[child_id]
            slack = verify_word(child, cuts).slack
            rows.append(
                ControllerEdge(
                    source=observation,
                    target=exit_state,
                    kind="observed-fixed-word",
                    action=",".join(map(str, cuts)),
                    outcome=child_id,
                    physical_flips=depth,
                    observation_cost_micro=0,
                    net_gain_micro=slack * SCALE,
                    rank_before=1,
                    rank_after=0,
                )
            )

    result = tuple(
        sorted(
            rows,
            key=lambda row: (
                row.rank_before,
                row.source,
                row.outcome,
            ),
        )
    )
    verify_graph(result)
    return result


def verify_graph(rows: tuple[ControllerEdge, ...]) -> dict[str, object]:
    if len(rows) != 975:
        raise AssertionError(
            f"controller edge count changed: {len(rows)}"
        )
    if any(row.rank_after >= row.rank_before for row in rows):
        raise AssertionError(
            "controller edge does not decrease the termination rank"
        )
    if any(
        row.physical_flips == 0
        and row.kind != "target-neighbor-observation"
        for row in rows
    ):
        raise AssertionError("unexpected zero-flip controller edge")

    vertices = {row.source for row in rows} | {
        row.target for row in rows
    }
    entry = "persistent-9-9i:entry"
    exit_state = "persistent-9-9i:batch-exit"
    if entry not in vertices or exit_state not in vertices:
        raise AssertionError("controller lost an interface vertex")

    incoming_gain: dict[str, int] = {entry: 0}
    incoming_flips: dict[str, int] = {entry: 0}
    for rank in (4, 3, 2, 1):
        for row in (
            edge for edge in rows if edge.rank_before == rank
        ):
            if row.source not in incoming_gain:
                raise AssertionError(
                    f"unreachable controller state {row.source}"
                )
            candidate_gain = (
                incoming_gain[row.source] + row.net_gain_micro
            )
            candidate_flips = (
                incoming_flips[row.source] + row.physical_flips
            )
            incoming_gain[row.target] = min(
                incoming_gain.get(row.target, candidate_gain),
                candidate_gain,
            )
            incoming_flips[row.target] = max(
                incoming_flips.get(row.target, candidate_flips),
                candidate_flips,
            )

    minimum_margin = incoming_gain.get(exit_state)
    if minimum_margin != 4472:
        raise AssertionError(
            f"controller minimum margin changed: {minimum_margin}"
        )
    if incoming_flips.get(exit_state) != 20:
        raise AssertionError("controller physical-flip bound changed")
    if vertices - set(incoming_gain):
        raise AssertionError("controller contains unreachable states")

    return {
        "scope": "two successive exact fine 9-9i returns",
        "states": len(vertices),
        "edges": len(rows),
        "first_return_modes": sum(
            row.rank_before == 4 for row in rows
        ),
        "first_to_second_edges": sum(
            row.rank_before == 3 for row in rows
        ),
        "two_return_modes": sum(
            row.rank_before == 2
            and row.kind
            in {"fixed-word", "target-neighbor-observation"}
            for row in rows
        ),
        "observation_nodes": sum(
            row.kind == "target-neighbor-observation"
            for row in rows
        ),
        "observation_outcomes": sum(
            row.kind == "observed-fixed-word" for row in rows
        ),
        "minimum_batch_margin_micro": minimum_margin,
        "maximum_physical_flips": incoming_flips[exit_state],
        "termination_rank": {
            "entry": 4,
            "first_return": 3,
            "two_return": 2,
            "observation": 1,
            "exit": 0,
        },
        "global_proof_closed": False,
        "open_interface": (
            "non-fine exits, concrete entry recognition, and every "
            "other hidden P2 successor"
        ),
    }


def write_tsv(
    path: Path, rows: tuple[ControllerEdge, ...]
) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(
            handle,
            fieldnames=list(ControllerEdge.__annotations__),
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(asdict(row) for row in rows)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--data-dir", type=Path, default=Path("data"))
    parser.add_argument("--graph-out", type=Path)
    parser.add_argument("--summary-out", type=Path)
    args = parser.parse_args()
    rows = compile_edges(args.data_dir)
    summary = verify_graph(rows)
    rendered = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.graph_out is not None:
        write_tsv(args.graph_out, rows)
    if args.summary_out is not None:
        args.summary_out.parent.mkdir(parents=True, exist_ok=True)
        args.summary_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
