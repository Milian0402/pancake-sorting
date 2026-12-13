#!/usr/bin/env python3
"""Fail-closed audit of recurrence after the two hard 8-8c repairs.

The anchored tables end at a physical contraction and then reset to the
ordinary root.  A bounded additive allowance is valid only if that reset
cannot encounter an uncompensated hard repair again.  This audit records the
obstruction in the current one-root quotient without claiming that the
quotient self-edge has a concrete physical realization.

For each hard leaf, the committed policy contains a zero-gain path from its
root to an anchor-close row.  The retained two-flip continuation then performs
an S+B -> B contraction.  Its potential drop is 1799 while the two flips cost
2200, so the conservative edge back to the same universal root has gain -401.
No bounded vertex credit can repair a negative self-cycle: the vertex credit
cancels after one traversal.

Closing the proof therefore requires one of two independently checkable facts:

* classify every concrete post-contraction reset successor and prove that all
  recurrent cycles have nonnegative total gain; or
* replace the deficient continuation/policy by a paying one.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import json
from pathlib import Path


SINGLETON = 1799
BLOCK = 2395
FLIP_COST = 1100

POLICIES = {
    "8-8c-a": {
        "file": "anchored_terminal_8_8c_a_closed.tsv.gz",
        "path": (
            "s1", "s2", "s8", "s13", "s17", "s20", "s100",
            "s142", "s1519", "s1538",
        ),
    },
    "8-8c-n": {
        "file": "anchored_terminal_8_8c_n_closed.tsv.gz",
        "path": (
            "s1", "s2", "s8", "s13", "s16", "s22", "s87",
            "s143", "s370", "s553",
        ),
    },
}


def _read_rows(path: Path) -> list[dict[str, str]]:
    with gzip.open(path, "rt", encoding="ascii", newline="") as handle:
        return list(csv.DictReader(handle, delimiter="\t"))


def _edge_row(
    rows: list[dict[str, str]], source: str, target: str
) -> dict[str, str]:
    matches = [
        row
        for row in rows
        if row["state"] == source
        and row["target"] == target
        and row["tag"] != "anchor-close"
    ]
    if len(matches) != 1:
        raise AssertionError(f"expected one policy edge {source}->{target}")
    return matches[0]


def _closure_row(rows: list[dict[str, str]], source: str) -> dict[str, str]:
    matches = [
        row
        for row in rows
        if row["state"] == source and row["tag"] == "anchor-close"
    ]
    if len(matches) != 1:
        raise AssertionError(f"expected one anchor-close row at {source}")
    return matches[0]


def verify(root: Path | None = None) -> dict[str, object]:
    if root is None:
        root = Path(__file__).resolve().parents[1]
    data = root / "data"
    witnesses: list[dict[str, object]] = []

    before_potential = BLOCK + 2 * SINGLETON
    after_potential = BLOCK + SINGLETON
    continuation_gain = before_potential - after_potential - 2 * FLIP_COST
    if (before_potential, after_potential, continuation_gain) != (5993, 4194, -401):
        raise AssertionError("hard S+B continuation arithmetic changed")

    for leaf, spec in POLICIES.items():
        rows = _read_rows(data / str(spec["file"]))
        path = tuple(str(state) for state in spec["path"])
        edge_rows = [
            _edge_row(rows, source, target)
            for source, target in zip(path, path[1:])
        ]
        edge_gains = [int(row["drop"]) - int(row["cost"]) for row in edge_rows]
        if edge_gains != [0] * (len(path) - 1):
            raise AssertionError(f"{leaf}: retained root-to-close path is not zero gain")

        close = _closure_row(rows, path[-1])
        if (
            close["tokens"] != "0,1;g;2,2;g;3,3;g"
            or close["edges"] != "2-3"
            or close["action"] != "observe:2"
            or int(close["drop"]) != 0
            or int(close["cost"]) != 0
        ):
            raise AssertionError(f"{leaf}: conservative recurrence witness changed")

        cycle_gain = sum(edge_gains) + continuation_gain
        if cycle_gain != -401:
            raise AssertionError(f"{leaf}: conservative cycle gain changed")
        witnesses.append(
            {
                "leaf": leaf,
                "root_to_close_path": list(path),
                "root_to_close_gain": sum(edge_gains),
                "close_state": path[-1],
                "close_tokens": close["tokens"],
                "continuation_cuts": [1, 2],
                "continuation_before_potential": before_potential,
                "continuation_after_potential": after_potential,
                "continuation_flip_cost": 2 * FLIP_COST,
                "continuation_gain": continuation_gain,
                "conservative_same_root_cycle_gain": cycle_gain,
            }
        )

    return {
        "schema": "hard-recurrence-obstruction-v1",
        "status": "blocked",
        "witnesses": witnesses,
        "universal_root_reweighting_feasible": False,
        "reason": (
            "each conservative same-root edge has gain -401, and bounded "
            "mode credit cancels on a self-cycle"
        ),
        "physical_same_hard_successor_constructed": False,
        "physical_nonrecurrence_proved": False,
        "exact_successor_obligation": (
            "materialize the full post-close physical stack and stable target "
            "history for every close outcome; classify its ordinary root/tree "
            "successor; add exact episode gains; prove every directed cycle "
            "has nonnegative total gain"
        ),
        "record_theorem_use_permitted": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    report = verify()
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    print(rendered, end="")
    if args.json_out is not None:
        args.json_out.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
