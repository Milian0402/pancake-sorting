#!/usr/bin/env python3
"""Independently replay every retained n=11 equality macro from issue #20."""
from __future__ import annotations

import argparse
import csv
import importlib.util
import json
import sys
from collections import Counter
from dataclasses import astuple
from pathlib import Path
from types import ModuleType


def load_local(path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location("issue20_local_audit", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def parse_ints(text: str) -> tuple[int, ...]:
    return tuple(int(value) for value in text.split(",") if value)


def replay_kernel(
    kernel: Path,
    out: Path,
    summary_path: Path,
    expect_count: int = 6,
) -> dict[str, object]:
    local = load_local(Path(__file__).with_name("issue20_local_audit.py"))
    with kernel.open(newline="", encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    assert len(rows) == expect_count, (len(rows), expect_count)
    assert len({row["orbit"] for row in rows}) == len(rows)
    assert len({row["permutation"] for row in rows}) == len(rows)

    output_rows: list[dict[str, object]] = []
    feature_counter: Counter[tuple[int, ...]] = Counter()
    path_counter: Counter[tuple[int, ...]] = Counter()
    for row in rows:
        start = parse_ints(row["permutation"])
        cuts = parse_ints(row["flips"])
        depth = int(row["depth"])
        assert len(start) == 11
        assert len(cuts) == depth == 10
        assert all(2 <= cut <= len(start) for cut in cuts)

        start_potential = local.potential_original(start)
        assert start_potential == local.potential_atom(start) == int(row["base"])
        assert int(row["value"]) == start_potential
        assert int(row["slack"]) == 0
        feature_counter[astuple(local.features(start))] += 1

        current = start
        cumulative_surplus = 0
        for step, cut in enumerate(cuts, start=1):
            before = local.features(current)
            before_potential = local.potential_original(current)
            after_state = local.flip(current, cut)
            after = local.features(after_state)
            after_potential = local.potential_original(after_state)
            kind = local.flip_kind(current, cut)
            raw = local.raw_drop(before, after)
            kappa = local.correction_drop(before, after)
            drop = before_potential - after_potential
            assert drop == raw + kappa
            cumulative_surplus += drop - 14
            output_rows.append(
                {
                    "orbit": row["orbit"],
                    "start": row["permutation"],
                    "step": step,
                    "cut": cut,
                    "kind": kind,
                    "raw_drop": raw,
                    "kappa": kappa,
                    "drop": drop,
                    "step_surplus": drop - 14,
                    "cumulative_surplus": cumulative_surplus,
                    "before": ",".join(map(str, current)),
                    "after": ",".join(map(str, after_state)),
                }
            )
            current = after_state

        assert 14 * depth + local.potential_original(current) == start_potential
        assert cumulative_surplus == 0
        assert local.features(current).singleton == 0
        assert local.features(current).block == 1
        path_counter[cuts] += 1

    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(output_rows[0]), delimiter="\t")
        writer.writeheader()
        writer.writerows(output_rows)

    summary: dict[str, object] = {
        "kernel_count": len(rows),
        "depth": 10,
        "all_macros_replayed": True,
        "all_zero_slack": True,
        "all_terminal": True,
        "feature_vectors": [
            {"features": list(key), "count": value}
            for key, value in sorted(feature_counter.items())
        ],
        "paths": [
            {"flips": list(key), "count": value}
            for key, value in sorted(path_counter.items())
        ],
        "states": [row["permutation"] for row in rows],
    }
    summary_path.parent.mkdir(parents=True, exist_ok=True)
    summary_path.write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    return summary


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--kernel", type=Path, default=Path("data/issue20_n11_kernel.tsv")
    )
    parser.add_argument(
        "--out", type=Path, default=Path("data/issue20_n11_kernel_replay.tsv")
    )
    parser.add_argument(
        "--summary",
        type=Path,
        default=Path("data/issue20_n11_kernel_summary.json"),
    )
    parser.add_argument("--expect-count", type=int, default=6)
    args = parser.parse_args()

    summary = replay_kernel(args.kernel, args.out, args.summary, args.expect_count)
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
