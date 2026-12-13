from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
MODULE_PATH = ROOT / "src" / "verify_record_1799_1100_gate.py"
SPEC = importlib.util.spec_from_file_location(
    "verify_record_1799_1100_gate", MODULE_PATH
)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = MODULE
SPEC.loader.exec_module(MODULE)


def _row(
    group_index: int,
    leaves: list[str],
    debt: int,
    *,
    status: str = "paying",
) -> dict[str, object]:
    row: dict[str, object] = {
        "group_index": group_index,
        "leaves": leaves,
        "leaf_count": len(leaves),
        "debt": debt,
        "initial_objects": ["A", "B"],
        "status": status,
        "states": 1,
        "expanded": 1,
        "maximum_setup": 0,
        "seconds": 0.0,
    }
    if status == "paying":
        row.update(
            {
                "cuts": [1],
                "depth": 1,
                "setup_flips": 0,
                "contractions": 1,
                "gain": debt,
                "net_margin": 0,
                "final_objects": ["A~B"],
            }
        )
    else:
        row.update(
            {
                "best_gain": debt - 1,
                "best_cuts": [],
                "best_final_objects": ["A", "B"],
            }
        )
    return row


def _write_shard(
    path: Path,
    *,
    shard_index: int,
    shard_count: int,
    total_groups: int,
    rows: list[dict[str, object]],
) -> None:
    payload = {
        "schema": MODULE.SCHEMA,
        "weights": MODULE.WEIGHTS,
        "total_groups": total_groups,
        "shard_index": shard_index,
        "shard_count": shard_count,
        "selected_groups": len(rows),
        "selected_leaves": sum(int(row["leaf_count"]) for row in rows),
        "paying_groups": sum(row["status"] == "paying" for row in rows),
        "refuted_groups": sum(row["status"] == "refuted" for row in rows),
        "resource_limited_groups": sum(
            row["status"] == "resource_limit" for row in rows
        ),
        "paying_leaves": sum(
            int(row["leaf_count"])
            for row in rows
            if row["status"] == "paying"
        ),
        "rows": rows,
    }
    path.write_text(json.dumps(payload), encoding="utf-8")


def test_complete_partition_is_accepted_but_does_not_claim_theorem(tmp_path: Path) -> None:
    first = tmp_path / "shard-0.json"
    second = tmp_path / "shard-1.json"
    _write_shard(
        first,
        shard_index=0,
        shard_count=2,
        total_groups=2,
        rows=[_row(0, [f"leaf-{index}" for index in range(307)], 11)],
    )
    _write_shard(
        second,
        shard_index=1,
        shard_count=2,
        total_groups=2,
        rows=[_row(1, ["leaf-307"], 22)],
    )

    report = MODULE.verify_shards([first, second])
    assert report["status"] == "all-deficient-exit-search-witnesses-present"
    assert report["deficient_leaves"] == 308
    assert report["debt_census"] == {"11": 307, "22": 1}
    assert report["minimum_net_margin"] == 0
    assert report["record_theorem_proved"] is False
    assert report["independent_replay_required"] is True
    assert report["star_leaf_discharge_required"] is True
    assert report["termination_certificate_required"] is True


def test_missing_shard_fails_closed(tmp_path: Path) -> None:
    first = tmp_path / "shard-0.json"
    _write_shard(
        first,
        shard_index=0,
        shard_count=2,
        total_groups=2,
        rows=[_row(0, [f"leaf-{index}" for index in range(307)], 11)],
    )
    with pytest.raises(MODULE.GateFailure, match="incomplete shard partition"):
        MODULE.verify_shards([first])


def test_nonpaying_group_fails_closed(tmp_path: Path) -> None:
    shard = tmp_path / "shard.json"
    rows = [
        _row(
            0,
            [*([f"leaf-{index}" for index in range(307)]), "leaf-307"],
            11,
            status="resource_limit",
        )
    ]
    _write_shard(
        shard,
        shard_index=0,
        shard_count=1,
        total_groups=1,
        rows=rows,
    )
    with pytest.raises(MODULE.GateFailure, match="not paying"):
        MODULE.verify_shards([shard])


def test_duplicate_leaf_fails_closed(tmp_path: Path) -> None:
    shard = tmp_path / "shard.json"
    row = _row(0, ["duplicate", "duplicate"], 11)
    _write_shard(
        shard,
        shard_index=0,
        shard_count=1,
        total_groups=1,
        rows=[row],
    )
    with pytest.raises(MODULE.GateFailure, match="leaf count or uniqueness"):
        MODULE.verify_shards([shard])
