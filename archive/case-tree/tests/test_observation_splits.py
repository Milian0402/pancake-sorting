from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from audit_observation_splits import expand_rows, group_key  # noqa: E402
from audit_persistent_9_9i_modes import (  # noqa: E402
    exact_double_persistent_return_modes,
)


def test_mode_zero_expands_every_free_endpoint() -> None:
    case = exact_double_persistent_return_modes()[0]
    rows = expand_rows([("exact-double-0", "", case)])
    groups = {group_key(case_id) for case_id, _parents, _case in rows}
    assert groups == {
        "exact-double-0@e2",
        "exact-double-0@e3",
        "exact-double-0@e7",
        "exact-double-0@e8",
        "exact-double-0@e10",
        "exact-double-0@e12",
    }
    assert len(rows) == 166
