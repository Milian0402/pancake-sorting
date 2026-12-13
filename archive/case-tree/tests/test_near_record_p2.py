from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from audit_near_record_p2 import TARGET, audit, write_tsv  # noqa: E402
from verify_near_record_p2 import verify_file  # noqa: E402


def test_target_is_exactly_one_over_1100_below_record() -> None:
    A, B, C = TARGET
    assert Fraction(A, C) == Fraction(18, 11) - Fraction(1, 1100)
    assert 5 * A - B == 6 * C
    assert A + 2 * B == 6 * C - 11


def test_exact_audit_reproduces_retained_table(tmp_path: Path) -> None:
    generated = tmp_path / "near_record_p2_probe.tsv"
    rows = audit(max_depth=8)
    write_tsv(rows, generated)
    retained = ROOT / "data" / "near_record_p2_probe.tsv"
    assert generated.read_bytes() == retained.read_bytes()

    by_name = {row.name: row for row in rows}
    assert by_name["3-1a-q"].cuts == (2, 11, 9, 2, 9, 3, 4)
    assert by_name["9-1b-p"].cuts == (2, 11, 9, 2, 9, 5, 2)
    assert by_name["8-1b-p"].status == "holds_through_depth"


def test_independent_endpoint_quotient_verifies_every_row() -> None:
    rows = verify_file(ROOT / "data" / "near_record_p2_probe.tsv")
    assert len(rows) == 9
    by_name = {row.name: row for row in rows}
    assert by_name["3-1a-q"].gain == 92
    assert by_name["9-1b-p"].gain == 92
    assert by_name["8-1b-p"].status == "holds_through_depth"
    assert by_name["8-1b-p"].distinct_states == 16_402
    assert by_name["8-1b-p"].generated_edges == 176_927
