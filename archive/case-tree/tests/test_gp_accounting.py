from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from check_gp_accounting import check  # noqa: E402


def test_13_8_debt_is_confined_to_cases_3_8_9():
    result = check(
        ROOT / "data" / "gp_case_accounting.tsv",
        singleton=13,
        block=18,
        flip=8,
    )
    assert result["debt_cases"] == ["case_3", "case_8", "case_9"]
    assert result["zero_cases"] == ["case_1"]
    assert result["compound_slack"] == {"compound_3_3": 6, "compound_8_8": 7}


def test_18_11_compound_moves_repay_the_published_debt():
    result = check(
        ROOT / "data" / "gp_case_accounting.tsv",
        singleton=18,
        block=24,
        flip=11,
    )
    assert result["debt_cases"] == ["case_3", "case_8", "case_9"]
    assert result["zero_cases"] == []
    assert result["compound_slack"] == {"compound_3_3": 7, "compound_8_8": 9}
