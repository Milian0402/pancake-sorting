from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from check_one_pair_reduction import check_n  # noqa: E402


def test_one_pair_reduction_is_exhaustive_through_eight():
    assert check_n(2) == 0
    assert check_n(4) == 4
    assert check_n(6) == 138
    assert check_n(8) == 2296
