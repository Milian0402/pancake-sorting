from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from check_two_pair_cell_macros import MACROS, replay  # noqa: E402


def test_two_pair_macros_preserve_every_current_block_core():
    for macro in MACROS:
        replay(macro, {"A": 2, "B": 2, "C": 2})
        replay(macro, {"A": 4, "B": 8, "C": 6})
