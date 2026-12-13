"""Regression checks for the September paired-block accounting boundary."""
from pathlib import Path
import runpy
import subprocess
import sys

import pytest


CHECKER = (Path(__file__).resolve().parents[1] / "research" / "2026-09-13"
           / "checks" / "faster_replay.py")
counts = runpy.run_path(str(CHECKER))["counts"]


@pytest.mark.parametrize("optimized", [False, True])
def test_rejects_partners_split_across_committed_blocks(optimized):
    # Both partners are used, but 2 and 3 belong to different blocks.
    # Run in both modes so the verifier cannot rely on removable asserts.
    code = (
        "import runpy, sys\n"
        "counts = runpy.run_path(sys.argv[1])['counts']\n"
        "counts([0,1,2,3,4,5], {(0,1),(1,2),(3,4),(4,5)})\n"
    )
    result = subprocess.run(
        [sys.executable, *(["-O"] if optimized else []), "-c", code, str(CHECKER)],
        capture_output=True, text=True,
    )
    assert result.returncode != 0
    assert "each committed block must be pair-closed" in result.stderr


@pytest.mark.parametrize("stack, committed, expected", [
    ([0, 1, 2, 3, 4, 5], set(), (3, 0, 0)),
    ([0, 1, 2, 3, 4, 5], {(0, 1), (2, 3)}, (1, 2, 1)),
    ([0, 1, 2, 3, 4, 5], {(0, 1), (1, 2), (2, 3)}, (1, 1, 1)),
    ([5, 4, 3, 2, 1, 0], {(0, 1), (2, 3)}, (1, 2, 0)),
])
def test_counts_valid_blocks_and_free_intervals(stack, committed, expected):
    assert counts(stack, committed) == expected
