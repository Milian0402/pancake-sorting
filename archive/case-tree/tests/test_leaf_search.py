from __future__ import annotations

import shutil
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from pilot_leaf_search import search_case  # noqa: E402
from verify_published_certificate import pinned_start  # noqa: E402


@pytest.fixture(scope="module")
def leaf_search(tmp_path_factory: pytest.TempPathFactory) -> Path:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required for native leaf-search tests")
    output = tmp_path_factory.mktemp("leaf-search") / "leaf_search"
    subprocess.run(
        [
            compiler,
            "-std=c++20",
            "-O2",
            str(ROOT / "src" / "leaf_search.cpp"),
            "-o",
            str(output),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    return output


def run_search(
    executable: Path,
    tmp_path: Path,
    state: str,
    depth: int,
    cap_mb: int,
) -> list[str]:
    cases = tmp_path / "cases.tsv"
    cases.write_text(f"case\t{state}\n")
    result = subprocess.run(
        [str(executable), str(cases), str(depth), str(cap_mb)],
        check=True,
        capture_output=True,
        text=True,
        timeout=30,
    )
    return result.stdout.strip().split("\t")


def test_shallower_revisit_reopens_state(
    leaf_search: Path, tmp_path: Path
) -> None:
    # Cut-order DFS first reaches a useful transposition through a longer
    # branch. The six-flip paying path is 6,4,7,9,6,2; a boolean `seen` set
    # suppresses the later shallower revisit and incorrectly reports `holds`.
    revisit = pinned_start("3-1a-c-c").replace("|", " ")
    fields = run_search(leaf_search, tmp_path, revisit, 6, 256)
    assert fields[:3] == ["case", "cracked", "6"]
    assert fields[3] == "6,4,7,9,6,2,"

    reference = search_case(revisit, depth_cap=6, state_cap=1_000_000)
    assert reference.status == "cracked"
    assert reference.depth == 6


def test_top_object_orientation_cut_is_included(
    leaf_search: Path, tmp_path: Path
) -> None:
    # Reversing the top block alone changes B~A into A~B, exposing B next to C.
    # No cut of length two or more reproduces this one-flip paying move.
    fields = run_search(leaf_search, tmp_path, "B~A C _", 1, 64)
    assert fields == ["case", "cracked", "1", "1,"]

    reference = search_case("B~A C _", depth_cap=1, state_cap=100)
    assert reference.status == "cracked"
    assert reference.depth == 1


def test_resource_limit_is_not_reported_as_hold(
    leaf_search: Path, tmp_path: Path
) -> None:
    fields = run_search(leaf_search, tmp_path, "A _ C", 4, 0)
    assert fields == ["case", "resource_limit", "1", "-"]

    reference = search_case("A _ C", depth_cap=4, state_cap=0)
    assert reference.status == "resource_limit"
    assert reference.depth == 1
