from __future__ import annotations

import shutil
import subprocess
import sys
from collections import deque
from fractions import Fraction
from itertools import permutations
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from verify_published_certificate import pinned_start  # noqa: E402
from one_shot_record_assault import (  # noqa: E402
    classify_target_verdict,
    coefficient,
    parse_search_output,
    replay_cuts,
)


def test_cut_after_one_object_is_a_real_orientation_move() -> None:
    delta_s, delta_b, final = replay_cuts("B~A C _", [1])
    assert (delta_s, delta_b) == (-1, 0)
    assert final == ["A~B~C", "_"]


def test_retained_control_path_replays_exactly() -> None:
    state = pinned_start("8-1b-e-b")
    delta_s, delta_b, _ = replay_cuts(state, [9, 7, 8, 4, 9, 3])
    assert (delta_s, delta_b) == (-5, 1)
    assert 18 * (-delta_s) + 24 * (-delta_b) == 11 * 6


def test_target_coefficient_uses_block_density() -> None:
    assert str(coefficient(13, 18, 8)) == "13/8"
    assert str(coefficient(18, 24, 11)) == "18/11"


def test_complete_sub_record_leaf_search_stays_a_candidate() -> None:
    assert classify_target_verdict(
        invalid=0,
        holds=0,
        resource_limits=0,
        cracked=10,
        failing=10,
        target=Fraction(1799, 1100),
    ) == "candidate_replacements_complete"


def test_retained_control_probe_has_complete_diff_clean_rows() -> None:
    lines = (ROOT / "data" / "one_shot_control_probe.tsv").read_text().splitlines()
    width = len(lines[0].split("\t"))
    assert width == 13
    assert all(line == line.rstrip() for line in lines)
    assert all(len(line.split("\t")) == width for line in lines[1:])


def test_search_output_is_fail_closed() -> None:
    rows = parse_search_output(
        "a\tcracked\t1\t1\t4\t4\t3\t0.01\n"
        "b\tholds\t0\t-\t4\t4\t3\t0.01\n"
        "c\tresource_limit\t0\t-\t100\t90\t7\t1.0\n"
    )
    assert rows["a"].cuts == (1,)
    assert rows["b"].status == "holds"
    assert rows["c"].status == "resource_limit"


@pytest.fixture(scope="module")
def exact_searcher(tmp_path_factory: pytest.TempPathFactory) -> Path:
    compiler = shutil.which("c++")
    if compiler is None:
        pytest.skip("a C++ compiler is required")
    output = tmp_path_factory.mktemp("leaf-control") / "leaf_control_exact"
    subprocess.run(
        [
            compiler,
            "-O2",
            "-std=c++20",
            "-Wall",
            "-Wextra",
            "-Wpedantic",
            "-Werror",
            str(ROOT / "src" / "leaf_control_exact.cpp"),
            "-o",
            str(output),
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    return output


def run_native(
    executable: Path,
    tmp_path: Path,
    states: list[str],
    weights: tuple[int, int, int],
) -> dict[str, object]:
    cases = tmp_path / "cases.tsv"
    cases.write_text(
        "".join(f"s{index}\t{state}\n" for index, state in enumerate(states))
    )
    completed = subprocess.run(
        [str(executable), str(cases), *map(str, weights), "64", "10"],
        check=True,
        capture_output=True,
        text=True,
        timeout=30,
    )
    return parse_search_output(completed.stdout)


def test_native_search_distinguishes_crack_and_hold(
    exact_searcher: Path, tmp_path: Path
) -> None:
    rows = run_native(
        exact_searcher,
        tmp_path,
        ["B~A C _", "A _ C _"],
        (13, 18, 8),
    )
    assert rows["s0"].status == "cracked"
    assert rows["s0"].cuts == (1,)
    assert rows["s1"].status == "holds"


def full_string_reference_pays(
    initial: str,
    singleton: int,
    block: int,
    flip_cost: int,
) -> bool:
    start = tuple(initial.split())

    def counts(state: tuple[str, ...]) -> tuple[int, int]:
        singletons = sum(len(obj) == 1 and obj.isupper() for obj in state)
        blocks = sum(
            obj != "_" and not (len(obj) == 1 and obj.isupper()) for obj in state
        )
        return singletons, blocks

    start_singletons, start_blocks = counts(start)
    ceiling = (
        singleton * start_singletons + block * start_blocks
    ) // flip_cost
    queue = deque([(start, 0)])
    best_depth = {start: 0}
    while queue:
        state, depth = queue.popleft()
        if depth >= ceiling:
            continue
        for cut in range(1, len(state) + 1):
            next_state = [
                obj if obj == "_" else obj[::-1]
                for obj in reversed(state[:cut])
            ] + list(state[cut:])
            while True:
                for index in range(len(next_state) - 1):
                    left, right = next_state[index], next_state[index + 1]
                    if left == "_" or right == "_":
                        continue
                    left_end = left[-1] if left[-1].isupper() else ""
                    right_end = right[0] if right[0].isupper() else ""
                    if (
                        left_end
                        and right_end
                        and abs(ord(left_end) - ord(right_end)) == 1
                    ):
                        next_state = (
                            next_state[:index]
                            + [left + "~" + right]
                            + next_state[index + 2 :]
                        )
                        break
                else:
                    break
            key = tuple(next_state)
            next_depth = depth + 1
            final_singletons, final_blocks = counts(key)
            drop = (
                singleton * (start_singletons - final_singletons)
                + block * (start_blocks - final_blocks)
            )
            if drop >= flip_cost * next_depth:
                return True
            if best_depth.get(key, ceiling + 1) > next_depth:
                best_depth[key] = next_depth
                queue.append((key, next_depth))
    return False


def collapsed(state: tuple[str, ...]) -> bool:
    for left, right in zip(state, state[1:]):
        if left == "_" or right == "_":
            continue
        left_end = left[-1] if left[-1].isupper() else ""
        right_end = right[0] if right[0].isupper() else ""
        if left_end and right_end and abs(ord(left_end) - ord(right_end)) == 1:
            return False
    return True


def test_native_endpoint_quotient_matches_full_string_bfs(
    exact_searcher: Path, tmp_path: Path
) -> None:
    token_sets = [
        ("B~A", "C", "_"),
        ("~A", "C~D", "B", "_"),
        ("A~B", "D~C", "E", "_"),
    ]
    states = [
        " ".join(state)
        for tokens in token_sets
        for state in sorted(set(permutations(tokens)))
        if collapsed(state)
    ]
    for weights in ((13, 18, 8), (18, 24, 11)):
        rows = run_native(exact_searcher, tmp_path, states, weights)
        for index, state in enumerate(states):
            expected = full_string_reference_pays(state, *weights)
            assert (rows[f"s{index}"].status == "cracked") == expected
