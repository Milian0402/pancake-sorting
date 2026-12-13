import itertools
import unittest
from dataclasses import dataclass


@dataclass(frozen=True)
class Potential:
    name: str
    singleton: int
    block: int
    top_discount: int
    bottom_discount: int
    flip_cost: int


PRESETS = (
    Potential("five-fourths", 5, 8, 1, 1, 4),
    Potential("nine-eighths", 9, 17, 4, 4, 8),
    Potential("ten-ninths", 10, 20, 5, 5, 9),
)


def cyclic_runs(permutation: tuple[int, ...]) -> list[tuple[int, ...]]:
    n = len(permutation)
    runs = []
    start = 0
    while start < n:
        stop = start
        while stop + 1 < n:
            distance = abs(permutation[stop + 1] - permutation[stop])
            if distance not in (1, n - 1):
                break
            stop += 1
        runs.append(permutation[start : stop + 1])
        start = stop + 1
    return runs


def potential(permutation: tuple[int, ...], weights: Potential) -> int:
    runs = cyclic_runs(permutation)
    singletons = sum(len(run) == 1 for run in runs)
    blocks = len(runs) - singletons
    return (
        weights.singleton * singletons
        + weights.block * blocks
        - weights.top_discount * int(len(runs[0]) > 1)
        - weights.bottom_discount * int(len(runs[-1]) > 1)
    )


def first_closing_depth(n: int, weights: Potential) -> int:
    permutations = list(itertools.permutations(range(n)))
    index = {permutation: i for i, permutation in enumerate(permutations)}
    base = [potential(permutation, weights) for permutation in permutations]
    terminal = [len(cyclic_runs(permutation)) == 1 for permutation in permutations]
    current = list(base)
    best = [10**9] * len(permutations)
    complete_depth = (max(base) - min(base)) // weights.flip_cost

    for depth in range(1, complete_depth + 1):
        following = []
        for permutation in permutations:
            value = min(
                current[index[tuple(reversed(permutation[:cut])) + permutation[cut:]]]
                for cut in range(2, n + 1)
            )
            following.append(value + weights.flip_cost)
        current = following
        best = [min(old, new) for old, new in zip(best, current)]
        if all(
            is_terminal or score <= initial
            for is_terminal, score, initial in zip(terminal, best, base)
        ):
            return depth
    raise AssertionError(f"{weights.name} did not close for n={n}")


class EndpointReferenceTest(unittest.TestCase):
    def test_exact_small_n(self) -> None:
        expected = {
            "five-fourths": {4: 1, 5: 4, 6: 4, 7: 6},
            "nine-eighths": {4: 1, 5: 4, 6: 5, 7: 6},
            "ten-ninths": {4: 1, 5: 4, 6: 5, 7: 6},
        }
        for weights in PRESETS:
            self.assertEqual(
                {n: first_closing_depth(n, weights) for n in expected[weights.name]},
                expected[weights.name],
            )

    def test_merges_never_increase_potential(self) -> None:
        # A run-boundary flip creates at most one new cyclic adjacency. These
        # are the hidden extra merges a symbolic proof may conservatively omit.
        for weights in PRESETS:
            for n in range(4, 9):
                for permutation in itertools.permutations(range(n)):
                    before_runs = cyclic_runs(permutation)
                    before = potential(permutation, weights)
                    boundaries = {
                        sum(map(len, before_runs[:count]))
                        for count in range(1, len(before_runs) + 1)
                    }
                    for cut in boundaries:
                        if cut < 2:
                            continue
                        after = tuple(reversed(permutation[:cut])) + permutation[cut:]
                        if len(cyclic_runs(after)) < len(before_runs):
                            self.assertLessEqual(potential(after, weights), before)

    def test_envelopes_and_terminal_values(self) -> None:
        for weights in PRESETS:
            for n in range(4, 9):
                for permutation in itertools.permutations(range(n)):
                    self.assertLessEqual(
                        potential(permutation, weights), weights.singleton * n
                    )
                    if len(cyclic_runs(permutation)) == 1:
                        self.assertEqual(
                            potential(permutation, weights),
                            weights.block
                            - weights.top_discount
                            - weights.bottom_discount,
                        )


if __name__ == "__main__":
    unittest.main()
