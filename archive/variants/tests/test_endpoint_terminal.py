import itertools
import unittest


def cyclic_adjacent(left: int, right: int, n: int) -> bool:
    return (left - right) % n in (1, n - 1)


def one_cyclic_run(permutation: tuple[int, ...]) -> bool:
    n = len(permutation)
    return all(
        cyclic_adjacent(permutation[index], permutation[index + 1], n)
        for index in range(n - 1)
    )


def flip(permutation: tuple[int, ...], cut: int) -> tuple[int, ...]:
    return tuple(reversed(permutation[:cut])) + permutation[cut:]


def terminal_sort_sequence(permutation: tuple[int, ...]) -> tuple[int, ...]:
    n = len(permutation)
    if permutation == tuple(range(n)):
        return ()
    direction = 1 if (permutation[1] - permutation[0]) % n == 1 else -1
    if direction == 1:
        split = n - permutation[0]
        return tuple(cut for cut in (split, n, n - split) if cut > 1)
    split = permutation[0] + 1
    return tuple(cut for cut in (n, n - split, n, split) if cut > 1)


class EndpointTerminalTest(unittest.TestCase):
    def test_all_one_run_permutations_through_nine(self) -> None:
        for n in range(3, 10):
            identity = tuple(range(n))
            for permutation in itertools.permutations(range(n)):
                if not one_cyclic_run(permutation):
                    continue
                sequence = terminal_sort_sequence(permutation)
                self.assertLessEqual(len(sequence), 4)
                state = permutation
                for cut in sequence:
                    state = flip(state, cut)
                self.assertEqual(state, identity)


if __name__ == "__main__":
    unittest.main()
