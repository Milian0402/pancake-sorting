"""Unit tests for Gate 3 (standalone executable 13/8 pancake sorter)."""
from __future__ import annotations

import itertools
import random
import unittest

from pancake_13_8_sorter import (
    StandaloneSorter,
    bound_for_n,
    make_adversarial_perms,
    verify_all_180_prestates,
)


class TestStandaloneSorter13_8(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sorter = StandaloneSorter()

    def test_exhaustive_small_n_1_through_8(self):
        total = 0
        for n in range(1, 9):
            for p in itertools.permutations(range(n)):
                flips = self.sorter.sort(list(p))
                self.assertLessEqual(len(flips), bound_for_n(n))
                total += 1
        self.assertEqual(total, 46233)

    def test_random_n_9_through_500(self):
        rng = random.Random(20261211)
        for n, trials in [(9, 500), (12, 500), (25, 300), (50, 200), (100, 150), (200, 100), (500, 25)]:
            for _ in range(trials):
                p = list(range(n))
                rng.shuffle(p)
                flips = self.sorter.sort(p)
                self.assertLessEqual(len(flips), bound_for_n(n))

    def test_adversarial_long_blocks_and_gadgets(self):
        rng = random.Random(20261211)
        adv = make_adversarial_perms(rng)
        self.assertGreaterEqual(len(adv), 200)
        for _, p in adv:
            flips = self.sorter.sort(p)
            self.assertLessEqual(len(flips), bound_for_n(len(p)))

    def test_all_180_root_prestates_exact_dispatch(self):
        tested = verify_all_180_prestates(self.sorter)
        self.assertEqual(tested, 376)


if __name__ == "__main__":
    unittest.main()
