from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_endpoint_hard_chain import (  # noqa: E402
    PRESETS,
    apply_flips,
    continuation,
    cyclic_runs,
    endpoint_potential,
    expected_after_first_macro,
    expected_after_pairs,
    expected_surplus,
    first_macro,
    hard_chain,
    hard_chain_macro,
    verify_one,
)


class EndpointHardChainTest(unittest.TestCase):
    def test_closed_form_for_first_macro(self) -> None:
        for r in range(4, 101):
            self.assertEqual(
                apply_flips(hard_chain(r), first_macro(r)),
                expected_after_first_macro(r),
            )

    def test_pair_induction_states(self) -> None:
        for r in range(5, 101):
            state = apply_flips(hard_chain(r), first_macro(r))
            for count in range(r - 5 + 1):
                self.assertEqual(state, expected_after_pairs(r, count))
                if count < r - 5:
                    n = 2 * r + 1
                    state = apply_flips(state, (n, n - 2))

    def test_full_macro_and_all_potentials(self) -> None:
        for r in range(4, 301):
            for potential in PRESETS.values():
                result = verify_one(r, potential)
                self.assertEqual(result["flips"], result["n"] - 2)
                self.assertEqual(result["surplus"], expected_surplus(r, potential))
                self.assertGreaterEqual(result["surplus"], 0)

    def test_surplus_closed_forms(self) -> None:
        for r in range(4, 50):
            self.assertEqual(expected_surplus(r, PRESETS["five-fourths"]), 2)
            self.assertEqual(expected_surplus(r, PRESETS["nine-eighths"]), r + 4)
            self.assertEqual(expected_surplus(r, PRESETS["ten-ninths"]), 2 * r + 4)

    def test_small_special_case(self) -> None:
        r = 4
        self.assertEqual(continuation(r), (2,))
        final = apply_flips(hard_chain(r), hard_chain_macro(r))
        self.assertEqual(len(cyclic_runs(final)), 1)
        for potential in PRESETS.values():
            self.assertEqual(
                endpoint_potential(final, potential),
                potential.block
                - potential.top_discount
                - potential.bottom_discount,
            )


if __name__ == "__main__":
    unittest.main()
