from __future__ import annotations

import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from audit_persistent_9_9i_modes import (  # noqa: E402
    double_persistent_return_modes,
    exact_double_persistent_return_modes,
    persistent_return_modes,
)
from cyclic_cases import free_endpoints  # noqa: E402


def test_exact_return_has_twelve_persistent_core_order_modes() -> None:
    modes = persistent_return_modes()
    assert len(modes) == 12
    assert len({name for name, _case in modes}) == 12
    assert {name for name, _case in modes if "oldE-E" in name} == {
        "core-g2-oldE-E",
        "core-g3-oldE-E",
    }
    for name, case in modes:
        # Fine 9-9i has two free target slots. A distinct old E and core add
        # two more; aliasing old E to new E consumes that singleton's slot.
        expected = 2 if "oldE-E" in name else 4
        assert len(free_endpoints(case)) == expected


def test_two_return_history_has_a_finite_order_quotient() -> None:
    modes = double_persistent_return_modes()
    assert len(modes) > 100
    assert len(modes) == len(set(modes))
    assert max(len(case.tokens) for case in modes) <= 17


def test_two_return_word_image_reverses_old_gap_zero_pairs() -> None:
    modes = exact_double_persistent_return_modes()
    assert len(modes) == 286
    assert len(modes) == len(set(modes))
    assert max(len(case.tokens) for case in modes) <= 17
