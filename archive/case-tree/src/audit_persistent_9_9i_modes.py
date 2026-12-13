#!/usr/bin/env python3
"""Construct the finite positional modes after an exact 9-9i return.

One archived 9-9i action turns its three tracked blocks and D singleton into
one persistent block K.  In the final word the old E singleton occurs before
K, K ends at old D, and old E is its target partner.  If the final word is
again an exact 9-9i source, K cannot coincide with a tracked block: every
tracked block endpoint already spends its only outside target edge.  The old E
either coincides with the new E or is a singleton in a positional gap.

Consequently only twelve order types remain: K lies in one of the four fine
source gaps, and old E lies in that gap or an earlier gap; when K is below the
new E, old E may also coincide with it.  Gaps remain elastic, so these cases
allow arbitrary transported spectators.
"""

from __future__ import annotations

import argparse
import itertools
from pathlib import Path

from audit_hidden_target_refinement import hidden_target_case
from cyclic_cases import Case, canonical, case_key, format_edges, format_tokens


def _tokens_with_gap_contents(
    base: Case, contents: tuple[tuple[tuple[int, int], ...], ...]
) -> tuple[tuple[int, int] | None, ...]:
    named = (base.tokens[0], base.tokens[2], base.tokens[3], base.tokens[5], base.tokens[7])
    tokens: list[tuple[int, int] | None] = [named[0]]
    following = ((named[1], named[2]), (named[3],), (named[4],), ())
    for gap_index, after in enumerate(following):
        tokens.append(None)
        for token in contents[gap_index]:
            tokens.extend((token, None))
        tokens.extend(after)
    return tuple(tokens)


def persistent_return_modes() -> tuple[tuple[str, Case], ...]:
    base = hidden_target_case()
    base_edges = set(base.edges)
    rows: list[tuple[str, Case]] = []
    for core_gap in range(4):
        old_e_choices: tuple[int | str, ...] = tuple(range(core_gap + 1))
        if core_gap >= 2:
            old_e_choices += ("new-E",)
        for old_e_choice in old_e_choices:
            next_id = 8
            if old_e_choice == "new-E":
                old_e = 5
            else:
                old_e = next_id
                next_id += 1
            core = (next_id, next_id + 1)
            contents: list[list[tuple[int, int]]] = [[], [], [], []]
            if isinstance(old_e_choice, int):
                contents[old_e_choice].append((old_e, old_e))
            contents[core_gap].append(core)

            case = canonical(
                Case(
                    _tokens_with_gap_contents(
                        base, tuple(tuple(items) for items in contents)
                    ),
                    frozenset(base_edges | {(old_e, core[1])}),
                )
            )
            choice = "E" if old_e_choice == "new-E" else f"g{old_e_choice}"
            rows.append((f"core-g{core_gap}-oldE-{choice}", case))
    return tuple(rows)


def _ordered_gap_arrangements(
    placements: tuple[tuple[int, str], ...],
    precedences: tuple[tuple[str, str], ...],
    words: dict[str, tuple[int, int]],
) -> tuple[tuple[tuple[tuple[int, int], ...], ...], ...]:
    by_gap = {
        gap: tuple(label for placed_gap, label in placements if placed_gap == gap)
        for gap in range(4)
    }
    arrangements: list[tuple[tuple[tuple[int, int], ...], ...]] = []
    choices = []
    for gap in range(4):
        valid = []
        for ordering in itertools.permutations(by_gap[gap]):
            position = {label: index for index, label in enumerate(ordering)}
            if all(
                left not in position
                or right not in position
                or position[left] < position[right]
                for left, right in precedences
            ):
                valid.append(tuple(words[label] for label in ordering))
        choices.append(tuple(valid) or ((),))
    for selected in itertools.product(*choices):
        arrangements.append(tuple(selected))
    return tuple(arrangements)


def double_persistent_return_modes() -> tuple[Case, ...]:
    """Over-approximate every two-core positional order type.

    The two old-E roles may be distinct, may coincide with each other, or one
    may coincide with the new E.  Pair labels are removed by canonicalization.
    """
    base = hidden_target_case()
    base_edges = set(base.edges)
    cases: set[Case] = set()

    # Two distinct old-E singletons.
    words = {"e0": (8, 8), "k0": (9, 10), "e1": (11, 11), "k1": (12, 13)}
    for e0, k0, e1, k1 in itertools.product(range(4), repeat=4):
        if e0 > k0 or e1 > k1:
            continue
        placements = ((e0, "e0"), (k0, "k0"), (e1, "e1"), (k1, "k1"))
        for contents in _ordered_gap_arrangements(
            placements, (("e0", "k0"), ("e1", "k1")), words
        ):
            cases.add(
                canonical(
                    Case(
                        _tokens_with_gap_contents(base, contents),
                        frozenset(base_edges | {(8, 10), (11, 13)}),
                    )
                )
            )

    # Both persistent blocks are target partners of one old-E singleton.
    words = {"e": (8, 8), "k0": (9, 10), "k1": (11, 12)}
    for e, k0, k1 in itertools.product(range(4), repeat=3):
        if e > k0 or e > k1:
            continue
        placements = ((e, "e"), (k0, "k0"), (k1, "k1"))
        for contents in _ordered_gap_arrangements(
            placements, (("e", "k0"), ("e", "k1")), words
        ):
            cases.add(
                canonical(
                    Case(
                        _tokens_with_gap_contents(base, contents),
                        frozenset(base_edges | {(8, 10), (8, 12)}),
                    )
                )
            )

    # One old E aliases the new E; the other remains distinct.
    words = {"k0": (8, 9), "e1": (10, 10), "k1": (11, 12)}
    for k0 in (2, 3):
        for e1, k1 in itertools.product(range(4), repeat=2):
            if e1 > k1:
                continue
            placements = ((k0, "k0"), (e1, "e1"), (k1, "k1"))
            for contents in _ordered_gap_arrangements(
                placements, (("e1", "k1"),), words
            ):
                cases.add(
                    canonical(
                        Case(
                            _tokens_with_gap_contents(base, contents),
                            frozenset(base_edges | {(5, 9), (10, 12)}),
                        )
                    )
                )
    return tuple(sorted(cases, key=case_key))


def _transformed_pair_signatures() -> tuple[tuple[tuple[str, ...], bool], ...]:
    """Pair-token orders and old-core orientation after a second return.

    `e0,k0` is the relation retained from the first return. `e1,k1` is
    created by the second. Source gap 1 moves to the top, gap 2 stays between
    e1 and k1, gap 0 reverses after k1, and gap 3 remains at the bottom.
    """
    signatures: set[tuple[tuple[str, ...], bool]] = set()
    for core_gap in range(4):
        for old_e_gap in range(core_gap + 1):
            contents = {gap: [] for gap in range(4)}
            contents[old_e_gap].append("e0")
            contents[core_gap].append("k0")
            signatures.add(
                (
                    tuple(
                        contents[1]
                        + ["e1"]
                        + contents[2]
                        + ["k1"]
                        + list(reversed(contents[0]))
                        + contents[3]
                    ),
                    core_gap == 0,
                )
            )
    # In the two alias modes, e0 is the source E which becomes e1.
    signatures.add((("e", "k0", "k1"), False))
    signatures.add((("e", "k1", "k0"), False))
    return tuple(sorted(signatures))


def _transformed_pair_orders() -> tuple[tuple[str, ...], ...]:
    """Compatibility view retained for reports and tests."""
    return tuple(sorted({order for order, _reversed in _transformed_pair_signatures()}))


def exact_double_persistent_return_modes() -> tuple[Case, ...]:
    """Sound positional image of two successive exact fine returns.

    Fresh fine-source roles may occur anywhere in the elastic intervals of the
    transformed word. The retained pair-token order, however, is fixed by the
    six-flip word identity. Enumerating every nondecreasing assignment to the
    four new fine gaps, plus legal coincidence with the new E, is therefore a
    finite over-approximation of the exact two-return image.
    """
    base = hidden_target_case()
    base_edges = set(base.edges)
    cases: set[Case] = set()

    for order, old_core_reversed in _transformed_pair_signatures():
        shared = "e" in order
        if shared:
            words = {"e": (8, 8), "k0": (9, 10), "k1": (11, 12)}
            edges = {(8, 10), (8, 12)}
            singleton_labels = {"e"}
        else:
            words = {
                "e0": (8, 8),
                "k0": (9, 10),
                "e1": (11, 11),
                "k1": (12, 13),
            }
            edges = {(8, 9 if old_core_reversed else 10), (11, 13)}
            singleton_labels = {"e0", "e1"}

        # Position keys 0,2,4,6 are gaps 0..3; key 3 is the new E.
        choices = {
            label: ((0, 2, 3, 4, 6) if label in singleton_labels else (0, 2, 4, 6))
            for label in order
        }
        for positions in itertools.product(*(choices[label] for label in order)):
            if any(left > right for left, right in zip(positions, positions[1:])):
                continue
            if positions.count(3) > 1:
                continue
            contents: list[list[tuple[int, int]]] = [[], [], [], []]
            alias: str | None = None
            for label, position in zip(order, positions):
                if position == 3:
                    alias = label
                else:
                    contents[position // 2].append(words[label])

            remap = {node: node for node in range(14)}
            if alias is not None:
                remap[words[alias][0]] = 5
            mapped_edges = {
                tuple(sorted((remap[left], remap[right]))) for left, right in edges
            }
            mapped_contents = tuple(
                tuple((remap[left], remap[right]) for left, right in gap)
                for gap in contents
            )
            try:
                cases.add(
                    canonical(
                        Case(
                            _tokens_with_gap_contents(base, mapped_contents),
                            frozenset(base_edges | mapped_edges),
                        )
                    )
                )
            except ValueError:
                # Degree conflicts reject impossible coincidences with new E.
                continue
    return tuple(sorted(cases, key=case_key))


def render_tsv(
    selected: str | None = None,
    double: bool = False,
    exact_double: bool = False,
    standard: bool = False,
) -> str:
    lines = [
        "id\tparents\ttokens\tedges\tmarker"
        if standard
        else "id\ttokens\tedges\tmarker"
    ]
    def row(name: str, case: Case) -> str:
        prefix = f"{name}\t\t" if standard else f"{name}\t"
        return f"{prefix}{format_tokens(case.tokens)}\t{format_edges(case.edges)}\t"

    if double or exact_double:
        modes = (
            exact_double_persistent_return_modes()
            if exact_double
            else double_persistent_return_modes()
        )
        prefix = "exact-double" if exact_double else "double"
        for index, case in enumerate(modes):
            if selected is not None and selected != f"{prefix}-{index}":
                continue
            lines.append(row(f"{prefix}-{index}", case))
    else:
        for name, case in persistent_return_modes():
            if selected is not None and name != selected:
                continue
            lines.append(row(name, case))
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit-tsv", action="store_true")
    parser.add_argument("--name")
    parser.add_argument("--double", action="store_true")
    parser.add_argument("--exact-double", action="store_true")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--standard", action="store_true")
    args = parser.parse_args()
    if args.emit_tsv:
        rendered = render_tsv(
            args.name, args.double, args.exact_double, args.standard
        )
        print(rendered, end="")
        if args.output is not None:
            args.output.write_text(rendered, encoding="utf-8")
    else:
        for name, case in persistent_return_modes():
            print(name, format_tokens(case.tokens), format_edges(case.edges))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
