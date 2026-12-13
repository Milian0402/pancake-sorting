#!/usr/bin/env python3
"""Independent positive replays for the 32-value paired-controller example.

This verifies reachability, preservation, endpoints and exact gains only.
It does not prove the source-reported exhaustive single-restart exclusion.
"""
from fractions import Fraction
from itertools import product
import json


ORDINARY_INPUT = (
    24, 8, 31, 17, 30, 20, 15, 4, 14, 28, 13, 19, 27, 1, 23, 0,
    3, 25, 22, 2, 12, 10, 6, 11, 7, 29, 16, 18, 26, 5, 9, 21,
)
RESIDUAL = (
    23, 22, 25, 24, 8, 31, 17, 30, 20, 15, 4, 14, 28, 13, 19, 27,
    1, 0, 3, 2, 12, 10, 6, 11, 7, 29, 16, 18, 26, 5, 9, 21,
)
OPENING = (17, 19, 16, 17)
REPAIR = (32, 23, 2, 20, 13, 28, 6, 30)
OLD_BONDS = frozenset({(0, 1), (2, 3), (22, 23), (24, 25)})
FIVE_EXIT = (
    1, 0, 3, 2, 12, 10, 6, 11, 7, 29, 16, 18, 26, 27, 19, 13,
    28, 14, 15, 4, 5, 9, 21, 20, 30, 17, 31, 8, 24, 25, 22, 23,
)
EIGHT_EXIT = (
    25, 24, 1, 0, 3, 2, 12, 10, 6, 11, 7, 29, 16, 18, 26, 27,
    19, 13, 28, 14, 15, 4, 5, 9, 8, 31, 17, 30, 20, 21, 22, 23,
)


def check(condition, message="verification failed"):
    """Always enforce a verification condition, including under python -O."""
    if not condition:
        raise AssertionError(message)


def physical_bonds(stack):
    return {tuple(sorted((a, b))) for a, b in zip(stack, stack[1:])}


def pair_bonds(stack):
    return {(a, b) for a, b in physical_bonds(stack) if a ^ 1 == b}


def flip(stack, cut, committed):
    check(2 <= cut <= len(stack), 'verification failed: 2 <= cut <= len(stack)')
    stack[:cut] = reversed(stack[:cut])
    # Check at every step, including bonds formed earlier in this word.
    check(committed <= physical_bonds(stack), 'verification failed: committed <= physical_bonds(stack)')


def counts(stack, committed):
    """Recompute F,B,L from explicitly committed bonds, not maximal runs."""
    check(committed <= physical_bonds(stack), 'verification failed: committed <= physical_bonds(stack)')
    used = {x for bond in committed for x in bond}
    formed = sum((a, a + 1) in committed for a in range(0, len(stack), 2))
    # Check each connected block separately: a partner in a different block
    # does not make either block closed under the prescribed matching.
    block = set()
    for i, x in enumerate(stack):
        block.add(x)
        if i + 1 == len(stack) or tuple(sorted((x, stack[i + 1]))) not in committed:
            if len(block) > 1:
                check(all((value ^ 1) in block for value in block),
                      "each committed block must be pair-closed")
            block.clear()
    # Committed edges are a subgraph of a physical path, hence a forest.
    blocks = len(used) - len(committed)
    free = [x not in used for x in stack]
    intervals_below_top = sum(
        free[i] and not free[i - 1] for i in range(1, len(stack))
    )
    return len(stack) // 2 - formed, blocks, intervals_below_top


def integer_potential(state):
    f, b, intervals = state
    return 24447 * f + 15106 * b + 1826 * intervals


def plain_potential(state):
    f, b, _ = state
    return Fraction(13 * f + 8 * b, 4)


def verify_five_flip_word():
    """Check a free-word identity, then deterministic physical substitutions.

    A signed capital token represents an arbitrary whole spectator word.
    Its sign toggles under reversal; individual pancake tokens have sign 0.
    The symbolic equality is length-independent. The finite substitutions
    exercise the implementation, including empty words and identity cuts.
    """
    gaps = {name for name in "LUVWT"}

    def parse(text):
        result = []
        for name in text.split():
            if name.startswith("-"):
                check(name[1:] in gaps, 'verification failed: name[1:] in gaps')
                result.append((name[1:], -1))
            else:
                result.append((name, 1 if name in gaps else 0))
        return result

    symbolic_trace = [
        parse("L a b c bp U d V dp cp W ap T"),
        parse("ap -W cp dp -V d -U bp c b a -L T"),
        parse("b c bp U d V dp cp W ap a -L T"),
        parse("c b bp U d V dp cp W ap a -L T"),
        parse("dp -V d -U bp b c cp W ap a -L T"),
        parse("V dp d -U bp b c cp W ap a -L T"),
    ]
    addresses = (("ap", True), ("a", False), ("bp", False),
                 ("cp", False), ("d", False))
    current = symbolic_trace[0][:]
    for step, (target, through) in enumerate(addresses, 1):
        cut = current.index((target, 0)) + int(through)
        current[:cut] = [(name, -sign) for name, sign in current[:cut][::-1]]
        check(current == symbolic_trace[step], 'verification failed: current == symbolic_trace[step]')

    singleton_values = {name: value for value, name in enumerate(
        ("a", "ap", "b", "bp", "c", "cp", "d", "dp")
    )}
    materializations = 0
    physical_flip_counts = set()
    for lengths in product((0, 1, 4), repeat=5):
        for directions in product((1, -1), repeat=5):
            words = {}
            next_value = 8
            for name, length, direction in zip("LUVWT", lengths, directions):
                word = list(range(next_value, next_value + length))
                next_value += length
                words[name] = word[::direction]

            def materialize(tokens):
                output = []
                for name, sign in tokens:
                    if sign == 0:
                        output.append(singleton_values[name])
                    else:
                        output.extend(words[name][::sign])
                return output

            stack = materialize(symbolic_trace[0])
            check(sorted(stack) == list(range(next_value)), 'verification failed: sorted(stack) == list(range(next_value))')
            protected = set().union(*(physical_bonds(word) for word in words.values()))
            suffix = words["T"]
            flips = 0
            for step, (target, through) in enumerate(addresses, 1):
                cut = stack.index(singleton_values[target]) + int(through)
                check(1 <= cut <= len(stack) - len(suffix), 'verification failed: 1 <= cut <= len(stack) - len(suffix)')
                # F_1 may occur on the final step when V is empty.
                if cut >= 2:
                    stack[:cut] = reversed(stack[:cut])
                    flips += 1
                check(protected <= physical_bonds(stack), 'verification failed: protected <= physical_bonds(stack)')
                check(stack == materialize(symbolic_trace[step]), 'verification failed: stack == materialize(symbolic_trace[step])')
                if suffix:
                    check(stack[-len(suffix):] == suffix, 'verification failed: stack[-len(suffix):] == suffix')
                if step >= 2:
                    # The restart forms aa'; the next three steps form
                    # bb', cc', dd'. Preserve all prior commitments.
                    pair = ((0, 1), (2, 3), (4, 5), (6, 7))[step - 2]
                    check(pair in physical_bonds(stack), 'verification failed: pair in physical_bonds(stack)')
                    protected.add(pair)
            check(flips <= 5, 'verification failed: flips <= 5')
            check({(0, 1), (2, 3), (4, 5), (6, 7)} <= physical_bonds(stack), 'verification failed: {(0, 1), (2, 3), (4, 5), (6, 7)} <= physical_bonds(stack)')
            physical_flip_counts.add(flips)
            materializations += 1
    check(materializations == 3**5 * 2**5 == 7776, 'verification failed: materializations == 3**5 * 2**5 == 7776')
    check(physical_flip_counts == {4, 5}, 'verification failed: physical_flip_counts == {4, 5}')
    return {
        "symbolic_steps_checked": 5,
        "deterministic_materializations": materializations,
        "physical_flip_counts": sorted(physical_flip_counts),
        "spectator_lengths": [0, 1, 4],
        "spectator_orientations": "all 32 combinations",
        "all_lengths_proof": "signed whole-word equality; finite substitutions check its implementation",
    }


def verify():
    check(sorted(ORDINARY_INPUT) == list(range(32)), 'verification failed: sorted(ORDINARY_INPUT) == list(range(32))')
    check(not pair_bonds(ORDINARY_INPUT), 'verification failed: not pair_bonds(ORDINARY_INPUT)')
    stack = list(ORDINARY_INPUT)
    committed = set()
    for cut in OPENING:
        check(stack.index(stack[0] ^ 1) == cut, 'verification failed: stack.index(stack[0] ^ 1) == cut')
        flip(stack, cut, committed)
        committed |= pair_bonds(stack)
    check(tuple(stack) == RESIDUAL, 'verification failed: tuple(stack) == RESIDUAL')
    check(committed == OLD_BONDS, 'verification failed: committed == OLD_BONDS')
    before = counts(stack, committed)
    check(before == (12, 4, 2), 'verification failed: before == (12, 4, 2)')
    opening_gain = integer_potential((16, 0, 0)) - integer_potential(before) - 4 * 7470
    check(opening_gain == 3832, 'verification failed: opening_gain == 3832')

    trace = []
    five_gain = None
    for step, cut in enumerate(REPAIR, 1):
        flip(stack, cut, committed)
        check(OLD_BONDS <= physical_bonds(stack), 'verification failed: OLD_BONDS <= physical_bonds(stack)')
        committed |= pair_bonds(stack)
        # The final block contraction explicitly commits this target edge.
        if step == 8:
            check((21, 22) in physical_bonds(stack), 'verification failed: (21, 22) in physical_bonds(stack)')
            committed.add((21, 22))
        state = counts(stack, committed)
        trace.append({"step": step, "cut": cut, "F": state[0], "B": state[1], "L": state[2]})
        if step == 5:
            check(tuple(stack) == FIVE_EXIT, 'verification failed: tuple(stack) == FIVE_EXIT')
            check(state == (8, 8, 4), 'verification failed: state == (8, 8, 4)')
            five_gain = plain_potential(before) - plain_potential(state) - 5
            check(five_gain == 0, 'verification failed: five_gain == 0')

    check(tuple(stack) == EIGHT_EXIT, 'verification failed: tuple(stack) == EIGHT_EXIT')
    after = counts(stack, committed)
    check(after == (7, 8, 3), 'verification failed: after == (7, 8, 3)')
    eight_gain = integer_potential(before) - integer_potential(after) - 8 * 7470
    check(eight_gain == 225, 'verification failed: eight_gain == 225')
    plain_eight_gain = plain_potential(before) - plain_potential(after) - 8
    check(plain_eight_gain == Fraction(1, 4), 'verification failed: plain_eight_gain == Fraction(1, 4)')
    retuned_excess = Fraction(223, 135) - Fraction(18, 11)
    check(retuned_excess == Fraction(23, 1485), 'verification failed: retuned_excess == Fraction(23, 1485)')
    return {
        "scope": "positive physical replays and exact accounting; no exhaustive negative search",
        "opening_gain": opening_gain,
        "five_flip_plain_gain": str(five_gain),
        "eight_flip_integer_gain": eight_gain,
        "eight_flip_plain_gain": str(plain_eight_gain),
        "retuned_coefficient_excess": str(retuned_excess),
        "trace": trace,
        "five_flip_word": verify_five_flip_word(),
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
