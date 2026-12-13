#!/usr/bin/env python3
"""Independent, bounded checks for the September pancake continuation.

Standard library only. No source controller or case certificate is imported.
Run: python3 continue-replay.py [--json-output PATH]

The symbolic word identities are checked with affine physical lengths. Finite
permutation checks validate implementations; they do not prove a record bound.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import permutations, product
import json
from pathlib import Path


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def replay(word: tuple, cuts: tuple[int, ...]) -> tuple:
    out = list(word)
    for cut in cuts:
        require(2 <= cut <= len(out), f"illegal nonidentity cut {cut}")
        out[:cut] = reversed(out[:cut])
    return tuple(out)


def inverse(p: tuple[int, ...]) -> tuple[int, ...]:
    require(sorted(p) == list(range(len(p))), "expected a permutation of 0..n-1")
    out = [0] * len(p)
    for i, value in enumerate(p):
        out[value] = i
    return tuple(out)


def ordinary_spectrum(p: tuple[int, ...]) -> tuple[int, ...]:
    if not p:
        return ()
    lengths, current = [], 1
    for a, b in zip(p, p[1:]):
        if abs(a - b) == 1:
            current += 1
        else:
            lengths.append(current)
            current = 1
    return tuple(sorted(lengths + [current]))


def ordinary_adjacencies(p: tuple[int, ...]) -> int:
    return sum(abs(a - b) == 1 for a, b in zip(p, p[1:]))


def rewrite_one(m: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    require(m >= 2, "first rewrite requires m >= 2")
    return (
        (m+3, m, m+2, 2, m+5, m+6, m+3, m+5, 2, m+8),
        (m+3, m, m+4, m+5, m+6, 4, 5, 4, m+8),
    )


def rewrite_two(k: int, n_cut: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    require(k >= 5 and n_cut >= k+3, "second rewrite requires k >= 5, N >= k+3")
    q = lambda j: (j, 3, 2, n_cut, n_cut-3)
    return q(k)+q(k-1), (
        k-3, k+2, 2, n_cut, n_cut-3, n_cut-2, n_cut-4, n_cut-1, n_cut-2
    )


# Affine length in three indeterminates (m or k, N, suffix length), then constant.
Length = tuple[int, int, int, int]


def add(a: Length, b: Length) -> Length:
    return tuple(x+y for x, y in zip(a, b))


@dataclass(frozen=True)
class Part:
    name: str
    length: Length
    backwards: bool = False

    def reversed(self) -> "Part":
        # A physical singleton has no distinct reversed orientation.
        return self if self.length == (0, 0, 0, 1) else Part(
            self.name, self.length, not self.backwards
        )


def symbolic_trace(parts: tuple[Part, ...], cuts: tuple[Length, ...]) -> list[str]:
    def render(state):
        return " ".join(("~" if p.backwards else "") + p.name for p in state)
    state, traces = parts, [render(parts)]
    for cut in cuts:
        prefix = (0, 0, 0, 0)
        for index, part in enumerate(state, 1):
            prefix = add(prefix, part.length)
            if prefix == cut:
                state = tuple(p.reversed() for p in reversed(state[:index])) + state[index:]
                traces.append(render(state))
                break
        else:
            raise AssertionError(f"cut {cut} is not an exact symbolic word boundary")
    return traces


def check_symbolic_rewrites() -> dict:
    one = lambda name: Part(name, (0, 0, 0, 1))
    const = lambda c: (0, 0, 0, c)
    var = lambda c: (1, 0, 0, c)
    nvar = lambda c: (0, 1, 0, c)
    suffix = Part("R", (0, 0, 1, 0))
    first = tuple(one(c) for c in "abc") + (Part("J", var(0)),) + tuple(
        one(c) for c in "defgh"
    ) + (suffix,)
    a = symbolic_trace(first, tuple(map(var, (3, 0, 2))) + (const(2),) + tuple(
        map(var, (5, 6, 3, 5))
    ) + (const(2), var(8)))
    b = symbolic_trace(first, tuple(map(var, (3, 0, 4, 5, 6))) + tuple(
        map(const, (4, 5, 4))
    ) + (var(8),))
    require(a[-1] == b[-1] == "h g e J b c f d a R", "first symbolic identity")

    second = (one("a"), Part("A", var(-4)), Part("B", const(2))) + tuple(
        one(c) for c in "bcd"
    ) + (Part("C", (-1, 1, 0, -2)), suffix)
    q = lambda c: (var(c), const(3), const(2), nvar(0), nvar(-3))
    c = symbolic_trace(second, q(0)+q(-1))
    d = symbolic_trace(second, (var(-3), var(2), const(2)) + tuple(
        map(nvar, (0, -3, -2, -4, -1, -2))
    ))
    require(c[-1] == d[-1] == "A C b B d a c R", "second symbolic identity")
    return {"first_old": a, "first_new": b, "second_old": c, "second_new": d}


def gap(name: str, length: int, backwards: bool) -> tuple[str, ...]:
    word = tuple(f"{name}{i}" for i in range(length))
    return word[::-1] if backwards else word


def check_substitutions() -> dict[str, int]:
    counts = Counter()
    for m, r, signs in product((2, 3, 4, 7, 19, 80), (0, 1, 2, 5, 17), product((False, True), repeat=2)):
        jword, rword = gap("J", m, signs[0]), gap("R", r, signs[1])
        source = tuple("abc") + jword + tuple("defgh") + rword
        expected = tuple("hge") + jword + tuple("bcfda") + rword
        old, new = rewrite_one(m)
        require(replay(source, old) == replay(source, new) == expected, "first substitution")
        counts["first_signed_gap_substitutions"] += 1
    for alen, clen, rlen, signs in product(
        (1, 2, 5, 17), (1, 2, 5, 17), (0, 1, 2, 5), product((False, True), repeat=4)
    ):
        aword, bword, cword, rword = (
            gap(name, length, sign) for name, length, sign in
            zip(("A", "B", "C", "R"), (alen, 2, clen, rlen), signs)
        )
        source = ("a",)+aword+bword+tuple("bcd")+cword+rword
        expected = aword+cword+("b",)+bword+tuple("dac")+rword
        k = alen+4
        old, new = rewrite_two(k, k+2+clen)
        require(replay(source, old) == replay(source, new) == expected, "second substitution")
        counts["second_signed_gap_substitutions"] += 1
    for bad in (lambda: rewrite_one(1), lambda: rewrite_two(4, 8), lambda: rewrite_two(5, 7)):
        try:
            bad()
        except AssertionError:
            counts["rejected_out_of_domain_guards"] += 1
        else:
            raise AssertionError("invalid parameter guard accepted")
    return dict(counts)


def check_inverse_loops() -> int:
    count = 0
    for n in range(7, 12):
        for tail in permutations(range(5, n-1)):
            source = (1, 0, 3, 4, n-1)+tail+(2,)
            middle = replay(source, (2, 4))
            end = inverse(replay(inverse(middle), (5, 2)))
            require(end == source, "mixed representation loop")
            # A mixed loop is not itself the concatenated physical word.
            # Compile only after adjoining a complete endpoint sort Q: R Q L.
            q = simple_sort(end)
            physical = (2, 4)+q+(2, 5)
            require(replay(source, physical) == tuple(range(n)), "full inverse compilation")
            check_ledger(source, physical)
            require(ordinary_spectrum(source) == ordinary_spectrum(middle), "loop spectrum")
            count += 1
    return count


def simple_sort(p: tuple[int, ...]) -> tuple[int, ...]:
    """Ordinary two-flip-per-value baseline, unrelated to the imported research."""
    state, cuts = p, []
    for size in range(len(p), 1, -1):
        index = state.index(size-1)
        if index == size-1:
            continue
        if index:
            cuts.append(index+1)
            state = replay(state, (index+1,))
        cuts.append(size)
        state = replay(state, (size,))
    require(state == tuple(range(len(p))), "baseline sort")
    return tuple(cuts)


def check_ledger(p: tuple[int, ...], cuts: tuple[int, ...]) -> Counter:
    state, delta_counts = p, Counter()
    start = ordinary_adjacencies(p)
    for cut in cuts:
        following = replay(state, (cut,))
        delta = ordinary_adjacencies(following)-ordinary_adjacencies(state)
        require(delta in (-1, 0, 1), "one flip changes at most one ordinary adjacency")
        delta_counts[delta] += 1
        state = following
    require(state == tuple(range(len(p))), "ledger needs a complete physical sorting tape")
    h = delta_counts[0]+2*delta_counts[-1]
    require(len(cuts) == max(0, len(p)-1)-start+h, "exact physical overhead ledger")
    require(h == sum((1-delta)*count for delta, count in delta_counts.items()), "overhead sum")
    return delta_counts


def check_spectra_and_ledgers() -> dict:
    permutations_checked, words_checked, deltas = 0, 0, Counter()
    for n in range(8):
        for p in permutations(range(n)):
            require(ordinary_spectrum(p) == ordinary_spectrum(inverse(p)), "inversion spectrum")
            word = simple_sort(p)
            deltas.update(check_ledger(p, word))
            permutations_checked += 1
            words_checked += 1
            if n >= 3:
                # Intentionally include neutral and potentially destructive steps.
                deltas.update(check_ledger(p, (2, 2, n, n)+word))
                words_checked += 1
    explicit = check_ledger((0, 1, 2), (2, 2, 3, 3))
    require(explicit[-1] == 1 and explicit[0] == 2 and explicit[1] == 1,
            "negative/neutral ledger regression")
    return {"permutations": permutations_checked, "physical_sorting_tapes": words_checked,
            "flip_delta_counts": {str(k): v for k, v in sorted(deltas.items())}}


# Seven singleton tokens and three permanently protected nonempty gap cores.
ATOM_VALUES = {
    1: (8,), 2: (3,), 3: (9,), 4: (2,), 5: (13,), 6: (1,), 7: (14,),
    8: (7, 6, 5, 4), 9: (10, 11, 12), 10: (0, 17, 16, 15),
}
TARGETS = frozenset(frozenset(edge) for edge in ((1, 2), (2, 3), (8, 9), (13, 14)))


def flatten(state: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(value for atom in state for value in (
        ATOM_VALUES[atom] if atom > 0 else ATOM_VALUES[-atom][::-1]
    ))


def atom_flip(state: tuple[int, ...], cut: int) -> tuple[int, ...]:
    return tuple(-a if abs(a) >= 8 else a for a in reversed(state[:cut]))+state[cut:]


def required_adjacencies(state: tuple[int, ...]) -> int:
    values = flatten(state)
    return sum(frozenset(edge) in TARGETS for edge in zip(values, values[1:]))


def find_at_most_five(source: tuple[int, ...]) -> tuple[tuple[int, ...] | None, int]:
    """Complete depth<=5 exclusion, with only the adjacency lower bound.

    Four missing required edges need four net productive flips. Within five
    moves a negative-delta flip is impossible. Zero-delta exchanges that break
    one required edge while making another are still allowed. No timeout,
    beam, or heuristic omission is used; original protected cores cannot split.
    """
    require(required_adjacencies(source) == 0, "source must lack all four required edges")
    visited = set()

    def visit(state, left):
        if (state, left) in visited:
            return None
        visited.add((state, left))
        present = required_adjacencies(state)
        if present == 4:
            return ()
        if 4-present > left:
            return None
        physical_cut = 0
        for cut, atom in enumerate(state, 1):
            physical_cut += len(ATOM_VALUES[abs(atom)])
            if physical_cut == 1:
                continue
            following = atom_flip(state, cut)
            after = required_adjacencies(following)
            if after < present or 4-after > left-1:
                continue
            suffix = visit(following, left-1)
            if suffix is not None:
                return (cut,)+suffix
        return None

    result = visit(source, 5)
    return result, len(visited)


def check_protected_witnesses() -> dict:
    source = (1, 2, 8, 3, 4, 5, 9, 6, 7, 10)
    result, nodes = find_at_most_five(source)
    require(result is None and nodes == 39, "canonical five-flip exclusion")
    state, physical = source, []
    for cut in (3, 2, 4, 8, 3, 8):
        physical.append(sum(len(ATOM_VALUES[abs(a)]) for a in state[:cut]))
        state = atom_flip(state, cut)
    require(tuple(physical) == (6, 5, 7, 13, 5, 13), "physical lifting of six-flip witness")
    require(replay(flatten(source), tuple(physical)) == flatten(state), "independent physical replay")
    require(required_adjacencies(state) == 4, "six-flip upper witness")

    pieces = ((1, 2), (3, 4, 5), (6, 7))
    excluded, found, search_nodes = [], 0, 0
    for order, directions in product(permutations(range(3)), product((False, True), repeat=3)):
        arrangement = ()
        for position, piece in enumerate(order):
            arrangement += (pieces[piece][::-1] if directions[position] else pieces[piece])+(8+position,)
        word, explored = find_at_most_five(arrangement)
        search_nodes += explored
        if word is None:
            excluded.append(list(arrangement))
        else:
            end = arrangement
            for cut in word:
                end = atom_flip(end, cut)
            require(len(word) <= 5 and required_adjacencies(end) == 4, "positive arrangement witness")
            found += 1
    require(found == 40 and len(excluded) == 8, "48 arrangement classification")
    return {"canonical_input": list(flatten(source)), "canonical_minimum": 6,
            "canonical_exclusion_nodes": nodes, "canonical_six_flip_word": physical,
            "arrangements": 48, "at_most_five": found, "no_word_at_most_five": excluded,
            "total_arrangement_search_nodes": search_nodes,
            "scope": "original three gap cores remain intact; no unrestricted sorting lower bound"}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json-output", type=Path)
    args = parser.parse_args()
    report = {"status": "passed", "symbolic_word_traces": check_symbolic_rewrites(),
              "substitutions": check_substitutions(), "inverse_loop_tails": check_inverse_loops(),
              "ordinary_runs_and_cost": check_spectra_and_ledgers(),
              "protected_witness": check_protected_witnesses(),
              "record_bound": "not proved by these checks"}
    rendered = json.dumps(report, indent=2)+"\n"
    if args.json_output:
        args.json_output.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
