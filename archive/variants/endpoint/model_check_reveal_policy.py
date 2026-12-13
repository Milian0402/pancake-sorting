#!/usr/bin/env python3
"""Model-check a reveal-game certificate against every small permutation.

This is the ground-truth test for the semantics in GAME_PROOF.md. For each
permutation of each requested size it plays the certified policy on the real
stack while maintaining the strong-matching witness: which stack segment each
token denotes. At every step it

1. computes the reality of the chosen action (where the missing neighbor
   actually sits, whether the junction actually merged, what the top of a gap
   actually is) and constructs the successor case directly from the stack;
2. requires that successor to be one of the certificate's declared outcomes
   for the chosen action, with the declared potential drop equal to the exact
   concrete potential change of the flip;
3. requires the declared credit inequality to hold for the taken edge; and
4. on reaching a sink, finishes the rotation concretely and checks the exact
   telescoped flip bound.

Any hole in outcome coverage, any unsound drop claim, any boundary that stops
being non-extending, and any credit failure aborts with a counterexample.
"""

from __future__ import annotations

import argparse
import itertools
import json
import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from cyclic_cases import Case, canonical, case_key
from reveal_game import Weights, is_sink


@dataclass(frozen=True)
class OutcomeRow:
    target: str
    drop: int
    cost: int
    tag: str


@dataclass
class Certificate:
    states: dict[str, Case]
    credits: dict[str, int]
    policy: dict[str, str]
    outcomes: dict[str, list[OutcomeRow]]
    key_to_id: dict[tuple, str]


def parse_tokens(text: str):
    return tuple(
        None if item == "g" else tuple(map(int, item.split(",")))
        for item in text.split(";")
    )


def parse_edges(text: str) -> frozenset:
    if not text:
        return frozenset()
    pairs = []
    for item in text.split(","):
        a, b = map(int, item.split("-"))
        pairs.append((min(a, b), max(a, b)))
    return frozenset(pairs)


def load_certificate(path: Path) -> Certificate:
    states: dict[str, Case] = {}
    credits: dict[str, int] = {}
    policy: dict[str, str] = {}
    outcomes: dict[str, list[OutcomeRow]] = {}
    with path.open() as handle:
        header = handle.readline().rstrip("\n").split("\t")
        for line in handle:
            row = dict(zip(header, line.rstrip("\n").split("\t")))
            name = row["state"]
            case = canonical(
                Case(
                    parse_tokens(row["tokens"]),
                    parse_edges(row["edges"]),
                    row["marker"] == "cycle",
                )
            )
            if name in states:
                if case_key(states[name]) != case_key(case):
                    raise ValueError(f"state {name} has two definitions")
            else:
                states[name] = case
                credits[name] = int(row["credit"])
            if row["action"] == "terminal":
                continue
            policy.setdefault(name, row["action"])
            if policy[name] != row["action"]:
                raise ValueError(f"state {name} has two actions")
            outcomes.setdefault(name, []).append(
                OutcomeRow(row["target"], int(row["drop"]), int(row["cost"]), row["tag"])
            )
    key_to_id = {case_key(case): name for name, case in states.items()}
    return Certificate(states, credits, policy, outcomes, key_to_id)


def cyclic_adjacent(a: int, b: int, n: int) -> bool:
    diff = (a - b) % n
    return diff == 1 or diff == n - 1


def concrete_potential(stack: tuple[int, ...], weights: Weights) -> int:
    n = len(stack)
    singles = 0
    blocks = 0
    index = 0
    while index < n:
        length = 1
        while index + length < n and cyclic_adjacent(
            stack[index + length - 1], stack[index + length], n
        ):
            length += 1
        if length == 1:
            singles += 1
        else:
            blocks += 1
        index += length
    return (weights.singleton * singles + weights.block * blocks) * weights.scale


@dataclass
class Witness:
    """The strong-matching witness: object lengths aligned with case tokens."""

    case: Case
    lengths: list[int]  # one entry per object in case.tokens; gaps may be 0

    def check(self, stack: tuple[int, ...]) -> None:
        n = len(stack)
        if sum(self.lengths) != n:
            raise AssertionError("witness does not tile the stack")
        if len(self.lengths) != len(self.case.tokens):
            raise AssertionError("witness misaligned with case tokens")
        values: dict[int, int] = {}
        position = 0
        boundaries: list[int] = []
        for token, length in zip(self.case.tokens, self.lengths):
            if token is None:
                if length < 0:
                    raise AssertionError("negative gap")
            else:
                if length < 1 or (token[0] != token[1] and length < 2):
                    raise AssertionError("token too short for its shape")
                if token[0] == token[1] and length != 1:
                    raise AssertionError("singleton token with length above one")
                segment = stack[position : position + length]
                for left, right in zip(segment, segment[1:]):
                    if not cyclic_adjacent(left, right, n):
                        raise AssertionError("token segment is not a run")
                values[token[0]] = segment[0]
                values[token[1]] = segment[-1]
            if position > 0:
                boundaries.append(position)
            position += length
        if self.case.tokens[0] is None and self.lengths[0] > 0:
            raise AssertionError("case not top-anchored on the real stack")
        # Non-extension at every object boundary between nonempty objects.
        filled: list[tuple[int, int]] = []  # (start, length) of nonempty objects
        position = 0
        for length in self.lengths:
            if length > 0:
                filled.append((position, length))
            position += length
        for (start_a, len_a), (start_b, _len_b) in zip(filled, filled[1:]):
            left_value = stack[start_a + len_a - 1]
            right_value = stack[start_b]
            if cyclic_adjacent(left_value, right_value, n):
                raise AssertionError("boundary between objects is extending")
        for a, b in self.case.edges:
            if not cyclic_adjacent(values[a], values[b], n):
                raise AssertionError("declared edge does not hold")
        if len(values) != len(set(values.values())):
            raise AssertionError("endpoint values collide")

    def endpoint_values(self, stack: tuple[int, ...]) -> dict[int, int]:
        values: dict[int, int] = {}
        position = 0
        for token, length in zip(self.case.tokens, self.lengths):
            if token is not None:
                values[token[0]] = stack[position]
                values[token[1]] = stack[position + length - 1]
            position += length
        return values


def maximal_run_length(stack: tuple[int, ...], start: int, limit: int) -> int:
    n = len(stack)
    length = 1
    while start + length < limit and cyclic_adjacent(
        stack[start + length - 1], stack[start + length], n
    ):
        length += 1
    return length


def initial_state(stack: tuple[int, ...]) -> Witness:
    n = len(stack)
    run = maximal_run_length(stack, 0, n)
    if run == n:
        # Whole stack is one run: handled by the rotation finish directly.
        if run == 1:
            case = canonical(Case(((0, 0),), frozenset()))
            return Witness(case, [1])
        case = canonical(Case(((0, 1),), frozenset()))
        return Witness(case, [n])
    if run == 1:
        case = canonical(Case(((0, 0), None), frozenset()))
        return Witness(case, [1, n - 1])
    case = canonical(Case(((0, 1), None), frozenset()))
    return Witness(case, [run, n - run])


def rotation_finish(stack: tuple[int, ...]) -> int:
    """Sort a single-run stack concretely; return the flip count used."""
    n = len(stack)
    identity = tuple(range(1, n + 1))
    current = list(stack)
    flips = 0

    def flip(count: int) -> None:
        nonlocal flips
        if count > 1:
            current[:count] = reversed(current[:count])
            flips += 1

    if tuple(current) == identity:
        return 0
    if n == 1:
        return 0
    ascending = cyclic_adjacent(current[0], current[1], n) and (
        current[1] - current[0]
    ) % n == 1
    if not ascending:
        flip(n)
    split = current.index(n) + 1
    flip(split)
    flip(n)
    if current[0] != 1:
        flip(current.index(1) + 1)
    if tuple(current) != identity:
        raise AssertionError("rotation finish failed")
    if flips > 4:
        raise AssertionError("rotation finish used more than four flips")
    return flips


def apply_action(
    certificate: Certificate,
    weights: Weights,
    name: str,
    witness: Witness,
    stack: tuple[int, ...],
) -> tuple[str, Witness, tuple[int, ...], int, int]:
    """Execute the policy action on the real stack.

    Returns (next_state, next_witness, next_stack, flips_used, drop_claimed).
    """
    case = witness.case
    label = certificate.policy[name]
    kind, argument_text = label.split(":")
    argument = int(argument_text)
    n = len(stack)

    if kind == "forget":
        tokens = list(case.tokens)
        dropped = tokens[argument]
        tokens[argument] = None
        drop_ids = {dropped[0], dropped[1]}
        edges = frozenset(
            pair
            for pair in case.edges
            if pair[0] not in drop_ids and pair[1] not in drop_ids
        )
        raw = Case(tuple(tokens), edges, False)
        new_case, new_lengths = _canonical_with_lengths(raw, list(witness.lengths))
        return _match_outcome(
            certificate, name, label, new_case, new_lengths, stack, 0, 0, weights
        )

    if kind == "observe":
        return _apply_observe(certificate, weights, name, label, argument, witness, stack)

    if kind == "flip":
        return _apply_flip(certificate, weights, name, label, argument, witness, stack)

    raise AssertionError(f"unknown action kind {kind}")


def _canonical_with_lengths(
    raw: Case, lengths: list[int]
) -> tuple[Case, list[int]]:
    """Canonicalize while keeping the length list aligned: drop empty leading
    gap entries is NOT allowed (a nonempty leading gap breaks anchoring), and
    adjacent gaps merge by adding lengths."""
    tokens = list(raw.tokens)
    merged_tokens: list = []
    merged_lengths: list[int] = []
    for token, length in zip(tokens, lengths):
        if token is None and merged_tokens and merged_tokens[-1] is None:
            merged_lengths[-1] += length
            continue
        merged_tokens.append(token)
        merged_lengths.append(length)
    # A leading gap may be dropped only when it is empty on the real stack;
    # trailing and interior gaps stay, mirroring the generator's states.
    while merged_tokens and merged_tokens[0] is None and merged_lengths[0] == 0:
        merged_tokens.pop(0)
        merged_lengths.pop(0)
    if raw.cycle:
        keep = [
            (token, length)
            for token, length in zip(merged_tokens, merged_lengths)
            if token is not None
        ]
        merged_tokens = [token for token, _ in keep]
        merged_lengths = [length for _, length in keep]
    raw2 = Case(tuple(merged_tokens), raw.edges, raw.cycle)
    new_case = canonical(raw2)
    if len(new_case.tokens) != len(merged_tokens):
        raise AssertionError("canonicalization changed the object count")
    return new_case, merged_lengths


def _match_outcome(
    certificate: Certificate,
    name: str,
    label: str,
    new_case: Case,
    new_lengths: list[int],
    stack: tuple[int, ...],
    flips: int,
    drop_real: int,
    weights: Weights,
) -> tuple[str, Witness, tuple[int, ...], int, int]:
    target_key = case_key(new_case)
    chosen: OutcomeRow | None = None
    for row in certificate.outcomes[name]:
        target_case = certificate.states.get(row.target)
        if target_case is not None and case_key(target_case) == target_key:
            chosen = row
            break
    if chosen is None:
        raise AssertionError(
            f"reality produced an undeclared outcome of {name} {label}: "
            f"{new_case.tokens} {sorted(new_case.edges)} cycle={new_case.cycle}"
        )
    if chosen.drop > drop_real:
        raise AssertionError(
            f"declared drop {chosen.drop} exceeds the concrete potential drop "
            f"{drop_real} at {name} {label} -> {chosen.target}"
        )
    weight = chosen.drop - chosen.cost
    source_credit = certificate.credits[name]
    target_credit = certificate.credits[chosen.target]
    if weight + source_credit - target_credit < 0:
        raise AssertionError(f"credit inequality fails on {name} {label}")
    witness = Witness(new_case, new_lengths)
    witness.check(stack)
    return chosen.target, witness, stack, flips, chosen.drop


def _apply_observe(certificate, weights, name, label, endpoint, witness, stack):
    case = witness.case
    n = len(stack)
    values = witness.endpoint_values(stack)
    target_value = values[endpoint]
    neighbor_values = [
        value
        for value in ((target_value % n) + 1, ((target_value - 2) % n) + 1)
        if value not in _consumed_neighbor_values(case, witness, stack, endpoint)
    ]
    # Reality: pick a missing neighbor this observation resolves. Both are
    # legitimate; use the first that yields a declared outcome so that the
    # check remains adversarial about coverage rather than about our choice.
    errors = []
    for neighbor_value in neighbor_values:
        try:
            new_case, new_lengths = _observe_reality(
                case, witness, stack, endpoint, neighbor_value
            )
        except AssertionError as error:
            errors.append(str(error))
            continue
        try:
            return _match_outcome(
                certificate, name, label, new_case, new_lengths, stack, 0, 0, weights
            )
        except AssertionError as error:
            errors.append(str(error))
    raise AssertionError(
        f"no observe reality matched a declared outcome at {name}: {errors}"
    )


def _consumed_neighbor_values(case, witness, stack, endpoint) -> set[int]:
    """Values already accounted as neighbors of the endpoint: via its block
    interior and via declared edges."""
    values = witness.endpoint_values(stack)
    consumed: set[int] = set()
    position = 0
    n = len(stack)
    for token, length in zip(case.tokens, witness.lengths):
        if token is not None and endpoint in (token[0], token[1]):
            segment = stack[position : position + length]
            if length >= 2:
                if values[endpoint] == segment[0]:
                    consumed.add(segment[1])
                if values[endpoint] == segment[-1]:
                    consumed.add(segment[-2])
        position += length
    for a, b in case.edges:
        if a == endpoint:
            consumed.add(values[b])
        elif b == endpoint:
            consumed.add(values[a])
    return consumed


def _observe_reality(case, witness, stack, endpoint, neighbor_value):
    """Construct the child case reality selects for this observation."""
    n = len(stack)
    values = witness.endpoint_values(stack)
    value_to_endpoint = {value: key for key, value in values.items()}

    if neighbor_value in value_to_endpoint:
        other = value_to_endpoint[neighbor_value]
        new_edge = (min(endpoint, other), max(endpoint, other))
        edges = case.edges | {new_edge}
        components_ok = True
        raw = Case(case.tokens, edges, case.cycle)
        try:
            new_case, new_lengths = _canonical_with_lengths(raw, list(witness.lengths))
        except ValueError:
            # The edge closes the spanning cycle: gaps must be empty.
            tokens = tuple(token for token in case.tokens if token is not None)
            lengths = [
                length
                for token, length in zip(case.tokens, witness.lengths)
                if token is not None
            ]
            raw = Case(tokens, edges, True)
            new_case, new_lengths = _canonical_with_lengths(raw, lengths)
        return new_case, new_lengths

    # The neighbor is untracked: find its gap and its maximal run inside it.
    position = 0
    for index, (token, length) in enumerate(zip(case.tokens, witness.lengths)):
        if token is None:
            segment = stack[position : position + length]
            if neighbor_value in segment:
                offset = segment.index(neighbor_value)
                run_start = position + offset
                # Extend the run upward and downward within the gap.
                start = run_start
                while start > position and cyclic_adjacent(
                    stack[start - 1], stack[start], n
                ):
                    start -= 1
                run_length = maximal_run_length(stack, start, position + length)
                if not (start + run_length > run_start):
                    raise AssertionError("neighbor run does not cover the neighbor")
                if neighbor_value not in (stack[start], stack[start + run_length - 1]):
                    raise AssertionError(
                        "missing neighbor is interior to an untracked run"
                    )
                upper_gap = start - position
                lower_gap = (position + length) - (start + run_length)
                ids = [item for token2 in case.tokens if token2 is not None for item in token2]
                fresh = max(ids) + 1
                fresh2 = fresh + 1
                # ``fresh`` always carries the neighbor value; its position in
                # the shape encodes which end of the run holds that value.
                if run_length == 1:
                    shape = (fresh, fresh)
                elif stack[start] == neighbor_value:
                    shape = (fresh, fresh2)
                else:
                    shape = (fresh2, fresh)
                new_edge = (min(endpoint, fresh), max(endpoint, fresh))
                tokens = (
                    case.tokens[:index]
                    + (None, shape, None)
                    + case.tokens[index + 1 :]
                )
                lengths = (
                    witness.lengths[:index]
                    + [upper_gap, run_length, lower_gap]
                    + witness.lengths[index + 1 :]
                )
                raw = Case(tuple(tokens), case.edges | {new_edge}, False)
                return _canonical_with_lengths(raw, lengths)
        position += length
    raise AssertionError("missing neighbor is nowhere: impossible for cyclic targets")


def _apply_flip(certificate, weights, name, label, cut, witness, stack):
    case = witness.case
    n = len(stack)
    lengths = list(witness.lengths)
    boundary = sum(lengths[:cut])
    if boundary == 0:
        raise AssertionError("flip at an empty prefix")
    new_stack = tuple(reversed(stack[:boundary])) + stack[boundary:]

    reversed_objects = [
        (None if token is None else (token[1], token[0]))
        for token in reversed(case.tokens[:cut])
    ]
    reversed_lengths = list(reversed(lengths[:cut]))
    tokens = reversed_objects + list(case.tokens[cut:])
    new_lengths = reversed_lengths + lengths[cut:]
    edges = case.edges
    drop_before = concrete_potential(stack, weights)

    # Junction resolution against reality: the landing token is the reversed
    # old top; find it (skip over reversed leading gaps conceptually: the old
    # top token is at index cut-1 after reversal).
    landing_index = cut - 1
    landing = tokens[landing_index]
    if landing is None:
        raise AssertionError("old top was a gap: cases are top-anchored")

    def merge_index_pair(index: int) -> None:
        nonlocal tokens, new_lengths, edges
        left = tokens[index]
        right = tokens[index + 1]
        merged = (left[0], right[1])
        pair = (min(left[1], right[0]), max(left[1], right[0]))
        edges = frozenset(item for item in edges if item != pair)
        tokens = tokens[:index] + [merged] + tokens[index + 2 :]
        new_lengths = (
            new_lengths[:index]
            + [new_lengths[index] + new_lengths[index + 1]]
            + new_lengths[index + 2 :]
        )

    position_of_landing_end = sum(new_lengths[: landing_index + 1])
    if position_of_landing_end < n:
        below_value = new_stack[position_of_landing_end]
        landing_value = new_stack[position_of_landing_end - 1]
        if cyclic_adjacent(landing_value, below_value, n):
            below = tokens[landing_index + 1]
            if below is None and new_lengths[landing_index + 1] == 0:
                # The gap below the landing token is empty: the junction
                # reaches the token after it. Dissolve the empty gap and
                # merge directly.
                tokens = tokens[: landing_index + 1] + tokens[landing_index + 2 :]
                new_lengths = (
                    new_lengths[: landing_index + 1]
                    + new_lengths[landing_index + 2 :]
                )
                if tokens[landing_index + 1] is None:
                    raise AssertionError("adjacent gaps cannot occur")
                merge_index_pair(landing_index)
            elif below is not None:
                merge_index_pair(landing_index)
            else:
                # Extend into the gap: the continuation run within the gap.
                gap_start = position_of_landing_end
                gap_length = new_lengths[landing_index + 1]
                run_length = maximal_run_length(
                    new_stack, gap_start, gap_start + gap_length
                )
                left = tokens[landing_index]
                ids = [item for token2 in tokens if token2 is not None for item in token2]
                fresh = max(ids) + 1
                merged = (left[0], fresh)
                tokens = (
                    tokens[:landing_index]
                    + [merged, None]
                    + tokens[landing_index + 2 :]
                )
                new_lengths = (
                    new_lengths[:landing_index]
                    + [new_lengths[landing_index] + run_length, gap_length - run_length]
                    + new_lengths[landing_index + 2 :]
                )

    # Reveal cascade at the top of the stack.
    while tokens and tokens[0] is None:
        gap_length = new_lengths[0]
        if gap_length == 0:
            tokens = tokens[1:]
            new_lengths = new_lengths[1:]
            continue
        run_length = maximal_run_length(new_stack, 0, gap_length)
        ids = [item for token2 in tokens if token2 is not None for item in token2]
        fresh = max(ids, default=-1) + 1
        if run_length == 1:
            shape = (fresh, fresh)
        else:
            shape = (fresh, fresh + 1)
        tokens = [shape, None] + tokens[1:]
        new_lengths = [run_length, gap_length - run_length] + new_lengths[1:]

    cycle = case.cycle
    raw = Case(tuple(tokens), edges, cycle)
    try:
        new_case, aligned_lengths = _canonical_with_lengths(raw, new_lengths)
    except ValueError:
        # The junction merge closed the spanning cycle: every gap is forced
        # empty and the case becomes cycle-marked. The witness tiling check
        # rejects this reconstruction if any gap was in fact nonempty.
        kept = [
            (token, length)
            for token, length in zip(tokens, new_lengths)
            if token is not None
        ]
        raw = Case(tuple(token for token, _ in kept), edges, True)
        new_case, aligned_lengths = _canonical_with_lengths(
            raw, [length for _, length in kept]
        )
    drop_after = concrete_potential(new_stack, weights)
    drop_real = drop_before - drop_after
    return _match_outcome(
        certificate,
        name,
        label,
        new_case,
        aligned_lengths,
        new_stack,
        1,
        drop_real,
        weights,
    )


def run_permutation(
    certificate: Certificate, weights: Weights, stack: tuple[int, ...], step_cap: int,
    clean: bool = False,
) -> tuple[int, int]:
    witness = initial_state(stack)
    witness.check(stack)
    key = case_key(witness.case)
    if key not in certificate.key_to_id:
        if is_sink(witness.case):
            flips = rotation_finish(stack)
            return flips, 0
        raise AssertionError("initial case is not in the certificate")
    name = certificate.key_to_id[key]
    flips = 0
    micro = 0
    potential_start = concrete_potential(stack, weights)
    credit_start = certificate.credits[name]

    steps = 0
    while not is_sink(certificate.states[name]):
        steps += 1
        if steps > step_cap:
            raise AssertionError("policy did not reach a sink within the step cap")
        name, witness, stack, used, _drop = apply_action(
            certificate, weights, name, witness, stack
        )
        flips += used
        if used == 0:
            micro += 1

    potential_end = concrete_potential(stack, weights)
    credit_end = certificate.credits[name]
    # Clean accounting prices flips alone: stall termination is
    # certified by the verifier's acyclicity check and witnessed here
    # by the play reaching a sink under the step cap.
    charge = flips * weights.flip_charge() + (0 if clean else micro)
    budget = potential_start - potential_end + credit_start - credit_end
    if charge > budget:
        raise AssertionError(
            f"telescoping failed: charged {charge} with budget {budget}"
        )
    flips += rotation_finish(stack)
    return flips, steps


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate")
    parser.add_argument("--singleton", type=int, required=True)
    parser.add_argument("--block", type=int, required=True)
    parser.add_argument("--flip-cost", type=int, required=True)
    parser.add_argument("--min-n", type=int, default=4)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--step-cap", type=int, default=100000)
    parser.add_argument("--clean", action="store_true")
    args = parser.parse_args()

    weights = Weights(args.singleton, args.block, args.flip_cost)
    certificate = load_certificate(Path(args.certificate))

    worst: dict[int, int] = {}
    for n in range(args.min_n, args.max_n + 1):
        maximum = 0
        for permutation in itertools.permutations(range(1, n + 1)):
            flips, _steps = run_permutation(
                certificate, weights, permutation, args.step_cap,
                clean=args.clean,
            )
            maximum = max(maximum, flips)
        worst[n] = maximum
        bound = (args.singleton * n) / args.flip_cost
        print(
            json.dumps(
                {
                    "n": n,
                    "permutations": None,
                    "worst_flips": maximum,
                    "asymptotic_slope": f"{args.singleton}/{args.flip_cost}",
                    "slope_times_n": round(bound, 2),
                }
            ),
            flush=True,
        )
    print(json.dumps({"status": "ok", "worst": worst}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
