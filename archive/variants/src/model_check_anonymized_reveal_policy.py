#!/usr/bin/env python3
"""Concrete small-n model checker for endpoint-anonymized certificates."""

from __future__ import annotations

import model_check_reveal_policy as mc
from anonymized_reveal_game import decode_endpoint_argument
from cyclic_cases import (
    ANON,
    Case,
    anonymize_endpoint,
    edge,
    is_singleton_token,
    parse_tokens,
    token_ids,
)


def witness_check(self: mc.Witness, stack: tuple[int, ...]) -> None:
    n = len(stack)
    if sum(self.lengths) != n:
        raise AssertionError("witness does not tile the stack")
    if len(self.lengths) != len(self.case.tokens):
        raise AssertionError("witness misaligned with case tokens")
    values: dict[int, int] = {}
    position = 0
    for token, length in zip(self.case.tokens, self.lengths):
        if token is None:
            if length < 0:
                raise AssertionError("negative gap")
        else:
            singleton = is_singleton_token(token)
            if length < 1 or (not singleton and length < 2):
                raise AssertionError("token too short for its shape")
            if singleton and length != 1:
                raise AssertionError("singleton token with length above one")
            segment = stack[position : position + length]
            for left, right in zip(segment, segment[1:]):
                if not mc.cyclic_adjacent(left, right, n):
                    raise AssertionError("token segment is not a run")
            if token[0] != ANON:
                values[token[0]] = segment[0]
            if token[1] != ANON:
                values[token[1]] = segment[-1]
        position += length
    if self.case.tokens[0] is None and self.lengths[0] > 0:
        raise AssertionError("case not top-anchored on the real stack")

    filled: list[tuple[int, int]] = []
    position = 0
    for length in self.lengths:
        if length > 0:
            filled.append((position, length))
        position += length
    for (start_a, len_a), (start_b, _len_b) in zip(filled, filled[1:]):
        left_value = stack[start_a + len_a - 1]
        right_value = stack[start_b]
        if mc.cyclic_adjacent(left_value, right_value, n):
            raise AssertionError("boundary between objects is extending")
    for a, b in self.case.edges:
        if not mc.cyclic_adjacent(values[a], values[b], n):
            raise AssertionError("declared edge does not hold")
    if len(values) != len(set(values.values())):
        raise AssertionError("named endpoint values collide")


def endpoint_values(
    self: mc.Witness, stack: tuple[int, ...]
) -> dict[int, int]:
    values: dict[int, int] = {}
    position = 0
    for token, length in zip(self.case.tokens, self.lengths):
        if token is not None:
            if token[0] != ANON:
                values[token[0]] = stack[position]
            if token[1] != ANON:
                values[token[1]] = stack[position + length - 1]
        position += length
    return values


def _canonical_observation(
    tokens: list,
    lengths: list[int],
    edges: frozenset,
):
    raw = Case(tuple(tokens), edges, False)
    try:
        return mc._canonical_with_lengths(raw, lengths)
    except ValueError:
        kept = [
            (token, length)
            for token, length in zip(tokens, lengths)
            if token is not None
        ]
        closed = Case(
            tuple(token for token, _ in kept),
            edges,
            True,
        )
        return mc._canonical_with_lengths(
            closed, [length for _, length in kept]
        )


def observe_reality(
    case: Case,
    witness: mc.Witness,
    stack: tuple[int, ...],
    endpoint: int,
    neighbor_value: int,
):
    """Construct one concrete observation child, including hidden endpoints."""
    n = len(stack)
    values = endpoint_values(witness, stack)
    value_to_endpoint = {value: key for key, value in values.items()}

    if neighbor_value in value_to_endpoint:
        other = value_to_endpoint[neighbor_value]
        return _canonical_observation(
            list(case.tokens),
            list(witness.lengths),
            case.edges | {edge(endpoint, other)},
        )

    first_fresh = max(token_ids(case.tokens), default=-1) + 1
    position = 0
    for index, (token, length) in enumerate(
        zip(case.tokens, witness.lengths)
    ):
        if token is not None:
            segment = stack[position : position + length]
            endpoint_values_at_token = (segment[0], segment[-1])
            for side, value in enumerate(endpoint_values_at_token):
                if token[side] != ANON or value != neighbor_value:
                    continue
                materialized = list(token)
                materialized[side] = first_fresh
                tokens = list(case.tokens)
                tokens[index] = (materialized[0], materialized[1])
                return _canonical_observation(
                    tokens,
                    list(witness.lengths),
                    case.edges | {edge(endpoint, first_fresh)},
                )
        else:
            segment = stack[position : position + length]
            if neighbor_value in segment:
                offset = segment.index(neighbor_value)
                run_start = position + offset
                start = run_start
                while start > position and mc.cyclic_adjacent(
                    stack[start - 1], stack[start], n
                ):
                    start -= 1
                run_length = mc.maximal_run_length(
                    stack, start, position + length
                )
                if not (start + run_length > run_start):
                    raise AssertionError(
                        "neighbor run does not cover the neighbor"
                    )
                if neighbor_value not in (
                    stack[start],
                    stack[start + run_length - 1],
                ):
                    raise AssertionError(
                        "missing neighbor is interior to an untracked run"
                    )
                upper_gap = start - position
                lower_gap = (
                    position + length - (start + run_length)
                )
                fresh2 = first_fresh + 1
                if run_length == 1:
                    shape = (first_fresh, first_fresh)
                elif stack[start] == neighbor_value:
                    shape = (first_fresh, fresh2)
                else:
                    shape = (fresh2, first_fresh)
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
                raw = Case(
                    tuple(tokens),
                    case.edges | {edge(endpoint, first_fresh)},
                    False,
                )
                return mc._canonical_with_lengths(raw, lengths)
        position += length
    raise AssertionError(
        "missing neighbor is nowhere: impossible for cyclic targets"
    )


_base_apply_action = mc.apply_action


def apply_action(
    certificate: mc.Certificate,
    weights,
    name: str,
    witness: mc.Witness,
    stack: tuple[int, ...],
):
    label = certificate.policy[name]
    kind, argument_text = label.split(":")
    if kind != "anonymize":
        return _base_apply_action(certificate, weights, name, witness, stack)
    token_index, side = decode_endpoint_argument(int(argument_text))
    child = anonymize_endpoint(witness.case, token_index, side)
    new_case, new_lengths = mc._canonical_with_lengths(
        child, list(witness.lengths)
    )
    return mc._match_outcome(
        certificate,
        name,
        label,
        new_case,
        new_lengths,
        stack,
        0,
        0,
        weights,
    )


def install() -> None:
    mc.parse_tokens = parse_tokens
    mc.Witness.check = witness_check
    mc.Witness.endpoint_values = endpoint_values
    mc._observe_reality = observe_reality
    mc.apply_action = apply_action


def main() -> int:
    install()
    return mc.main()


if __name__ == "__main__":
    raise SystemExit(main())
