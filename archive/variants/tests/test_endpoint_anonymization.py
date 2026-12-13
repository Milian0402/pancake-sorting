from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import pytest

import anonymized_reveal_game as ar
import model_check_anonymized_reveal_policy as am
import model_check_reveal_policy as mc
import reveal_game as rg
import verify_anonymized_reveal_game as av
import verify_reveal_game as vg
from cyclic_cases import (
    ANON,
    Case,
    _expand_at,
    anonymize_endpoint,
    canonical,
    case_key,
    expand,
    format_tokens,
    is_singleton_token,
    is_terminal,
    parse_tokens,
    roots,
    token_ids,
)
from measure_endpoint_quotient import edge_support_quotient, summarize


WEIGHTS = rg.Weights(18, 24, 11)


def test_anonymous_occurrences_are_independent_and_not_ids():
    case = canonical(
        Case(((ANON, ANON), None, (8, ANON), None), frozenset())
    )
    assert case.tokens == ((ANON, ANON), None, (0, ANON), None)
    assert token_ids(case.tokens) == [0]
    assert not is_singleton_token(case.tokens[0])


def test_anonymize_endpoint_keeps_block_and_discards_incident_knowledge():
    case = canonical(
        Case(((8, 9), None, (3, 3), None), frozenset({(8, 3)}))
    )
    child = anonymize_endpoint(case, 0, 0)
    assert child.tokens == ((ANON, 0), None, (1, 1), None)
    assert child.edges == frozenset()
    assert not is_singleton_token(child.tokens[0])


def test_both_block_ends_can_be_forgotten_without_becoming_a_singleton():
    case = canonical(Case(((4, 5), None), frozenset()))
    once = anonymize_endpoint(case, 0, 0)
    twice = anonymize_endpoint(once, 0, 1)
    assert twice.tokens[0] == (ANON, ANON)
    assert not is_singleton_token(twice.tokens[0])


def test_singleton_and_cycle_anonymization_are_rejected():
    with pytest.raises(ValueError):
        anonymize_endpoint(
            canonical(Case(((0, 0), None), frozenset())), 0, 0
        )
    cycle = canonical(Case(((0, 1),), frozenset({(0, 1)}), True))
    with pytest.raises(ValueError):
        anonymize_endpoint(cycle, 0, 0)


def test_anonymous_token_serialization_round_trip():
    text = "x,3;g;4,x;g;x,x"
    assert format_tokens(parse_tokens(text)) == text


def test_observation_can_rediscover_anonymous_endpoint():
    case = canonical(Case(((ANON, 0), None), frozenset()))
    children = _expand_at(case, 0)
    closed = canonical(Case(((0, 1),), frozenset({(0, 1)}), True))
    assert closed in children


def test_anonymous_direct_junction_has_merge_and_no_merge_branches():
    case = canonical(Case(((ANON, 0), (1, 1), None), frozenset()))
    action = ar.flip_action(case, 1, WEIGHTS)
    assert action is not None
    drops = {outcome.drop for outcome in action.outcomes}
    assert 0 in drops
    assert WEIGHTS.merge_drop(False, True) in drops


def test_symmetric_anonymous_block_flip_is_not_pruned_as_a_noop():
    case = canonical(Case(((ANON, ANON), (0, 0), None), frozenset()))
    action = ar.flip_action(case, 1, WEIGHTS)
    assert action is not None
    assert any(
        outcome.drop == WEIGHTS.merge_drop(False, True)
        for outcome in action.outcomes
    )


def test_anonymous_merge_can_close_the_spanning_cycle():
    case = canonical(
        Case(
            ((ANON, 0), (1, 1), None, (2, 2), None),
            frozenset({(0, 1), (1, 2)}),
        )
    )
    action = ar.flip_action(case, 2, WEIGHTS)
    assert action is not None
    assert any(outcome.case.cycle for outcome in action.outcomes)


def test_independent_flip_derivation_matches_reference_semantics():
    cases = [
        canonical(Case(((ANON, 0), (1, 1), None), frozenset())),
        canonical(Case(((ANON, ANON), (0, 0), None), frozenset())),
        canonical(Case(((0, ANON), None, (1, 1), None), frozenset())),
        canonical(
            Case(((0, 1), None, (ANON, ANON), None), frozenset())
        ),
        canonical(
            Case(
                ((ANON, 0), (1, 1), None, (2, 2), None),
                frozenset({(0, 1), (1, 2)}),
            )
        ),
    ]
    checked = 0
    for case in cases:
        for cut in range(1, len(case.tokens) + 1):
            generated = ar.flip_action(case, cut, WEIGHTS)
            derived = av.derive_flip(
                case,
                cut,
                WEIGHTS.singleton,
                WEIGHTS.block,
                WEIGHTS.scale,
            )
            assert (generated is None) == (derived is None)
            if generated is not None:
                left = {
                    case_key(outcome.case): outcome.drop
                    for outcome in generated.outcomes
                }
                right = {
                    key: value[1] for key, value in derived.items()
                }
                assert left == right
            checked += 1
    assert checked >= 10


def test_model_checker_observation_materializes_hidden_endpoint():
    case = canonical(Case(((ANON, 0), None), frozenset()))
    witness = mc.Witness(case, [3, 0])
    child, lengths = am.observe_reality(
        case, witness, (1, 2, 3), 0, 1
    )
    assert child == canonical(
        Case(((0, 1),), frozenset({(0, 1)}), True)
    )
    assert lengths == [3]


def test_verifier_adapter_restores_global_hooks(tmp_path, monkeypatch):
    certificate = tmp_path / "empty.tsv"
    certificate.write_text(
        "state\ttokens\tedges\tmarker\tcredit\taction\t"
        "outcome_index\ttarget\tdrop\tcost\ttag\n"
    )
    names = (
        "parse_tokens",
        "capacities",
        "merge_drop",
        "derive_flip",
        "derive_forget",
    )
    originals = {name: getattr(vg, name) for name in names}

    def fake_verify(*_args):
        assert vg.parse_tokens is av.parse_tokens
        assert vg.capacities is av.capacities
        assert vg.merge_drop is av.merge_drop
        assert vg.derive_flip is av.derive_flip
        assert vg.derive_forget is av.derive_forget
        return {}

    monkeypatch.setattr(vg, "verify", fake_verify)
    report = av.verify(certificate, 18, 24, 11, 64, 1_000_000)
    assert report["endpoint_anonymization_verified"] is True
    for name, original in originals.items():
        assert getattr(vg, name) is original


def test_concrete_witness_accepts_anonymous_block_ends():
    witness = mc.Witness(
        canonical(Case(((ANON, 0), None), frozenset())), [2, 2]
    )
    stack = (1, 2, 4, 3)
    am.witness_check(witness, stack)
    assert am.endpoint_values(witness, stack) == {0: 2}


def test_edge_support_quotient_forgets_only_unreferenced_block_ends():
    case = canonical(
        Case(
            ((0, 1), None, (2, 3), None, (4, 4), None),
            frozenset({(0, 2)}),
        )
    )
    child = edge_support_quotient(case)
    assert child.tokens == (
        (0, ANON),
        None,
        (1, ANON),
        None,
        (2, 2),
        None,
    )
    assert child.edges == frozenset({(0, 1)})


def test_quotient_summary_counts_unique_states(tmp_path):
    path = tmp_path / "cases.tsv"
    path.write_text(
        "state\ttokens\tedges\tmarker\n"
        "a\t0,1;g;2,2;g\t\t\n"
        "b\t0,1;g;2,2;g\t0-2\t\n"
        "c\t0,1;g;2,2;g\t\t\n"
    )
    report = summarize([path])
    assert report["rows"] == 3
    assert report["unique_states_before"] == 2
    assert report["states_changed"] == 2
    assert report["named_endpoints_removed"] > 0


def test_legacy_roots_keep_expected_expansion_counts():
    singleton, block = roots()
    singleton_children, _ = expand(singleton)
    block_children, _ = expand(block)
    assert len(singleton_children) == 3
    assert len(block_children) == 4
    assert sum(is_terminal(case) for case in block_children) == 1


def test_one_block_observation_can_close_target_cycle():
    block = canonical(Case(((0, 1), None), frozenset()))
    children, _ = expand(block)
    terminal = [case for case in children if is_terminal(case)]
    assert terminal == [
        canonical(Case(((0, 1),), frozenset({(0, 1)}), True))
    ]


def test_nonterminal_cycle_has_no_expansion():
    cycle = canonical(
        Case(
            ((0, 0), (1, 1), (2, 2)),
            frozenset({(0, 1), (1, 2), (0, 2)}),
            True,
        )
    )
    assert not is_terminal(cycle)
    children, endpoint = expand(cycle)
    assert children == []
    assert endpoint is None


def test_canonicalization_still_renames_isomorphic_cases():
    left = canonical(
        Case(((8, 9), None, (3, 3), None), frozenset({(8, 3)}))
    )
    right = canonical(
        Case(((2, 7), None, (11, 11), None), frozenset({(2, 11)}))
    )
    assert left == right


def test_anonymous_block_witness_is_not_singleton():
    witness = mc.Witness(
        canonical(Case(((ANON, ANON),), frozenset())), [2]
    )
    am.witness_check(witness, (1, 2))


def test_anonymize_action_is_costed_single_successor():
    case = canonical(
        Case(((4, 5), None, (8, 8), None), frozenset({(4, 8)}))
    )
    action = ar.anonymize_action(case, 0, 0, WEIGHTS)
    assert action.kind == "anonymize"
    assert action.cost == WEIGHTS.micro_charge()
    assert len(action.outcomes) == 1
    child = action.outcomes[0].case
    assert child.tokens == ((ANON, 0), None, (1, 1), None)
    assert child.edges == frozenset()


def test_named_saturated_endpoint_blocks_anonymous_merge():
    case = canonical(
        Case(
            ((ANON, 0), (1, 1), None, (2, 2), None),
            frozenset({(1, 2), (1, 0)}),
        )
    )
    action = ar.flip_action(case, 1, WEIGHTS)
    assert action is not None
    assert all(outcome.drop == 0 for outcome in action.outcomes)


def test_fully_anonymous_block_remains_block_after_merge():
    case = canonical(
        Case(((ANON, ANON), (0, 0), None), frozenset())
    )
    action = ar.flip_action(case, 1, WEIGHTS)
    assert action is not None
    merged = [
        outcome
        for outcome in action.outcomes
        if outcome.drop == WEIGHTS.merge_drop(False, True)
    ]
    assert merged
    assert merged[0].case.tokens[0][0] == ANON


def test_endpoint_forget_derivation_matches_action():
    case = canonical(
        Case(((4, 5), None, (8, 8), None), frozenset({(4, 8)}))
    )
    argument = ar.encode_endpoint_argument(0, 0)
    derived = av.derive_forget(case, -argument - 1)
    child = next(iter(derived.values()))[0]
    assert child.tokens == ((ANON, 0), None, (1, 1), None)
    assert child.edges == frozenset()
