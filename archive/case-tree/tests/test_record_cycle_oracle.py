import sys
import types
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from record_cycle_oracle import (
    PolicyEdge,
    analyze_policy,
    distinct_cycle_vectors,
    optimize_policy_ratio,
    parse_certificate,
    report_json,
    shortest_potential,
    verify_policy_semantics,
)


def edge(index, source, target, ds, db, flips, action=None):
    return PolicyEdge(
        index,
        source,
        target,
        action or (f"flip:{index + 1}" if flips else f"observe:{index}"),
        ds,
        db,
        flips,
    )


def motif_cycle(prefix, start_index, vectors):
    vertices = [f"{prefix}{i}" for i in range(len(vectors))]
    edges = [
        edge(
            start_index + offset,
            vertices[offset],
            vertices[(offset + 1) % len(vertices)],
            ds,
            db,
            flips,
        )
        for offset, (ds, db, flips) in enumerate(vectors)
    ]
    return set(vertices), edges


def test_bellman_ford_returns_an_explicit_negative_cycle():
    vertices = {"a", "b"}
    edges = [edge(0, "a", "b", 0, 0, 1), edge(1, "b", "a", 0, 0, 0)]
    _, witness = shortest_potential(vertices, edges, lambda item: -item.flips)
    assert witness is not None
    assert witness.states()[0] == witness.states()[-1]
    assert sum(-item.flips for item in witness.edges) < 0


def test_optimizer_recovers_18_over_11_from_the_two_binding_motifs():
    p1_vertices, p1 = motif_cycle(
        "p1_", 0,
        [(2, -1, 1), (1, 0, 1), (1, 0, 1),
         (1, 0, 1), (0, 0, 1), (0, 0, 1)],
    )
    p2_vertices, p2 = motif_cycle(
        "p2_", len(p1),
        [(1, 0, 1), (0, 1, 1), (0, 1, 1),
         (0, 0, 1), (0, 0, 1), (0, 0, 1)],
    )
    optimum = optimize_policy_ratio(p1_vertices | p2_vertices, p1 + p2)
    assert optimum is not None
    assert optimum.singleton == Fraction(18, 11)
    assert optimum.block == Fraction(24, 11)


def test_optimizer_handles_a_single_ss_cycle():
    optimum = optimize_policy_ratio(
        {"x"}, [edge(100, "x", "x", 2, -1, 1)]
    )
    assert optimum is not None
    assert optimum.singleton == Fraction(1, 2)
    assert optimum.block == 0


def test_base_negative_cycle_is_reported_before_optimization():
    analysis = analyze_policy(
        {"s"}, [edge(0, "s", "s", 0, 0, 1)],
        singleton=18, block=24, flip_cost=11,
    )
    assert not analysis["base_feasible"]
    assert analysis["negative_cycle"] is not None


def test_zero_flip_cycle_is_a_separate_termination_failure():
    vertices = {"a", "b"}
    edges = [edge(0, "a", "b", 0, 0, 0), edge(1, "b", "a", 0, 0, 0)]
    analysis = analyze_policy(
        vertices, edges, singleton=18, block=24, flip_cost=11
    )
    assert analysis["base_feasible"]
    assert analysis["termination_rank"] is None
    assert analysis["zero_flip_cycle"] is not None


def test_cycle_vector_enumerator_deduplicates_compositions():
    vertices = {"a", "b", "c"}
    edges = [
        edge(0, "a", "b", 1, 0, 1),
        edge(1, "b", "a", 1, 0, 1),
        edge(2, "a", "c", 1, 0, 1),
        edge(3, "c", "a", 1, 0, 1),
    ]
    vectors, truncated = distinct_cycle_vectors(vertices, edges)
    assert not truncated
    assert {
        (cycle.d_singletons, cycle.d_blocks, cycle.flips)
        for cycle in vectors
    } == {(2, 0, 2)}


def test_committed_cap5_policy_reweights_exactly_to_gates_bound():
    root = Path(__file__).resolve().parent.parent
    certificate = root / "data/reveal_certificates/lazy_9_12_5_cap5.tsv"
    vertices, edges = parse_certificate(
        certificate, singleton=9, block=12, flip_cost=5, scale=64
    )
    analysis = analyze_policy(
        vertices, edges, singleton=9, block=12, flip_cost=5
    )
    assert analysis["base_feasible"]
    assert analysis["termination_rank"] is not None
    optimum = analysis["optimum"]
    assert optimum is not None
    assert optimum.singleton == Fraction(5, 3)
    assert optimum.block == Fraction(7, 3)

    report = report_json(
        vertices, edges, analysis, singleton=9, block=12, flip_cost=5
    )
    optimum_report = report["fixed_policy_optimum"]
    assert optimum_report is not None
    credit = {
        state: Fraction(value)
        for state, value in optimum_report["state_credit"].items()
    }
    rank = report["termination"]["rank"]
    assert rank is not None
    for item in edges:
        slack = (
            Fraction(5, 3) * item.d_singletons
            + Fraction(7, 3) * item.d_blocks
            - item.flips
            + credit[item.source]
            - credit[item.target]
        )
        assert slack >= 0
        if item.flips == 0:
            assert rank[item.source] > rank[item.target]

    critical = optimum_report["critical_sccs"]
    assert [component["size"] for component in critical] == [29]
    assert {
        (cycle["d_singletons"], cycle["d_blocks"], cycle["flips"])
        for cycle in critical[0]["cycle_vectors"]
    } == {(2, -1, 1), (1, 1, 4), (3, 0, 5), (2, 2, 8)}


def test_parser_rejects_a_target_without_state_definition(tmp_path):
    path = tmp_path / "broken.tsv"
    path.write_text(
        "state\ttokens\tedges\tmarker\tcredit\taction\t"
        "outcome_index\ttarget\tdrop\tcost\ttag\n"
        "s0\t0,0\t\t\t0\tflip:1\t0\ts1\t0\t704\tn\n"
    )
    with pytest.raises(ValueError, match="targets missing"):
        parse_certificate(
            path, singleton=18, block=24, flip_cost=11, scale=64
        )


def test_semantic_adapter_ignores_historical_micro_costs(tmp_path, monkeypatch):
    class FakeCase:
        def __init__(self, tokens, edges, cycle):
            self.tokens = tokens
            self.edges = edges
            self.cycle = cycle

    def case_key(case):
        return (case.tokens, case.cycle)

    verifier = types.ModuleType("verify_reveal_game")
    verifier.parse_tokens = lambda text: (text,)
    verifier.parse_edges = lambda _text: frozenset()
    verifier.is_sink_case = lambda case: case.tokens == ("sink",)

    def derive_flip(case, argument, singleton, block, scale):
        assert case.tokens == ("root",)
        assert (argument, singleton, block, scale) == (1, 9, 12, 64)
        target = FakeCase(("sink",), frozenset(), False)
        return {case_key(target): (target, 0)}

    verifier.derive_flip = derive_flip
    verifier.derive_observe = lambda _case, _argument: {}
    verifier.derive_forget = lambda _case, _argument: {}

    cases = types.ModuleType("cyclic_cases")
    cases.Case = FakeCase
    cases.canonical = lambda case: case
    cases.case_key = case_key
    cases.free_endpoints = lambda _case: []
    cases.roots = lambda: [FakeCase(("root",), frozenset(), False)]
    monkeypatch.setitem(sys.modules, "verify_reveal_game", verifier)
    monkeypatch.setitem(sys.modules, "cyclic_cases", cases)

    certificate = tmp_path / "policy.tsv"
    certificate.write_text(
        "state\ttokens\tedges\tmarker\tcredit\taction\t"
        "outcome_index\ttarget\tdrop\tcost\ttag\n"
        "s0\troot\t\t\t999\tflip:1\t0\ts1\t0\t320\tn\n"
        "s1\tsink\t\t\t0\tterminal\t0\t-\t0\t0\t-\n"
    )
    assert verify_policy_semantics(
        certificate, singleton=9, block=12, scale=64
    ) == {
        "states": 2,
        "sinks": 1,
        "actions_verified": 1,
        "outcome_rows": 1,
    }


def test_independent_checker_accepts_retained_cap5_proof():
    from verify_record_cycle_proof import verify

    root = Path(__file__).resolve().parent.parent
    summary = verify(
        root / "data/reveal_certificates/lazy_9_12_5_cap5.tsv",
        root / "data/lazy_9_12_5_cap5_record_analysis.json",
        singleton=9,
        block=12,
        flip_cost=5,
        scale=64,
    )
    assert summary["proof_verified"] is True
    assert summary["ratio"] == "5/3"
    assert summary["minimum_slack"] == "0"
