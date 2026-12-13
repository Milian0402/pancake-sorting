import gzip
from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from compile_anchored_terminal_policies import (
    SPECS,
    compile_policy,
    read_rows,
    write_rows,
)
from verify_anchored_terminal_repairs import (
    POLICIES,
    archive_physical_case,
    canonical_marked,
    derive_observation,
    edge,
    marked_key,
    policy_content_sha256,
    verify,
    verify_policy,
)
from verify_published_certificate import parse_certificate, read_certificate


def test_recurrent_terminal_repairs_contract_before_root_reset() -> None:
    report = verify(
        Path("data/published_18_11_certificate.txt.gz"),
        Path("data"),
    )
    assert report["status"] == "verified-local-no-repeat-contract-open"
    assert report["anchor_close_terminal_sink_used"] is False
    assert report["anchor_close_root_resets"]
    assert report["maximum_anchor_close_continuation_deficit"] == 905
    assert report["requires_no_repeat_contract"]
    assert report["no_repeat_proved_locally"] is False
    assert report["record_theorem_use_permitted"] is False
    for policy in report["policies"]:
        assert policy["anchor_close_predecessors"] == 69
        assert policy["physical_contraction_witnesses"] == 69
        assert policy["closure_class_counts"] == {
            "forest": 56,
            "spanning-cycle": 9,
            "proper-visible-subcycle-infeasible": 4,
        }
        assert policy["maximum_continuation_flips"] == 3
        assert policy["maximum_continuation_deficit"] == 905
        assert policy["strict_component_descent"]
        assert policy["opaque_gaps_preserved"]
        assert policy["anchor_close_physical_sinks"] == 0
        assert policy["no_repeat_proved_locally"] is False


def test_reaching_the_retained_anchor_is_not_a_physical_terminal_outcome() -> None:
    source = canonical_marked(
        ((0, 0), None, (1, 2), None, (3, 4), None),
        (edge(0, 2),),
        False,
        cursor=2,
        anchor=0,
        phase=1,
    )
    outcomes = derive_observation(source, 1)
    assert all(not child.base.cycle for child, _drop in outcomes.values())


def test_exact_review_states_use_a_physical_contraction_not_a_sink() -> None:
    report = verify(
        Path("data/published_18_11_certificate.txt.gz"),
        Path("data"),
    )
    expected = {"8-8c-a": "s4989", "8-8c-n": "s4976"}
    for policy in report["policies"]:
        witnesses = {
            witness["state"]: witness
            for witness in policy["anchor_close_witnesses"]
        }
        witness = witnesses[expected[policy["leaf"]]]
        assert witness["cuts"] == [2]
        assert witness["flips"] == 1
        assert witness["before_components"] == 3
        assert witness["after_components"] == 2
        assert witness["gain"] == 103
        assert witness["deficit"] == 0
        assert witness["opaque_gaps"] == 3


def test_all_eight_three_flip_contractions_are_retained_witnesses() -> None:
    report = verify(
        Path("data/published_18_11_certificate.txt.gz"),
        Path("data"),
    )
    assert {
        policy["leaf"]: policy["three_flip_states"]
        for policy in report["policies"]
    } == {
        "8-8c-a": ["s9422", "s9428", "s9434", "s9437"],
        "8-8c-n": ["s9085", "s9091", "s9097", "s9100"],
    }
    for policy in report["policies"]:
        witnesses = {
            witness["state"]: witness
            for witness in policy["anchor_close_witnesses"]
        }
        for state in policy["three_flip_states"]:
            witness = witnesses[state]
            assert len(witness["cuts"]) == 3
            assert witness["after_components"] == witness["before_components"] - 1
            assert witness["deficit"] == 905


def test_compiled_terminal_policies_reproduce_committed_contents(tmp_path: Path) -> None:
    data = Path("data")
    archive = {
        case.name: case
        for case in parse_certificate(
            read_certificate(data / "published_18_11_certificate.txt.gz").decode(
                "ascii"
            )
        )
    }
    policy_hashes = {spec.leaf: spec.content_sha256 for spec in POLICIES}
    for leaf, raw_name, compiled_name in SPECS:
        physical_root = archive_physical_case(archive[leaf].states[0])
        rows, _summary = compile_policy(
            read_rows(data / raw_name), marked_key(physical_root)
        )
        regenerated = tmp_path / compiled_name
        write_rows(regenerated, rows)
        assert policy_content_sha256(regenerated) == policy_hashes[leaf]
        with gzip.open(regenerated, "rb") as actual:
            with gzip.open(data / compiled_name, "rb") as expected:
                assert actual.read() == expected.read()


def test_missing_anchor_closure_is_rejected(tmp_path: Path) -> None:
    data = Path("data")
    case = next(
        case
        for case in parse_certificate(
            read_certificate(data / "published_18_11_certificate.txt.gz").decode(
                "ascii"
            )
        )
        if case.name == "8-8c-a"
    )
    rows = read_rows(data / "anchored_terminal_8_8c_a_closed.tsv.gz")
    removed = next(index for index, row in enumerate(rows) if row["tag"] == "anchor-close")
    del rows[removed]
    mutated = tmp_path / "missing-anchor-close.tsv.gz"
    write_rows(mutated, rows)
    root = archive_physical_case(case.states[0])
    with pytest.raises(AssertionError):
        verify_policy(mutated, root, "8-8c-a")
