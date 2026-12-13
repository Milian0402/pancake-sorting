from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from verify_published_certificate import (
    CertificateError,
    classify_transition,
    object_counts,
    parse_certificate,
    verify_case,
    verify_file,
)

ROOT = Path(__file__).resolve().parents[1]


def test_four_published_transition_forms():
    assert classify_transition("D _|C _", "_ D~C _") == "singleton_singleton"
    assert classify_transition("C _|D~ _", "_ C~ _") == "singleton_block"
    assert classify_transition("B~ _ I|A~ _", "I _ ~ _") == "block_block"
    assert classify_transition("B S _|T _", "_ S B T _") == "flip_only"


def test_non_neighbor_contraction_is_rejected():
    with pytest.raises(CertificateError, match="non-neighbors"):
        classify_transition("A _|C _", "_ A~C _")


def test_small_certificate_parses_and_pays():
    cases = parse_certificate(
        "(example)\n"
        "D _|C _\n"
        "_ D~C _\n"
        "b: 1 s: -2 f: 1 score: -1/11\n"
    )
    assert len(cases) == 1
    edits, score = verify_case(cases[0])
    assert edits == {"singleton_singleton": 1}
    assert score == -1


def test_object_accounting_distinguishes_blocks_and_singletons():
    assert object_counts("B S _ H _ ~A I _ ~C _ T") == (5, 2, 0)
    assert object_counts("K~L _ M N _ ~J _ ~T*U _") == (2, 3, 1)


def test_installed_archived_certificate_replays_completely():
    report = verify_file(ROOT / "data" / "published_18_11_certificate.txt.gz")
    assert report["cases"] == 2_296
    assert report["transitions"] == 15_915
    assert report["maximum_macro_flips"] == 12
    assert report["zero_slack_cases"] == 558
    assert report["strict_surplus_cases"] == 1_738
    assert report["all_score_numerators_nonpositive"] is True
    assert report["leaf_macros_verified"] is True
    assert report["case_tree_coverage_verified"] is False


def test_invalid_gzip_is_rejected(tmp_path):
    archive = tmp_path / "certificate.txt.gz"
    archive.write_bytes(b"not a gzip stream")
    with pytest.raises(CertificateError, match="invalid gzip archive"):
        verify_file(archive)
