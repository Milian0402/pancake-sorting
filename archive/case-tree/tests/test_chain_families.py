from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from extract_chain_families import (  # noqa: E402
    Case,
    Token,
    build_manifest,
    canonical_signatures,
    load_cases,
)


def test_sound_frontier_compresses_to_five_graph_families():
    rows, summary = build_manifest(load_cases(ROOT / "data" / "sound_frontier_62.tsv"))
    assert len(rows) == 62
    assert summary["graph_families"] == 5
    assert sorted(summary["family_counts"].values()) == [4, 8, 12, 12, 26]
    assert summary["token_patterns"]["SSSSS"] == 12


def test_graph_family_is_invariant_under_endpoint_renaming():
    left = Case(
        "left",
        "",
        (Token(0, 0), None, Token(1, 2), None, Token(3, 3)),
        ((0, 1), (2, 3)),
    )
    right = Case(
        "right",
        "",
        (Token(8, 8), None, Token(4, 9), None, Token(6, 6)),
        ((4, 6), (8, 9)),
    )
    assert canonical_signatures(left)[:2] == canonical_signatures(right)[:2]
