from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from analyze_compound_graph import analyze  # noqa: E402


def edge(source, target, weight):
    return {
        "transition_id": f"{source}_{target}",
        "source": source,
        "target": target,
        "weight": weight,
        "macro": "1",
        "evidence": "hash",
    }


def test_negative_trapped_policy_is_reported_for_supplied_corpus():
    hard = {"A", "B", "C"}
    edges = [
        edge("A", "B", -1),
        edge("B", "A", -2),
        edge("C", "RESET", -3),
    ]
    report = analyze(hard, {}, edges)
    assert report["states_reaching_paying_leaf"] == 1
    assert report["trapped_states"] == ["A", "B"]
    assert report["bounded_policy_no_go_for_supplied_corpus"] is True
    assert report["trapped_scc_sizes"] == [2]
