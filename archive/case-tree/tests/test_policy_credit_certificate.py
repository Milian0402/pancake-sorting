from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from solve_policy_credit_certificate import Outcome, policy_digest, synthesize  # noqa: E402
from verify_policy_credit_certificate import verify  # noqa: E402


def outcome(source, action, target, weight, transition_id):
    return Outcome(source, action, target, weight, transition_id, action, "replay")


def test_solver_selects_action_whose_all_outcomes_admit_credits(tmp_path):
    nodes = {"A": "open", "B": "open", "T": "terminal"}
    outcomes = [
        outcome("A", "bad", "A", -1, "bad_loop"),
        outcome("A", "good", "B", -1, "good_hidden_1"),
        outcome("A", "good", "T", 2, "good_hidden_2"),
        outcome("B", "finish", "T", 2, "finish"),
    ]
    policy, credits, _ = synthesize(nodes, outcomes)
    assert policy == {"A": "good", "B": "finish"}
    assert credits is not None

    digest = policy_digest(nodes, outcomes, policy)
    nodes_path = tmp_path / "nodes.tsv"
    nodes_path.write_text("node\tstatus\nA\topen\nB\topen\nT\tterminal\n")
    outcomes_path = tmp_path / "outcomes.tsv"
    outcomes_path.write_text(
        "transition_id\tsource\taction\ttarget\tweight\tmacro\tevidence\n"
        "bad_loop\tA\tbad\tA\t-1\tbad\treplay\n"
        "good_hidden_1\tA\tgood\tB\t-1\tgood\treplay\n"
        "good_hidden_2\tA\tgood\tT\t2\tgood\treplay\n"
        "finish\tB\tfinish\tT\t2\tfinish\treplay\n"
    )
    policy_path = tmp_path / "policy.tsv"
    policy_path.write_text(
        "source\taction\tpolicy_sha256\n"
        f"A\tgood\t{digest}\nB\tfinish\t{digest}\n"
    )
    credits_path = tmp_path / "credits.tsv"
    credits_path.write_text(
        "node\tcredit\tpolicy_sha256\n"
        + "".join(f"{node}\t{credits[node]}\t{digest}\n" for node in sorted(credits))
    )
    result = verify(
        nodes_path,
        outcomes_path,
        policy_path,
        credits_path,
        require_evidence=True,
    )
    assert result["minimum_slack"] == 0


def test_solver_rejects_when_every_action_has_negative_cycle():
    nodes = {"A": "open"}
    policy, credits, attempted = synthesize(
        nodes, [outcome("A", "only", "A", -1, "negative_loop")]
    )
    assert policy is None
    assert credits is None
    assert attempted == 0  # pruned before a complete policy is counted
