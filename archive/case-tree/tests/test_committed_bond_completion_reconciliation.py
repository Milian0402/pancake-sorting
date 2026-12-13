from verify_committed_bond_completion_reconciliation import verify


def test_all_target_completions_preserve_committed_gain() -> None:
    report = verify()
    assert report["target_completions"] == 8
    assert report["committed_gain_min"] == 92
    assert report["committed_gain_max"] == 92
    assert report["maximal_run_gain_min"] == -2910
    assert report["maximal_run_gain_max"] == 92
    assert report["maximal_run_blockers"] == 3
    assert report["batch_margin"] == "559/8"
    assert report["batch_margin_micro"] == 4472


def test_displayed_witness_refutes_only_maximal_run_interface() -> None:
    report = verify()
    witness = report["displayed_counterexample"]
    assert witness["committed_gain"] == 92
    assert witness["maximal_run_gain"] == -2910
    assert witness["initial_uncommitted_present"] == [[2, 3], [7, 8]]
    assert witness["final_uncommitted_present"] == []
