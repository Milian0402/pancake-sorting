from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from compile_persistent_9_9i_spliced_graph import compile_splice
from verify_persistent_9_9i_spliced_graph import verify


DATA = ROOT / "data"


def test_splice_retains_open_complements_and_pins_next_blocker(
    tmp_path: Path,
) -> None:
    base = tmp_path / "repaired.tsv"
    exact = tmp_path / "exact.tsv"
    subprocess.run(
        [
            sys.executable,
            str(ROOT / "src" / "compile_repaired_root_case_ratio_graph.py"),
            "--graph-out",
            str(base),
            "--exact-subgraph-out",
            str(exact),
        ],
        cwd=ROOT,
        check=True,
        timeout=300,
    )

    spliced = tmp_path / "spliced.tsv"
    summary_path = tmp_path / "splice-summary.json"
    summary = compile_splice(base, spliced, summary_path, DATA)
    assert summary["base_edges"] == 18_280
    assert summary["double_return_modes"] == 286
    assert summary["fixed_modes"] == 279
    assert summary["observed_children"] == 191
    assert summary["fail_closed_open_edges"] == [
        "9-9i-nonfine-complement",
        "9-9i-unclassified-double-return-open",
    ]
    assert summary["complete_controller"] is False
    assert summary["record_claim"] is False

    report_path = tmp_path / "splice-verification.json"
    report = verify(base, spliced, summary_path, DATA)
    report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    blocker = report["explicit_blocker"]
    assert blocker["tag"] == "9-9i-nonfine-complement"
    assert blocker["source"] == blocker["target"]
    assert blocker["baseline_credit"] == 0
    assert blocker["exposure"] == 11
    assert blocker["baseline_credit_micro"] == 0
    assert blocker["exposure_micro"] == 704
    assert blocker["cycle_length"] == 1


def test_splice_analyzer_and_independent_ratio_verifier_agree(
    tmp_path: Path,
) -> None:
    base = tmp_path / "repaired.tsv"
    exact = tmp_path / "exact.tsv"
    subprocess.run(
        [
            sys.executable,
            str(ROOT / "src" / "compile_repaired_root_case_ratio_graph.py"),
            "--graph-out",
            str(base),
            "--exact-subgraph-out",
            str(exact),
        ],
        cwd=ROOT,
        check=True,
        timeout=300,
    )
    spliced = tmp_path / "spliced.tsv"
    summary = tmp_path / "summary.json"
    compile_splice(base, spliced, summary, DATA)

    ratio_report = tmp_path / "ratio-report.json"
    analyzer = subprocess.run(
        [
            sys.executable,
            str(ROOT / "src" / "verify_near_record_facet.py"),
            "--ratio-graph",
            str(spliced),
            "--json-out",
            str(ratio_report),
        ],
        cwd=ROOT,
        check=False,
        timeout=300,
    )
    assert analyzer.returncode == 2

    verifier = subprocess.run(
        [
            sys.executable,
            str(ROOT / "src" / "verify_near_record_ratio_proof.py"),
            str(spliced),
            str(ratio_report),
        ],
        cwd=ROOT,
        check=False,
        timeout=300,
    )
    assert verifier.returncode == 0
