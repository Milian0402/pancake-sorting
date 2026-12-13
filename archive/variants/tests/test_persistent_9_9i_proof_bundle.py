from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]


def test_persistent_proof_bundle_reproduces_local_and_global_gates(
    tmp_path: Path,
) -> None:
    output = tmp_path / "bundle"
    subprocess.run(
        [
            sys.executable,
            str(ROOT / "src" / "run_persistent_9_9i_proof_bundle.py"),
            "--output-dir",
            str(output),
        ],
        cwd=ROOT,
        check=True,
        timeout=900,
    )
    manifest = json.loads((output / "manifest.json").read_text(encoding="utf-8"))
    assert manifest["bounded"] is True
    assert manifest["workers"] == 1
    assert manifest["native_search_launched"] is False
    assert manifest["certificate"]["regenerated_byte_for_byte"] is True
    assert manifest["certificate"]["universe"]["modes"] == 286
    assert manifest["certificate"]["universe"]["observed_children"] == 191
    assert manifest["certificate"]["universe"]["batch_minimum_net_micro"] == 4472
    assert manifest["controller_fragment"]["cycles"] == 470
    assert manifest["controller_fragment"]["minimum_target_credit_micro_at_100"] == 4472
    assert manifest["controller_fragment"]["open_ports"] == 3
    assert manifest["repaired_graph"] == {
        "full_edges": 18_280,
        "exact_edges": 274,
        "hidden_target_edges": 18_006,
        "exact_frontier_analyzer_returncode": 0,
        "full_graph_analyzer_returncode": 2,
        "full_graph_obstruction_independently_verified": True,
    }
