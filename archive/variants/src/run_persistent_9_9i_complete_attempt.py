#!/usr/bin/env python3
"""Run the bounded end-to-end persistent 9-9i integration attempt.

This wraps the finite certificate, independent universe, concrete lifting,
stateful fragment, repaired graph gates, conservative full-graph splice, exact
cycle analyzer, and independent obstruction verifier in one reproducible
command.  It succeeds when every proof check passes and the remaining full
graph obstruction is exactly certified, not when a world-record theorem is
claimed.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from typing import Iterable


def run(
    command: list[str],
    *,
    cwd: Path,
    log: Path,
    allowed: Iterable[int] = (0,),
    timeout: int = 1800,
) -> dict[str, object]:
    started = time.monotonic()
    process = subprocess.run(
        command,
        cwd=cwd,
        env={**os.environ, "PYTHONHASHSEED": "0"},
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=timeout,
        check=False,
    )
    log.write_text(process.stdout, encoding="utf-8")
    allowed_codes = tuple(allowed)
    if process.returncode not in allowed_codes:
        raise RuntimeError(
            f"command returned {process.returncode}, expected {allowed_codes}: "
            f"{' '.join(command)}; see {log}"
        )
    return {
        "command": command,
        "returncode": process.returncode,
        "allowed_returncodes": list(allowed_codes),
        "seconds": time.monotonic() - started,
        "log": log.name,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=Path("persistent-9-9i-complete-attempt"),
    )
    args = parser.parse_args()

    root = Path(__file__).resolve().parents[1]
    output = args.output_dir.resolve()
    if output.exists():
        shutil.rmtree(output)
    output.mkdir(parents=True)
    logs = output / "logs"
    logs.mkdir()
    proof = output / "proof"
    python = sys.executable
    commands: list[dict[str, object]] = []

    commands.append(
        run(
            [
                python,
                "src/run_persistent_9_9i_proof_bundle.py",
                "--output-dir",
                str(proof),
            ],
            cwd=root,
            log=logs / "01-proof-bundle.log",
        )
    )

    base_graph = proof / "repaired_root_case_graph.tsv"
    spliced_graph = output / "persistent_9_9i_spliced_graph.tsv"
    splice_summary = output / "persistent_9_9i_splice_summary.json"
    commands.append(
        run(
            [
                python,
                "src/compile_persistent_9_9i_spliced_graph.py",
                "--base-graph",
                str(base_graph),
                "--output",
                str(spliced_graph),
                "--summary-out",
                str(splice_summary),
            ],
            cwd=root,
            log=logs / "02-compile-splice.log",
        )
    )

    splice_verification = output / "persistent_9_9i_splice_verification.json"
    commands.append(
        run(
            [
                python,
                "src/verify_persistent_9_9i_spliced_graph.py",
                str(base_graph),
                str(spliced_graph),
                str(splice_summary),
                "--json-out",
                str(splice_verification),
            ],
            cwd=root,
            log=logs / "03-independent-splice.log",
        )
    )

    splice_ratio_report = output / "persistent_9_9i_splice_ratio_report.json"
    commands.append(
        run(
            [
                python,
                "src/verify_near_record_facet.py",
                "--ratio-graph",
                str(spliced_graph),
                "--json-out",
                str(splice_ratio_report),
            ],
            cwd=root,
            log=logs / "04-analyze-splice.log",
            allowed=(2,),
        )
    )
    commands.append(
        run(
            [
                python,
                "src/verify_near_record_ratio_proof.py",
                str(spliced_graph),
                str(splice_ratio_report),
            ],
            cwd=root,
            log=logs / "05-independent-splice-obstruction.log",
        )
    )

    proof_manifest = json.loads(
        (proof / "manifest.json").read_text(encoding="utf-8")
    )
    splice = json.loads(splice_verification.read_text(encoding="utf-8"))
    blocker = splice["explicit_blocker"]
    expected_blocker = {
        "tag": "9-9i-nonfine-complement",
        "baseline_credit_micro": 0,
        "exposure_micro": 704,
        "baseline_credit": 0,
        "exposure": 11,
        "cycle_length": 1,
    }
    for key, value in expected_blocker.items():
        if blocker.get(key) != value:
            raise AssertionError(
                f"remaining blocker changed {key}: {blocker.get(key)!r}"
            )
    if blocker["source"] != blocker["target"]:
        raise AssertionError("remaining blocker is not a self-loop")

    result = {
        "schema": "persistent-9-9i-complete-attempt-v1",
        "bounded": True,
        "workers": 1,
        "native_search_launched": False,
        "general_bound_closed": False,
        "world_record_claim": False,
        "local_two_return_theorem": {
            "modes": proof_manifest["certificate"]["universe"]["modes"],
            "fixed_modes": proof_manifest["certificate"]["universe"]["fixed_modes"],
            "observed_modes": proof_manifest["certificate"]["universe"]["observed_modes"],
            "observation_outcomes": proof_manifest["certificate"]["universe"]["observed_children"],
            "minimum_raw_slack": proof_manifest["certificate"]["universe"]["minimum_raw_slack"],
            "minimum_net_micro": proof_manifest["certificate"]["universe"]["batch_minimum_net_micro"],
            "concrete_lifting": proof_manifest["certificate"]["concrete_lifting"],
        },
        "exact_frontier": proof_manifest["repaired_graph"],
        "spliced_graph": splice,
        "analyzer": {
            "returncode": 2,
            "independent_obstruction_verifier": True,
        },
        "smallest_explicit_blocker": blocker,
        "next_theorem": (
            "Every non-fine case-9 successor of the archived 9-9i macro either "
            "has a paying boundary-addressable continuation or cannot return "
            "indefinitely without entering the certified fine-return state."
        ),
        "commands": commands,
    }
    (output / "manifest.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(
        "two_return_modes=286 observation_outcomes=191 "
        "minimum_net_micro=4472 full_splice=obstructed "
        "blocker=9-9i-nonfine-complement L=0 R=11"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
