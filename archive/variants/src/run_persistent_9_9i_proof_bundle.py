#!/usr/bin/env python3
"""Reproduce the persistent 9-9i proof fragment and surrounding graph gates.

The command is intentionally bounded.  It launches no native search, uses one
process at a time, regenerates the finite certificate byte-for-byte, runs both
verifiers, compiles the stateful fragment, and reproduces both the accepted
exact frontier and rejected full repaired graph.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from typing import Iterable


CERTIFICATE_FILES = (
    "persistent_9_9i_two_return_modes.tsv",
    "persistent_9_9i_two_return_fixed_paths.tsv",
    "persistent_9_9i_two_return_observed_cases.tsv",
    "persistent_9_9i_two_return_observed_paths.tsv",
    "persistent_9_9i_two_return_summary.json",
)
EXPECTED_FULL_GRAPH_EDGES = 18_280
EXPECTED_EXACT_GRAPH_EDGES = 274
EXPECTED_HIDDEN_TARGET_EDGES = 18_006


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def data_rows(path: Path) -> int:
    with path.open("rb") as handle:
        return max(0, sum(1 for _line in handle) - 1)


def run_command(
    command: list[str],
    *,
    cwd: Path,
    log_path: Path,
    allowed_returncodes: Iterable[int] = (0,),
    timeout: int = 900,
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
    elapsed = time.monotonic() - started
    log_path.write_text(process.stdout, encoding="utf-8")
    allowed = tuple(allowed_returncodes)
    if process.returncode not in allowed:
        raise RuntimeError(
            f"command returned {process.returncode}, expected {allowed}: "
            f"{' '.join(command)}\nsee {log_path}"
        )
    return {
        "command": command,
        "returncode": process.returncode,
        "allowed_returncodes": list(allowed),
        "seconds": elapsed,
        "log": log_path.name,
    }


def prepare_output(path: Path) -> None:
    if path.exists():
        shutil.rmtree(path)
    path.mkdir(parents=True)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=Path("persistent-9-9i-proof-bundle"),
    )
    args = parser.parse_args()

    root = Path(__file__).resolve().parents[1]
    data_dir = root / "data"
    output = args.output_dir.resolve()
    prepare_output(output)
    generated = output / "generated"
    logs = output / "logs"
    logs.mkdir()

    commands: list[dict[str, object]] = []
    python = sys.executable

    commands.append(
        run_command(
            [
                python,
                "src/build_persistent_9_9i_certificate.py",
                "--output-dir",
                str(generated),
            ],
            cwd=root,
            log_path=logs / "01-build-certificate.log",
        )
    )

    certificate_hashes: dict[str, str] = {}
    for name in CERTIFICATE_FILES:
        committed = data_dir / name
        rebuilt = generated / name
        if not committed.exists() or not rebuilt.exists():
            raise FileNotFoundError(name)
        committed_bytes = committed.read_bytes()
        rebuilt_bytes = rebuilt.read_bytes()
        if committed_bytes != rebuilt_bytes:
            raise AssertionError(f"regenerated certificate differs: {name}")
        certificate_hashes[name] = sha256(committed)

    commands.append(
        run_command(
            [python, "src/verify_persistent_9_9i_certificate.py"],
            cwd=root,
            log_path=logs / "02-constructor-verifier.log",
        )
    )

    universe_report = output / "persistent_9_9i_universe_report.json"
    commands.append(
        run_command(
            [
                python,
                "src/verify_persistent_9_9i_universe.py",
                "--json-out",
                str(universe_report),
            ],
            cwd=root,
            log_path=logs / "03-independent-universe.log",
        )
    )

    fragment = output / "persistent_9_9i_controller_fragment.json"
    commands.append(
        run_command(
            [
                python,
                "src/compile_persistent_9_9i_controller_fragment.py",
                "--output",
                str(fragment),
            ],
            cwd=root,
            log_path=logs / "04-compile-fragment.log",
        )
    )

    fragment_report = output / "persistent_9_9i_controller_report.json"
    commands.append(
        run_command(
            [
                python,
                "src/verify_persistent_9_9i_controller_fragment.py",
                str(fragment),
                "--json-out",
                str(fragment_report),
            ],
            cwd=root,
            log_path=logs / "05-independent-fragment.log",
        )
    )

    repaired_full = output / "repaired_root_case_graph.tsv"
    repaired_exact = output / "repaired_exact_frontier.tsv"
    commands.append(
        run_command(
            [
                python,
                "src/compile_repaired_root_case_ratio_graph.py",
                "--graph-out",
                str(repaired_full),
                "--exact-subgraph-out",
                str(repaired_exact),
            ],
            cwd=root,
            log_path=logs / "06-compile-repaired-graph.log",
        )
    )
    commands.append(
        run_command(
            [
                python,
                "src/verify_repaired_root_case_ratio_graph.py",
                str(repaired_full),
                str(repaired_exact),
            ],
            cwd=root,
            log_path=logs / "07-verify-repaired-graph.log",
        )
    )

    exact_report = output / "repaired_exact_frontier_report.json"
    commands.append(
        run_command(
            [
                python,
                "src/verify_near_record_facet.py",
                "--ratio-graph",
                str(repaired_exact),
                "--json-out",
                str(exact_report),
            ],
            cwd=root,
            log_path=logs / "08-analyze-exact-frontier.log",
        )
    )
    commands.append(
        run_command(
            [
                python,
                "src/verify_near_record_ratio_proof.py",
                str(repaired_exact),
                str(exact_report),
            ],
            cwd=root,
            log_path=logs / "09-independent-exact-ratio.log",
        )
    )

    full_report = output / "repaired_full_graph_report.json"
    commands.append(
        run_command(
            [
                python,
                "src/verify_near_record_facet.py",
                "--ratio-graph",
                str(repaired_full),
                "--json-out",
                str(full_report),
            ],
            cwd=root,
            log_path=logs / "10-analyze-full-graph.log",
            allowed_returncodes=(2,),
        )
    )
    commands.append(
        run_command(
            [
                python,
                "src/verify_near_record_ratio_proof.py",
                str(repaired_full),
                str(full_report),
            ],
            cwd=root,
            log_path=logs / "11-independent-full-obstruction.log",
        )
    )

    full_edges = data_rows(repaired_full)
    exact_edges = data_rows(repaired_exact)
    hidden_edges = full_edges - exact_edges
    if full_edges != EXPECTED_FULL_GRAPH_EDGES:
        raise AssertionError(
            f"full repaired graph changed: {full_edges} edges"
        )
    if exact_edges != EXPECTED_EXACT_GRAPH_EDGES:
        raise AssertionError(
            f"exact repaired frontier changed: {exact_edges} edges"
        )
    if hidden_edges != EXPECTED_HIDDEN_TARGET_EDGES:
        raise AssertionError(
            f"hidden-target edge count changed: {hidden_edges}"
        )

    universe = json.loads(universe_report.read_text(encoding="utf-8"))
    controller = json.loads(fragment_report.read_text(encoding="utf-8"))
    if universe["batch_minimum_net_micro"] != 4472:
        raise AssertionError("two-return batch margin changed")
    if controller["minimum_target_credit_micro_at_100"] != 4472:
        raise AssertionError("controller minimum credit changed")
    if controller["open_ports"] != 3:
        raise AssertionError("controller open frontier changed")

    manifest = {
        "schema": "persistent-9-9i-proof-bundle-v1",
        "bounded": True,
        "workers": 1,
        "native_search_launched": False,
        "python": sys.version,
        "certificate": {
            "files": certificate_hashes,
            "regenerated_byte_for_byte": True,
            "universe": universe,
        },
        "controller_fragment": controller,
        "repaired_graph": {
            "full_edges": full_edges,
            "exact_edges": exact_edges,
            "hidden_target_edges": hidden_edges,
            "exact_frontier_analyzer_returncode": 0,
            "full_graph_analyzer_returncode": 2,
            "full_graph_obstruction_independently_verified": True,
        },
        "commands": commands,
        "remaining_frontier": [
            "first 9-9i execution does not make the exact fine return",
            "second 9-9i execution does not make the exact fine return",
            "concrete arbitrary-stack realization and successor congruence of the 286-mode interface",
            "the other hidden P2 successor families",
            "global zero-flip termination and outer substitution",
        ],
    }
    (output / "manifest.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )

    print(
        f"certificate_modes={universe['modes']} "
        f"closed_two_return_cycles={controller['cycles']} "
        f"minimum_batch_credit_micro=4472 "
        f"exact_edges={exact_edges} full_edges={full_edges} "
        f"hidden_target_edges={hidden_edges} full_graph=obstructed"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
