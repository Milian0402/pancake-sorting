#!/usr/bin/env python3
"""Check runtime prerequisites without silently skipping proof obligations."""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path
import shutil
import subprocess
import sys


def command_version(name: str) -> str | None:
    path = shutil.which(name)
    if path is None:
        return None
    completed = subprocess.run(
        [path, "--version"],
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    first = completed.stdout.strip().splitlines()
    return first[0] if completed.returncode == 0 and first else "unreadable"


def build_report(root: Path) -> dict[str, object]:
    toolchain_file = root / "lean-toolchain"
    pinned = toolchain_file.read_text(encoding="utf-8").strip()
    lean = command_version("lean")
    expected_lean_version = pinned.rsplit(":", 1)[-1].lstrip("v")
    lean_version = re.search(r"\bversion ([^,\s)]+)", lean) if lean else None
    lean_matches_pin = lean_version is not None and lean_version.group(1) == expected_lean_version
    return {
        "schema": "pancake-environment-v1",
        "python": sys.version.split()[0],
        "python_supported": sys.version_info >= (3, 11),
        "lean_toolchain": pinned,
        "lean": lean,
        "lean_available": lean is not None,
        "lean_matches_pin": lean_matches_pin,
        "pytest_available": shutil.which("pytest") is not None,
        "formal_ready": lean_matches_pin and sys.version_info >= (3, 11),
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--require-formal", action="store_true")
    args = parser.parse_args()
    report = build_report(args.root.resolve())
    print(json.dumps(report, indent=2, sort_keys=True))
    if args.require_formal and not report["formal_ready"]:
        print(
            "formal verification requires the toolchain pinned in lean-toolchain",
            file=sys.stderr,
        )
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
