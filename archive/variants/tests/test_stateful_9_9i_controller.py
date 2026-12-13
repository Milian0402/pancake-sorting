from __future__ import annotations

import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def test_stateful_two_return_controller(tmp_path: Path) -> None:
    controller = tmp_path / "stateful_9_9i_controller.json"
    compiled = subprocess.run(
        [
            sys.executable,
            str(ROOT / "src" / "compile_stateful_9_9i_controller.py"),
            "--output",
            str(controller),
        ],
        cwd=ROOT,
        check=False,
        capture_output=True,
        text=True,
    )
    assert compiled.returncode == 0, compiled.stderr
    assert "states=479 edges=947 branches=470" in compiled.stdout
    assert "minimum_margin_micro=92" in compiled.stdout
    assert "maximum_total_flips=20" in compiled.stdout

    verified = subprocess.run(
        [
            sys.executable,
            str(ROOT / "src" / "verify_stateful_9_9i_controller.py"),
            str(controller),
        ],
        cwd=ROOT,
        check=False,
        capture_output=True,
        text=True,
    )
    assert verified.returncode == 0, verified.stderr
    assert "states=479 edges=947 branches=470" in verified.stdout
    assert "minimum_margin_micro=92" in verified.stdout
    assert "maximum_total_flips=20" in verified.stdout
    assert "rank_height=3" in verified.stdout
