#!/usr/bin/env python3
"""Fan the reveal-game sweep out over Modal.

Each attempt is one single-core run of the compiled core on one weight
vector, cap, seed, and budget. The container image compiles reveal_core.cpp
from this repository at build time; seeds ship with each call as bytes.
Nothing returned is trusted: every feasible certificate is written locally
and must be replayed through verify_reveal_game.py before it is believed.

Usage:
  uvx modal run src/modal_sweep.py --wave wave.json
where wave.json is a list of objects:
  {"singleton": 5, "block": 6, "flip_cost": 3, "cap": 6,
   "credit_flips": 64, "budget": 50000000, "batch": 16384,
   "seed": "data/reveal_certificates/lazy_9_12_5_cap5.tsv"}   # or null

Results land in data/modal_wave_results.jsonl and
data/reveal_certificates/modal_<a>_<b>_<c>_cap<cap>.tsv.
"""

from __future__ import annotations

import json
from pathlib import Path

import modal

REPO = Path(__file__).resolve().parent.parent

image = (
    modal.Image.debian_slim()
    .apt_install("g++")
    .add_local_file(
        str(REPO / "src" / "reveal_core.cpp"), "/root/reveal_core.cpp", copy=True
    )
    .run_commands(
        "g++ -std=c++20 -O3 -DNDEBUG -o /usr/local/bin/reveal_core "
        "/root/reveal_core.cpp"
    )
)

app = modal.App("pancake-reveal-sweep", image=image)


@app.function(cpu=1.0, memory=20480, timeout=6 * 3600, retries=0)
def attempt(config: dict, seed_bytes: bytes | None) -> dict:
    import subprocess
    import tempfile

    with tempfile.TemporaryDirectory() as work:
        seed_path = "-"
        if seed_bytes:
            seed_path = f"{work}/seed.tsv"
            Path(seed_path).write_bytes(seed_bytes)
        certificate_path = f"{work}/certificate.tsv"
        command = [
            "/usr/local/bin/reveal_core",
            "lazy",
            str(config["singleton"]),
            str(config["block"]),
            str(config["flip_cost"]),
            str(config["cap"]),
            str(config.get("credit_flips", 64)),
            str(config["budget"]),
            str(config.get("batch", 16384)),
            seed_path,
            certificate_path,
        ]
        if config.get("clean"):
            command.append("clean")
        run = subprocess.run(command, capture_output=True, text=True)
        result = {"config": config, "returncode": run.returncode}
        try:
            result["summary"] = json.loads(run.stdout.strip().splitlines()[-1])
        except Exception:
            result["summary"] = {"raw": run.stdout[-2000:], "err": run.stderr[-500:]}
        if Path(certificate_path).exists():
            result["certificate"] = Path(certificate_path).read_text()
        return result


@app.local_entrypoint()
def main(wave: str) -> None:
    configs = json.loads(Path(wave).read_text())
    calls = []
    for config in configs:
        seed_bytes = None
        seed = config.get("seed")
        if seed:
            seed_bytes = Path(seed).read_bytes()
        calls.append((config, seed_bytes))

    results_path = REPO / "data" / "modal_wave_results.jsonl"
    feasible = 0
    with results_path.open("a") as log:
        for result in attempt.starmap(calls, return_exceptions=True):
            if isinstance(result, Exception):
                log.write(json.dumps({"error": repr(result)}) + "\n")
                log.flush()
                continue
            certificate = result.pop("certificate", None)
            log.write(json.dumps(result, sort_keys=True) + "\n")
            log.flush()
            summary = result.get("summary", {})
            if certificate and summary.get("verdict") == "feasible":
                feasible += 1
                config = result["config"]
                name = (
                    f"modal_{config['singleton']}_{config['block']}_"
                    f"{config['flip_cost']}_cap{config['cap']}.tsv"
                )
                (REPO / "data" / "reveal_certificates" / name).write_text(certificate)
                print(f"FEASIBLE: {name}")
            else:
                print(
                    f"{summary.get('verdict', '?')}: "
                    f"{result['config']['singleton']}/{result['config']['flip_cost']} "
                    f"B={result['config']['block']} cap{result['config']['cap']}"
                )
    print(f"wave complete, feasible={feasible}, results in {results_path}")
