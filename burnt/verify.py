"""Build both burnt pancake proofs, audit their axioms and replay from scratch."""

import os
import re
import subprocess
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "lean"


def dependencies():
    """Each local module imports one dependency per line."""
    graph = {}
    for path in sorted(SOURCE.rglob("*.lean")):
        name = ".".join(path.relative_to(SOURCE).with_suffix("").parts)
        imports = re.findall(r"^import (\S+)", path.read_text(encoding="utf-8"), re.M)
        graph[name] = set(imports) - {"Std"}

    needed = {"Burnt"}
    for name in reversed(list(TopologicalSorter(graph).static_order())):
        if name in needed:
            needed.update(graph[name])
    if needed != set(graph):
        raise ValueError(f"Check the Burnt import graph: {sorted(needed ^ set(graph))}")
    return graph


def verify(build):
    graph = dependencies()
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1")
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = subprocess.check_output(["lean", "--version"], cwd=SOURCE, text=True)
    if not version.startswith(f"Lean (version {pin},"):
        raise SystemExit(f"Expected Lean {pin}, found {version.strip()}")
    print(version.strip(), flush=True)
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=SOURCE, text=True)
    checker = Path(prefix.strip()) / "bin" / "leanchecker"

    def run(*args):
        subprocess.run(args, cwd=SOURCE, env=env, check=True)

    def compile_module(name):
        path = Path(*name.split("."))
        output = build / path.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        run("lean", "-DwarningAsError=true", "-o", output, path.with_suffix(".lean"))

    order = TopologicalSorter(graph)
    order.prepare()
    pending = {}
    count = 0
    with ThreadPoolExecutor(max_workers=int(os.environ.get("JOBS", "2"))) as pool:
        while order.is_active():
            for name in order.get_ready():
                pending[pool.submit(compile_module, name)] = name
            finished, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in finished:
                future.result()
                name = pending.pop(future)
                order.done(name)
                count += 1
                print(f"[{count}/{len(graph)}] {name}", flush=True)

    run("lean", "-DwarningAsError=true", ROOT / "Audit.lean")
    run(checker, "--fresh", "--verbose", "Burnt")
    print(f"Verified all {count} modules.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="burnt-") as tmp:
        verify(Path(tmp))
