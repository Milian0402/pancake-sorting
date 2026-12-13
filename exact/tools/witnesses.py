"""Split the large negative searches from Witnesses.lean into small kernel checks.

Each leaf checks a list of subproblems by reduction. At an internal node
Dual.grow requires equality with the complete frontier, including its order.
Changing to the inverse also needs a proof. Python chooses the split points
and produces source code. Lean checks the actual statements and their axioms.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".build"
# These are sizing hints, independent of the mathematical depth bound.
LEAF_NODES = 700
MODULE_NODES = 12_000


def children(p, slack):
    """Match the relaxed scan in SplitSearch, including a length-one cut."""
    top = p[0]
    for i, y in enumerate(p):
        z = p[i + 1] if i + 1 < len(p) else len(p)
        if slack == 0 and abs(top - z) != 1:
            continue
        left = slack + (abs(y - z) != 1) - 1 - (abs(top - z) != 1)
        if left >= 0:
            yield p[i::-1] + p[i + 1 :], left


@lru_cache(maxsize=2_400_000)
def size(p, slack):
    return 1 + sum(size(*child) for child in children(p, slack))


def inverse(p):
    q = bytearray(len(p))
    for i, x in enumerate(p):
        q[x] = i
    return bytes(q)


def literal(task):
    p, depth, slack = task
    return f"({list(p)}, {depth}, {slack})"


class Certificate:
    def __init__(self, n):
        self.n = n
        self.module = f"Lower{n}"
        self.joints = {}
        self.groups = {}

    def add_group(self, tasks, cost):
        key = tuple(tasks)
        i, _ = self.groups.setdefault(key, (len(self.groups), cost))
        return f"group{i}", f"(from_all leaf{i})"

    def split(self, task):
        if task not in self.joints:
            expr = self.proof(*task)
            self.joints[task] = (f"joint{len(self.joints)}", expr)
        return self.joints[task][0]

    def proof(self, p, depth, slack):
        total = size(p, slack)
        if total <= LEAF_NODES:
            _, term = self.add_group([(p, depth, slack)], total)
            return f"only {term}"

        q = inverse(p)
        # Reversing the path is helpful when it removes a large subtree.
        if size(q, slack) + 10 < total:
            sub = self.split((q, depth, slack))
            return f"via_inverse {sub}" + " (by decide +kernel)" * 3

        pieces = []
        batch = []
        cost = 0
        for row, left in children(p, slack):
            child = row, depth - 1, left
            weight = size(row, left)
            if batch and weight + cost > LEAF_NODES:
                pieces.append(self.add_group(batch, cost))
                batch, cost = [], 0
            if weight > LEAF_NODES:
                pieces.append((f"[{literal(child)}]", f"(alone {self.split(child)})"))
            else:
                batch.append(child)
                cost += weight
        if batch:
            pieces.append(self.add_group(batch, cost))

        tasks, proof = pieces.pop()
        for earlier, term in reversed(pieces):
            tasks = f"({earlier} ++ {tasks})"
            proof = f"(together {term} {proof})"
        return f"grow (kids := {tasks}) (by decide) (by decide +kernel) {proof}"

    def write(self, name, imports, declarations):
        namespace = f"ExactPancake.Limit.{self.module}"
        path = BUILD / f"{name}.lean"
        body = "\n\n".join(declarations)
        path.write_text(
            "".join(f"import {imp}\n" for imp in imports)
            + f"\nnamespace {namespace}\n"
            + "set_option maxHeartbeats 8000000\nset_option maxRecDepth 8192\n\n"
            + body
            + f"\n\nend {namespace}\n"
        )
        return name

    def sources(self, p, depth):
        n = self.n
        if sorted(p) != list(range(n)) or any(abs(x - y) == 1 for x, y in zip(p, p[1:] + bytes([n]))):
            raise ValueError(f"Expected a permutation with {n} gaps")
        root = p, depth, depth - n
        term = self.split(root)
        size.cache_clear()

        # Keep high-memory reductions in different Lean declarations. Balance
        # modules by estimated work so one worker doesn't get all long paths.
        total = sum(cost for _, cost in self.groups.values())
        count = (total + MODULE_NODES - 1) // MODULE_NODES
        loads = [0] * count
        batches = [[] for _ in loads]
        for tasks, (i, cost) in sorted(self.groups.items(), key=lambda item: -item[1][1]):
            slot = loads.index(min(loads))
            loads[slot] += cost
            rows = ",\n    ".join(map(literal, tasks))
            batches[slot].append(
                f"def group{i} : List Task :=\n  [{rows}]\n"
                f"theorem leaf{i} : all {n} group{i} = true := by decide +kernel"
            )
        parts = [
            self.write(f"{self.module}Part{i}", ["SplitSearch"], batch)
            for i, batch in enumerate(batches)
        ]
        steps = [
            f"theorem {name} : Bad {n} {literal(task)} :=\n  {expr}"
            for task, (name, expr) in self.joints.items()
        ]
        steps.append(f"theorem hard : Bad {n} {literal(root)} := {term}")
        self.write(self.module, ["Dual", *parts], steps)
        return parts


def compile_module(name):
    subprocess.run(
        ["lean", "-j1", "-o", f"{name}.olean", f"{name}.lean"], cwd=BUILD, check=True
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--size", type=int, help="Check just this generated lower bound")
    args = parser.parse_args()
    source = (ROOT / "Witnesses.lean").read_text()
    pairs = re.findall(r"^def stack(\d+) : Row := (\[.*\])$", source, re.M)
    stacks = {int(n): bytes(json.loads(row)) for n, row in pairs}
    if not stacks or (args.size is not None and args.size not in stacks):
        parser.error("Choose a stack declared in Witnesses.lean")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for n, p in stacks.items():
            if args.size is not None and args.size != n:
                continue
            word = re.search(rf"^def word{n} : Row := (\[.*\])$", source, re.M)
            depth = len(json.loads(word[1])) - 1
            cert = Certificate(n)
            parts = cert.sources(p, depth)
            print(f"n={n}, excluding lengths through {depth} in {len(parts)} modules", flush=True)
            for i, _ in enumerate(pool.map(compile_module, parts), 1):
                if i % 10 == 0:
                    print(f"  checked {i}/{len(parts)}", flush=True)
            compile_module(cert.module)
            print(f"  verified {cert.module}.hard", flush=True)


if __name__ == "__main__":
    main()
