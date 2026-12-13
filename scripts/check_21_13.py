"""Audit the proof interface, its declared trust assumptions and input bytes."""

import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = "finiteProof._native.native_decide.ax_1_1"
# The native evaluation assumption must be present in precisely these results.
THEOREMS = {
    "Pancake.Proof.pancake_sorting_13_8_tight": False,
    "Pancakes.sharperBound": False,
    "Pancakes.finiteProof": True,
    "Pancakes.pancake_sort": True,
    "Pancakes.below_thirteen_eighths": True,
    "Pancakes.beats_pr_cap": False,
    "Pancakes.matches_or_beats_pr_cap": False,
    "Pancakes.combined_bound": True,
    "Pancakes.solve_correct": True,
}


def audit():
    for line in (ROOT / "proof21/SHA256SUMS").read_text().splitlines():
        expected, name = line.split()
        with (ROOT / name).open("rb") as stream:
            actual = hashlib.file_digest(stream, "sha256").hexdigest()
        if actual != expected:
            raise ValueError(f"Unexpected digest for {name}")
    source = """import Combined
import Solver
open Pancakes

example {n : Nat} (p : List Nat) (hp : p.Perm (List.range n)) :
    ∃ cs : List Nat, cs.length ≤ (21*n+22)/13 ∧
      (∀ k ∈ cs, 2 ≤ k ∧ k ≤ n) ∧
      cs.foldl (fun xs k => (xs.take k).reverse ++ xs.drop k) p = List.range n :=
  pancake_sort p hp

example {n : Nat} (hn : 2 ≤ n) (p : List Nat) (hp : p.Perm (List.range n)) :
    ∃ cs : List Nat, cs.length ≤ min ((13*n+6)/8) ((21*n+22)/13) ∧
      (∀ k ∈ cs, 2 ≤ k ∧ k ≤ n) ∧
      cs.foldl (fun xs k => (xs.take k).reverse ++ xs.drop k) p = List.range n :=
  combined_bound hn p hp
"""
    source += "".join(f"#print axioms {name}\n" for name in THEOREMS)
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=ROOT,
        input=source,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    print(proc.stdout, end="")
    proc.check_returncode()
    for name, native in THEOREMS.items():
        pattern = rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]"
        match = re.search(pattern, proc.stdout)
        if not match:
            raise ValueError(f"Missing axiom report for {name}")
        used = {s.strip() for s in match[1].split(",")}
        expected_extra = {NATIVE} if native else set()
        if used - STANDARD != expected_extra:
            raise ValueError(f"Unexpected trust assumptions for {name}: {used}")


if __name__ == "__main__":
    audit()
