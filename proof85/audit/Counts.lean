import Direct.Assemble

/-!
Count shared children once for every path reaching them. C++ expands the
raw text recursively without memoization. Here we use the packed program
and the postorder of the Lean proof obligations. This diagnostic is not
a premise of any theorem.
-/

open Pancakes Pancakes.Direct Pancakes.Direct.Kernel

structure Counts where
  visits : Nat := 1
  leaves : Nat := 0
  depth : Nat := 1

def expanded : Option Counts := do
  let tasks := collectJobs
  let mut totals : Array Counts := #[]
  for (s, pc) in tasks.jobs do
    let (op, ids) := read pc
    let kids ← next s op
    guard (kids.length == ids.length)
    let mut total : Counts := {}
    for u in kids, i in ids do
      guard (i < pc)
      let child ← if branch (read i).1 then do
          let j ← tasks.idx[(u,i)]?
          totals[j]?
        else pure ({ leaves := 1 } : Counts)
      total := { visits := total.visits + child.visits,
                 leaves := total.leaves + child.leaves,
                 depth := max total.depth (child.depth + 1) }
    totals := totals.push total
  let rootIndex ← tasks.idx[atRoot]?
  totals[rootIndex]?

def main : IO Unit := do
  let some t := expanded | throw (IO.userError "Inconsistent traversal graph")
  IO.println s!"visits={t.visits} leaves={t.leaves} depth={t.depth}"
