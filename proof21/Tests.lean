import Solver
open Pancakes List

def addEverywhere (x : Nat) (p : Row) : List Row :=
  (range (p.length+1)).map fun i => p.take i ++ [x] ++ p.drop i

def orders : Nat → List Row
| 0 => [[]]
| n+1 => (orders n).flatMap (addEverywhere n)

def exercise (p : Row) : IO Nat := do
  unless p.mergeSort == range p.length do throw (IO.userError "Invalid test")
  let cs := Machine.candidate p
  unless verified p (cap p.length) cs do
    throw (IO.userError s!"Candidate failed on {p}. Got {cs}")
  return cs.length

def expectRejection (name : String) (prog : Program) (d pc : Nat) : IO Unit := do
  if accept 24 prog d pc then throw (IO.userError s!"Accepted {name}")
  IO.println s!"Rejected {name}"

def main : IO Unit := do
  let pr := readProgram certificate
  let pc := 48567674
  let (op,ids) := pr pc
  let first := ids.headD 0
  expectRejection "insufficient depth" pr 1 pc
  expectRejection "missing child" (fun _ => (op,ids.drop 1)) 34 pc
  expectRejection "unpaid empty word" (fun _ => (.pay [],[])) 34 pc
  expectRejection "join without a bond" (fun _ => (.pay [1],[])) 34 pc
  expectRejection "broken child" (fun i => if i == first then (.pay [],[]) else pr i) 34 pc
  expectRejection "cycle back to root" (fun i => if i == pc then (op,ids.map fun _ => pc) else pr i) 34 pc
  if !verified [2,0,1] (cap 3) (solveWith [2,0,1] [99]) then
    throw (IO.userError "Invalid checked fallback")
  let mut total := 0
  for n in range 10 do
    let mut worst := 0
    let ps := orders n
    for p in ps do
      let k ← exercise p
      worst := max k worst
    total := total+ps.length
    IO.println s!"n={n}  inputs={ps.length}  max={worst}  cap={cap n}"
  IO.println s!"Exhaustive count including the empty stack {total}"
  let cases ← IO.FS.lines "proof21/challenge.txt"
  for line in cases do
    let some p := (line.splitOn " ").mapM String.toNat? | throw (IO.userError "Bad challenge")
    let _ ← exercise p
  unless cases.size == 44 do throw (IO.userError "Missing challenge case")
  IO.println "Passed all 44 challenge representatives under the 21/13 cap"
  let mut seed := 674264
  for n in [10,17,50,85,86,100,176,177,189,190,193,218,500,1000] do
    let mut high := 0
    for _ in range 12 do
      let mut a := (range n).toArray
      for i in [1:n] do
        seed := (1664525*seed+1013904223)%4294967296
        let j := seed%(i+1)
        a := a.swapIfInBounds i j
      high := max high (← exercise a.toList)
    IO.println s!"n={n}  inputs=12  max={high}  cap={cap n}"
  IO.println "All traversal and replay tests passed"
