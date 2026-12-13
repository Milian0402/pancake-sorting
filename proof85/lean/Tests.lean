import Direct.FastReplay
import Direct.SplitStride
open Pancakes.Direct
open Pancakes List

def addEverywhere (x : Nat) (p : Row) : List Row :=
  (range (p.length+1)).map fun i => p.take i ++ [x] ++ p.drop i

def orders : Nat → List Row
| 0 => [[]]
| n+1 => (orders n).flatMap (addEverywhere n)

def exercise (p : Row) : IO Nat := do
  unless p.mergeSort == range p.length do throw (IO.userError "Invalid test")
  let some cs := run p | throw (IO.userError "Rejected valid permutation")
  unless cs.length ≤ cap p.length && cs.all (fun k => decide (2 ≤ k ∧ k ≤ p.length)) &&
    play p cs == range p.length do
    throw (IO.userError s!"Candidate failed on {p}. Got {cs}")
  return cs.length

def expectRejection (name : String) (prog : Program) (d pc : Nat) : IO Unit := do
  if admissible prog d pc then throw (IO.userError s!"Accepted {name}")
  IO.println s!"Rejected {name}"

def exerciseHybrid (p : Row) (alts : List Row) (expected : Nat) : IO Unit := do
  let some cs := answer p alts | throw (IO.userError "Failed to return an answer")
  unless cs.length == expected && cs.length ≤ cap p.length &&
    cs.all (fun k => decide (2 ≤ k ∧ k ≤ p.length)) && play p cs == range p.length do
    throw (IO.userError s!"Hybrid regression on {p}. Got {cs}, expected length {expected}.")

def testHints : IO Unit := do
  let bad := [[0],[1],[2,2],[999,999],[9999999999999999999999999999]]
  for p in [[0,0],[1],[2,1],[9,9,9]] do
    if (answer p bad).isSome then throw (IO.userError "Accepted invalid input")
  exerciseHybrid [] bad 0
  exerciseHybrid (range 500) bad 0
  exerciseHybrid ([0,1,3,4,2] ++ Stride.suffix 5 195) bad 4
  exerciseHybrid (range 15).reverse (bad ++ [[15,15,15],[15]]) 1
  exerciseHybrid (play (range 20) [7,20]) ([[20,7],[20,7,2,2]] ++ bad) 2
  for t in [0,1,2,7,16,48,100] do
    let h := Stride.half t
    for d in [h+1,h-1] do
      for m in [0,5,50] do
        exerciseHybrid (Stride.stride (2*h) d ++ Stride.suffix (2*h) m) bad (2*h+1)
  IO.println "Passed checked proposals and both special families"


def testFastReplay : IO Unit := do
  for n in [0,1,2,9,24,127,128,129,255,256,1000,4096] do
    let row := range n
    let cuts := (range 160).map fun i => (i*7919+71) % (n+3)
    let t := FastReplay.load .start 0 row
    let u := FastReplay.walk t cuts
    let expected := play row cuts
    unless u.values == expected && FastReplay.replay row cuts == expected do
      throw (IO.userError s!"Replay mismatch at {n}")
    let legal := cuts.filter (fun k => decide (2 ≤ k ∧ k ≤ n))
    let p := play row legal
    let proposals := [[0],[1],[n+1],legal.reverse,[n,n] ++ legal.reverse]
    for q in [p,n :: p] do
      unless FastReplay.fastAnswer q proposals == answer q proposals do
        throw (IO.userError s!"Selector mismatch at {n}")
  let skew := (range 128).foldr (fun x t => FastReplay.fork 0 .empty x t)
    FastReplay.Tree.empty
  unless (FastReplay.step skew 127).isNone do
    throw (IO.userError "The depth guard did not trigger")
  let ops : Row := [127,2,128,26]
  unless FastReplay.collect (FastReplay.walk skew ops) false [] == play skew.values ops do
    throw (IO.userError "Replay diverged after hitting the depth guard")
  IO.println "Passed tree replay, selector equivalence and depth guard checks"

def testSplitStride : IO Unit := do
  for n in [260,264,508,512,516,520,1000,4096] do
    for up in [false,true] do
      for s in [0,1,n/2,n-1] do
        let p := SplitStride.affine n (SplitStride.step (n/2) up) s
        let cs := SplitStride.plan (n/2) s up
        unless cs.length ≤ cap n && cs.all (fun k => decide (2 ≤ k ∧ k ≤ n)) &&
            FastReplay.replay p cs == range n do
          throw (IO.userError s!"Split stride failed at {n}, shift {s}")
  let exact := Stride.plusCuts 1022
  let split := SplitStride.plan 2048 0 true
  unless exact.length == 4097 && SplitStride.work exact == 5242880 &&
      split.length == 4247 && SplitStride.work split == 372736 do
    throw (IO.userError "Unexpected half-stride movement")
  IO.println "Passed split stride and physical exchange counts"

def main : IO Unit := do
  testFastReplay
  testSplitStride
  testHints
  let pr := graph
  let pc := address
  let (op,ids) := pr pc
  let first := ids.headD 0
  expectRejection "insufficient depth" pr 1 pc
  expectRejection "missing child" (fun _ => (op,ids.drop 1)) 66 pc
  expectRejection "unpaid empty word" (fun _ => (.pay [],[])) 66 pc
  expectRejection "join without a bond" (fun _ => (.pay [1],[])) 66 pc
  expectRejection "broken child" (fun i => if i == first then (.pay [],[]) else pr i) 66 pc
  expectRejection "cycle back to root" (fun i => if i == pc then (op,ids.map fun _ => pc) else pr i) 66 pc
  for p in [[0,0],[1],[2,1],[9,9,9]] do
    if (run p).isSome then throw (IO.userError "Accepted invalid input")
  let mut total := 0
  for n in range 10 do
    let mut worst := 0
    let mut tinyWorst := 0
    let ps := orders n
    for p in ps do
      let k ← exercise p
      worst := max k worst
      let some cuts := answer p | throw (IO.userError "Rejected valid input")
      unless cuts.length ≤ cap n && cuts.all (fun c => decide (2 ≤ c ∧ c ≤ n)) &&
        play p cuts == range n do throw (IO.userError "Bad answer")
      tinyWorst := max cuts.length tinyWorst
    total := total+ps.length
    IO.println s!"n={n}  inputs={ps.length}  max={worst}  hybrid={tinyWorst}  cap={cap n}"
  IO.println s!"Exhaustive count including the empty stack {total}"
  let cases ← IO.FS.lines "challenge.txt"
  for line in cases do
    let some p := (line.splitOn " ").mapM String.toNat? | throw (IO.userError "Bad challenge")
    let _ ← exercise p
  unless cases.size == 44 do throw (IO.userError "Missing challenge case")
  IO.println "Passed all 44 challenge representatives under the 8/5 cap"
  let mut seed := 674264
  for n in [10,11,12,13,14,15,16,17,18,19,20,21,50,85,86,100,176,177,189,190,193,218,500,1000] do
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
