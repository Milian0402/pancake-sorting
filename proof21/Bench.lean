import Solver

open Pancakes

/-- One stack per line, top first. Exclude parsing and output from the timer.
Abort on an invalid proposal so a search fallback cannot mask a miss. -/
def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let s ← input.getLine
    if s.isEmpty then break
    let some p := (s.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "Expected space-separated natural numbers")
    let t ← IO.monoNanosNow
    if p.mergeSort != List.range p.length then throw (IO.userError "Invalid permutation")
    let cs := Machine.candidate p
    if !verified p (cap p.length) cs then throw (IO.userError s!"Traversal failed on {p}")
    let elapsed := (← IO.monoNanosNow) - t
    output.putStrLn (String.intercalate " " ((elapsed :: cs).map toString))
