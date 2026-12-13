import Solver
open Pancakes

def main (args : List String) : IO Unit := do
  let some p := args.mapM String.toNat? | throw (IO.userError "Use nonnegative integer labels.")
  if p.mergeSort != List.range p.length then
    throw (IO.userError "Use each integer from zero through n−1 once, top first.")
  let cs := Machine.candidate p
  if !verified p (cap p.length) cs then
    IO.eprintln "Certificate traversal failed. Using exhaustive bounded search."
  let answer := solveWith p cs
  if !verified p (cap p.length) answer then throw (IO.userError "Replay failure")
  IO.println (repr answer)
