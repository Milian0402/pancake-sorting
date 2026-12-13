import Direct.FastReplay
open Pancakes Pancakes.Direct

def parseRow (s : String) : Option Row :=
  ((s.splitOn " ").filter (· != "")).mapM String.toNat?

def render (cs : Row) : String :=
  "[" ++ String.intercalate "," (cs.map toString) ++ "]"

def solveLine (line : String) : Option String := do
  let row :: raw ← (line.trimAscii.toString.splitOn "|").mapM parseRow | none
  let cuts ← FastReplay.fastAnswer row raw
  return render cuts

/-- In batch mode each line is an input followed by zero or more optional
proposals, separated by vertical bars. Empty input denotes the empty stack. -/
def main (args : List String) : IO Unit := do
  if args == ["--batch"] then
    let input ← IO.getStdin
    let output ← IO.getStdout
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      output.putStrLn ((solveLine line).getD "null")
      output.flush
  else
    let some text := solveLine (String.intercalate " " args)
      | throw (IO.userError "Use a permutation of zero through n−1, top first.")
    IO.println text
