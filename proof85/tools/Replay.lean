import LeanChecker

/-!
Run from proof85/lean after the full build. The CI jobs replay the named
roots and all their imports with leanchecker --fresh. Use the same tool's
single-module entry point on the rest. The CLI interprets "Direct" as a
prefix, which would replay all the large certificates a second time.
-/

open Lean

#eval show IO Unit from do
  let some roots ← IO.getEnv "FRESH_ROOTS" | throw <| IO.userError "Missing FRESH_ROOTS"
  let modules := (roots.splitOn " ").toArray.map fun s => ({module := s.toName} : Import)
  let fresh ← importModules modules {}
  let proof ← importModules #[{module := `Trust}] {}
  let imports := fresh.header.moduleNames
  let project := proof.header.moduleNames.filter fun n =>
    n.getRoot == `Direct || n.getRoot == `Pancakes || n == `Trust
  let checks := project.filter fun n => (`Direct.Checks).isPrefixOf n
  let rest := project.filter fun n => !imports.contains n
  unless project.size == 1297 && checks.size == 1110 && rest.size == 23 do
    throw <| IO.userError s!"Unexpected coverage: {project.size} modules, {checks.size} checks, {rest.size} remaining"
  IO.println s!"{project.size - rest.size} proof modules in fresh replays"
  for m in rest ++ #[`Main, `Tests] do
    IO.println s!"Replaying {m} from imports"
    replayFromImports m
  IO.println s!"Replayed {rest.size} remaining proof modules and both executables"
