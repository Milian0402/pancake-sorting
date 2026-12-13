import Direct.FastReplay
import Direct.SplitStride
import Direct.Between
import Direct.History
import Direct.Barriers
import Lean

/-!
Run after building the full project. Check the transitive dependencies
of the public statements and fail on any nonstandard axiom.
-/

open Lean
run_elab do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for name in #[`Pancakes.Direct.pancake_number,
                `Pancakes.Direct.pancake_number_strict,
                `Pancakes.Direct.pancake_number_exact,
                `Pancakes.Direct.worst_case,
                `Pancakes.Direct.diameter_between_iff,
                `Pancakes.Direct.pancake_sorting_between,
                `Pancakes.Direct.pancake_sorting_17327_10830,
                `Pancakes.Direct.stronger_than_thirteen_eighths,
                `Pancakes.Direct.strict_above_cap,
                `Pancakes.Direct.solve_correct,
                `Pancakes.Direct.FastReplay.fastAnswer_eq,
                `Pancakes.Direct.FastReplay.fastAnswer_correct,
                `Pancakes.Direct.SplitStride.correct,
                `Pancakes.Direct.SplitStride.size,
                `Pancakes.Direct.SplitStride.movement,
                `Pancakes.Direct.SplitStride.plan_correct,
                `Pancakes.Direct.answer_bound,
                `Pancakes.Direct.cap_floor_strict,
                `Pancakes.Direct.cap_experimental_strict,
                `Pancakes.Direct.plus_exact, `Pancakes.Direct.minus_exact,
                `Pancakes.Direct.Examples.old_sorts, `Pancakes.Direct.Examples.two_examples,
                `Pancakes.History.approved, `Pancakes.History.progress] do
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
    let used ← collectAxioms name
    for ax in used do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"Verified {name} with {used}"
