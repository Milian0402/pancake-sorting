import QuickCheck
import Lower13

/-! Fast checks for the solver, the compiled verifier and the split search. -/
namespace ExactPancake

example : Quick.check [] [] = true := by decide +kernel
example : Quick.check [0,0] [] = false := by decide +kernel
example : Quick.check [1,0] [2,2,2] = false := by decide +kernel
example : Quick.check sample shortestWord = true := by decide +kernel
example : Quick.check sample fastWord = false := by decide +kernel

example : Limit.Bad 13 ([0, 2, 12, 4, 6, 8, 1, 9, 7, 10, 5, 11, 3], 14, 1) :=
  Limit.Lower13.hard

open Lean in
run_elab do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[`ExactPancake.optimal_spec,
                `ExactPancake.rejects_iff,
                `ExactPancake.strict_iff,
                `ExactPancake.certified_spec,
                `ExactPancake.verify_iff,
                `ExactPancake.sample_run,
                `ExactPancake.Quick.check_iff,
                `ExactPancake.Limit.Lower13.hard,
                `ExactPancake.Limit.grow,
                `ExactPancake.Limit.via_inverse] do
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"Passed {name}"

end ExactPancake
