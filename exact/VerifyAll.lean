import Witnesses
import QuickCheck

/-! Reject any unexpected axiom in the optional numerical certificates. -/
open Lean in
run_elab do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[`ExactPancake.optimal_spec,
                `ExactPancake.strict_iff,
                `ExactPancake.certified_spec,
                `ExactPancake.Quick.check_iff,
                `ExactPancake.Witnesses.bound13,
                `ExactPancake.Witnesses.bound14,
                `ExactPancake.Witnesses.bound15,
                `ExactPancake.Witnesses.bound16,
                `ExactPancake.Witnesses.bound17,
                `ExactPancake.Witnesses.bound18,
                `ExactPancake.Witnesses.bound19,
                `ExactPancake.Witnesses.bound26] do
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"Passed {name}"
