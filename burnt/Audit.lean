import Burnt
import Lean

/- Check the transitive axiom dependencies of the results and their interpretation. -/
open Lean

run_elab do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for name in #[`BurntLimit.pair_diameter,
                `BurntLimit.Rate.sorting_bound,
                `BurntLimit.Rate.sharp_diameter,
                `BurntLimit.Rate.burnt_pancake_theorem,
                `BurntMean.mem_sample,
                `BurntMean.sample_nodup,
                `BurntMean.sample_length,
                `BurntMean.distance_spec,
                `BurntMean.signed_mean_lower,
                `BurntMean.signed_mean_upper,
                `BurntMean.signed_mean] do
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
    let used ← collectAxioms name
    for ax in used do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"Checked {name} with {used}"
