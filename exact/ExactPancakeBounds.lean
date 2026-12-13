import Direct.Diameter
import Witnesses

/-!
Numerical lower bounds from individual exact solutions, compared with
the bounded sorter's upper bounds. The existential witness in each proof is the given
stack. No numerical result from the literature is assumed.
-/

namespace Pancakes.Direct.ExactExamples
open ExactPancake.Witnesses
open List
variable {n m : Nat} {p cs : Row}

theorem lower_of_shortest (valid : p.Perm (range n))
    (h : ExactPancake.Shortest n p cs) (e : cs.length = m) : m ≤ diameter n := by
  obtain ⟨alt,ok,done,le⟩ := (diameter_spec n).1 p valid
  rw [← e]
  exact Nat.le_trans (h.2 alt ⟨ok,done⟩) le

theorem window (n lo hi : Nat) (h : ∃ p cs : Row, p.Perm (range n) ∧
    ExactPancake.Shortest n p cs ∧ cs.length = lo) (cap_eq : cap n = hi) :
    lo ≤ diameter n ∧ diameter n ≤ hi := by
  obtain ⟨_,_,pm,shortest,len⟩ := h
  exact ⟨lower_of_shortest pm shortest len, Nat.le_trans (diameter_cap n) (Nat.le_of_eq cap_eq)⟩

theorem interval13 : 15 ≤ diameter 13 ∧ diameter 13 ≤ 16 :=
  window 13 15 16 ⟨stack13, word13, bound13⟩ (by decide +kernel)

theorem interval14 : 16 ≤ diameter 14 ∧ diameter 14 ≤ 18 :=
  window 14 16 18 ⟨stack14, word14, bound14⟩ (by decide +kernel)

theorem interval15 : 17 ≤ diameter 15 ∧ diameter 15 ≤ 20 :=
  window 15 17 20 ⟨stack15, word15, bound15⟩ (by decide +kernel)

theorem interval16 : 18 ≤ diameter 16 ∧ diameter 16 ≤ 22 :=
  window 16 18 22 ⟨stack16, word16, bound16⟩ (by decide +kernel)

theorem interval17 : 19 ≤ diameter 17 ∧ diameter 17 ≤ 24 :=
  window 17 19 24 ⟨stack17, word17, bound17⟩ (by decide +kernel)

theorem interval18 : 20 ≤ diameter 18 ∧ diameter 18 ≤ 26 :=
  window 18 20 26 ⟨stack18, word18, bound18⟩ (by decide +kernel)

theorem interval19 : 22 ≤ diameter 19 ∧ diameter 19 ≤ 28 :=
  window 19 22 28 ⟨stack19, word19, bound19⟩ (by decide +kernel)

theorem interval26 : 29 ≤ diameter 26 ∧ diameter 26 ≤ 40 :=
  window 26 29 40 ⟨stack26, word26, bound26⟩ (by decide +kernel)

open Lean in
run_elab do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[`Pancakes.Direct.ExactExamples.interval13,
                `Pancakes.Direct.ExactExamples.interval14,
                `Pancakes.Direct.ExactExamples.interval15,
                `Pancakes.Direct.ExactExamples.interval16,
                `Pancakes.Direct.ExactExamples.interval17,
                `Pancakes.Direct.ExactExamples.interval18,
                `Pancakes.Direct.ExactExamples.interval19,
                `Pancakes.Direct.ExactExamples.interval26] do
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"Passed {name}"

end Pancakes.Direct.ExactExamples
