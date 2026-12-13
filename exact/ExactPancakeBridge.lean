import Direct.Diameter
import ExactPancake

/-!
# Relating exact search to the certified worst-case bound

The bridge uses the definition of distance and the selector from proof85.
The standalone solver runs independently of that proof.
-/

namespace Pancakes.Direct.ExactComparison
open List
variable {n b : Nat} {p cs : Row}

/-- The exact solver reaches the minimum in the bounded sorter's definition of distance,
with the same legal prefix lengths and the same ordinary target. -/
theorem distance_correct (pm : p.Perm (range n)) :
    ∃ cs, ExactPancake.optimal p = some cs ∧
      ExactPancake.Shortest n p cs ∧ cs.length = distance n p pm ∧
      cs.length ≤ cap n ∧ cs.length ≤ (17327*n - 5775)/10830 := by
  have sz : p.length = n := pm.length_eq.trans length_range
  have valid : p.Perm (range p.length) := by rw [sz]; exact pm
  obtain ⟨cs, run, exactness⟩ := ExactPancake.optimal_spec valid
  rw [sz] at exactness
  obtain ⟨⟨ks, leg, done, len⟩, minimal⟩ := distance_spec n p pm
  have eq : cs.length = distance n p pm :=
    Nat.le_antisymm (Nat.le_trans (exactness.2 ks ⟨leg, done⟩) len)
      (minimal _ ⟨cs, exactness.1.1, exactness.1.2, Nat.le_refl _⟩)
  have h := (worst_case n).1 p pm
  rw [← eq] at h
  exact ⟨cs, run, exactness, eq, Nat.le_trans h (diameter_cap n),
    Nat.le_trans h (pancake_number n)⟩

/-- At every size the maximum output length is the true pancake number. -/
theorem same_worst_case (n : Nat) :
    (∀ p : Row, p.Perm (range n) →
       ∃ cs, ExactPancake.optimal p = some cs ∧ cs.length ≤ diameter n) ∧
    (∃ p cs : Row, p.Perm (range n) ∧
       ExactPancake.optimal p = some cs ∧ cs.length = diameter n) := by
  obtain ⟨all, ⟨p,pm,eq⟩⟩ := worst_case n
  constructor
  · intro q good
    obtain ⟨cs, ok, _, e, _⟩ := distance_correct good
    exact ⟨cs, ok, e ▸ all q good⟩
  · obtain ⟨cs, ok, _, e, _⟩ := distance_correct pm
    exact ⟨p, cs, pm, ok, e.trans eq⟩

/-- No correct algorithm can have a smaller worst-case flip budget at
any fixed size. This criterion does not depend on execution time. -/
theorem least_sufficient (n b : Nat) :
    (∀ p : Row, p.Perm (range n) →
      ∃ cs, ExactPancake.optimal p = some cs ∧ cs.length ≤ b) ↔ Sufficient n b := by
  constructor
  · intro all p pm
    obtain ⟨ks, run, len⟩ := all p pm
    obtain ⟨cs, ok, exactness, _⟩ := distance_correct pm
    have e := Option.some.inj (ok.symm.trans run)
    subst ks
    exact ⟨cs, exactness.1.1, exactness.1.2, len⟩
  · intro suff p pm
    obtain ⟨cs, ok, _, h, _⟩ := distance_correct pm
    exact ⟨cs, ok, Nat.le_trans (Nat.le_of_eq h) ((distance_spec n p pm).2 b (suff p pm))⟩

/-- Add one optimal word to any list of candidates. Even if a tie is
broken differently, the bounded sorter's selector then returns an optimal word. -/
theorem selector_exact (pm : p.Perm (range p.length)) (others : List Row) :
    ∃ cs ks : Row, ExactPancake.optimal p = some cs ∧
      answer p (cs :: others) = some ks ∧ ExactPancake.Shortest p.length p ks ∧
      ks.length = distance p.length p pm := by
  obtain ⟨cs, run, exactness, eq, _⟩ := distance_correct pm
  obtain ⟨ks, accept, _, ok, short⟩ := answer_correct p pm (cs::others)
  have h := short cs (mem_cons_self ..) exactness.1
  have best : ExactPancake.Shortest p.length p ks :=
    ⟨ok, fun alt solves => Nat.le_trans h (exactness.2 alt solves)⟩
  exact ⟨cs, ks, run, accept, best, (Nat.le_antisymm h (exactness.2 ks ok)).trans eq⟩

private theorem chosen_answer (valid : p.Perm (range p.length)) (words : List Row)
    (pick : choose p (proposals (active p) words) = some cs) :
    answer p words = some cs := by
  obtain ⟨ks, ok, _⟩ := answer_correct p valid words
  unfold answer runWith at ok ⊢
  split
  · simp [best, pick]
  · rename_i bad
    rw [dif_neg bad] at ok
    contradiction

open ExactPancake in
/-- This particular stack improves even after applying the bounded sorter's selector.
The claims about words here are independent of their provenance. -/
theorem example_thirteen :
    cap 13 = 16 ∧
    answer sample [oldWord,fastWord] = some fastWord ∧
    answer sample [oldWord,fastWord,shortestWord] = some shortestWord ∧
    fastWord.length = 12 ∧ shortestWord.length = 11 ∧
    ExactPancake.Shortest 13 sample shortestWord := by
  obtain ⟨_, _, _, _, len, opt, sz⟩ := ExactPancake.sample_lengths
  have valid : sample.Perm (range sample.length) := by decide +kernel
  exact ⟨by decide +kernel, chosen_answer valid _ (by decide +kernel),
    chosen_answer valid _ (by decide +kernel), len, sz, opt⟩

open Lean in
run_elab do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[`Pancakes.Direct.ExactComparison.distance_correct,
                `Pancakes.Direct.ExactComparison.same_worst_case,
                `Pancakes.Direct.ExactComparison.least_sufficient,
                `Pancakes.Direct.ExactComparison.selector_exact,
                `Pancakes.Direct.ExactComparison.example_thirteen] do
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"

end Pancakes.Direct.ExactComparison
