import PancakeProof.Basic
import Direct.Bound

/-!
Optional comparison across the two Lean packages. Only the earlier definitions
are needed. The 13/8 theorem is not imported.
-/

namespace Pancakes.Comparison
open Direct Pancake.Proof

/-- On every list of cuts, the old recursive evaluator and the new left
fold perform exactly the same operations, in the same order. -/
theorem same_flips (cs : List Nat) (p : List α) :
    applyFlips cs p = cs.foldl (fun u k => (u.take k).reverse ++ u.drop k) p := by
  induction cs generalizing p with
  | nil => rfl
  | cons k ks ih => exact ih ((p.take k).reverse ++ p.drop k)

/-- The new guarantee stated with the exact evaluator and permutation
hypothesis of the 13/8 result. Every positive size strictly improves. -/
theorem improved_in_original_model
    (n : Nat) (hn : 1 ≤ n) (pi : List Nat) (hperm : pi.Perm (List.range n)) :
    ∃ flips : List Nat,
      (∀ k ∈ flips, 2 ≤ k ∧ k ≤ n) ∧
      applyFlips flips pi = List.range n ∧
      flips.length ≤ (17327 * n - 5775) / 10830 ∧
      flips.length < (13 * n) / 8 ∧
      flips.length < (13 * n + 6) / 8 := by
  obtain ⟨cs, legal, done, bound, lin⟩ := pancake_sorting_17327_10830 n pi hperm
  exact ⟨cs, legal, (same_flips cs pi).trans done, lin,
    Nat.lt_of_le_of_lt bound (cap_integer n hn), Nat.lt_of_le_of_lt bound (cap_strict n hn)⟩

#print axioms same_flips
#print axioms improved_in_original_model

end Pancakes.Comparison
