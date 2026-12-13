import PancakeProof
import Result

namespace Pancakes

/-- Both formalizations apply the same physical prefix reversals in order. -/
theorem play_eq_applyFlips (p cs : List Nat) :
    play p cs = Pancake.Proof.applyFlips cs p := by
  induction cs generalizing p with
  | nil => rfl
  | cons k ks ih => exact ih (flip p k)

/-- Take the tighter guarantee at each size, including small stacks where
the larger additive constant of 21/13 can make the old bound stronger. -/
theorem combined_bound {n : Nat} (hn : 2 ≤ n)
    (p : List Nat) (hp : p.Perm (List.range n)) :
    ∃ cs : List Nat, cs.length ≤ min ((13*n+6)/8) ((21*n+22)/13) ∧
      (∀ k ∈ cs, 2 ≤ k ∧ k ≤ n) ∧ play p cs = List.range n := by
  rcases Nat.le_total ((13*n+6)/8) ((21*n+22)/13) with old | new
  · rw [Nat.min_eq_left old]
    obtain ⟨cs,legal,sorted,len⟩ :=
      Pancake.Proof.pancake_sorting_13_8_tight n hn p hp
    exact ⟨cs,len,legal,(play_eq_applyFlips p cs).trans sorted⟩
  · rw [Nat.min_eq_right new]
    exact pancake_sort p hp

#print axioms play_eq_applyFlips
#print axioms combined_bound

end Pancakes
