import Pancakes

/-!
Ordinary unsigned pancake sorting. The target is increasing, with no suffix
moves or free change of orientation. Only the finite check uses native_decide.
-/
namespace Pancakes

def certificate : ByteArray := (include_str "tree.txt").toUTF8

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finiteProof : accept 24 (readProgram certificate) 34 48567674 = true := by
  native_decide

/-- At most floor ((21*n + 22)/13) prefix reversals for every n. -/
theorem pancake_sort {n : Nat} (p : List Nat) (hp : p.Perm (List.range n)) :
    ∃ cs : List Nat, cs.length ≤ (21*n+22)/13 ∧
      (∀ k ∈ cs, 2 ≤ k ∧ k ≤ n) ∧ play p cs = List.range n := by
  have h := sharperBound finiteProof p hp
  unfold Sortable at h
  rw [hp.length_eq,List.length_range] at h
  exact h

theorem below_thirteen_eighths {n : Nat} (hn : 177 ≤ n)
    (p : List Nat) (hp : p.Perm (List.range n)) :
    ∃ cs : List Nat, 8*cs.length < 13*n ∧
      (∀ k ∈ cs, 2 ≤ k ∧ k ≤ n) ∧ play p cs = List.range n := by
  obtain ⟨cs,h,v,t⟩ := pancake_sort p hp
  exact ⟨cs, by omega, v, t⟩

theorem beats_pr_cap {n : Nat} (hn : 190 ≤ n) :
    (21*n+22)/13 < (13*n+6)/8 := by omega

theorem matches_or_beats_pr_cap {n : Nat} (hn : 86 ≤ n) :
    (21*n+22)/13 ≤ (13*n+6)/8 := by omega

#print axioms sharperBound
#print axioms pancake_sort
#print axioms below_thirteen_eighths
#print axioms beats_pr_cap
#print axioms matches_or_beats_pr_cap
end Pancakes
