import Direct.Small
import Direct.Reduce
import Direct.Certificate
import Direct.Amplify
import Direct.LocalPlan

namespace Pancakes.Direct
open List

/-- The strongest of the finite placement bound and the repeated local strategy. -/
def cap (n : Nat) := min (Seeds.target n) (Boost.improved Boost.pathCount n)

def complete (p : Row) (pm : p.Perm (range p.length)) :
    Script p (range p.length) (cap p.length) := by
  if small : Seeds.target p.length ≤ Boost.improved Boost.pathCount p.length then
    exact (First.place _ p pm).loosen (by unfold cap;omega)
  else
    have big : 13 ≤ p.length := by
      by_cases h : 13 ≤ p.length
      · exact h
      · unfold Boost.improved Boost.rounds Boost.span Boost.pathCount Seeds.target at small
        (repeat' split at small) <;> omega
    exact (Boost.assured Boost.firstStrategy Boost.strategy graph address license
      big (by decide) pm).loosen (by unfold cap;omega)

def result (p : Row) (valid : p.Perm (range p.length)) :
    Script p (range p.length) (cap p.length) := by
  if e : p = range p.length then
    exact (e ▸ Script.nil p : Script p (range p.length) 0).loosen (by omega)
  else exact (complete p valid).reduceCuts

/-- Certified executable on the domain of permutations. -/
def solve (p : Row) (valid : p.Perm (range p.length)) : Row :=
  (result p valid).cuts

theorem solve_correct (p : Row) (valid : p.Perm (range p.length)) :
    let cs := solve p valid
    cs.length ≤ cap p.length ∧ (∀ k ∈ cs, 2 ≤ k ∧ k ≤ p.length) ∧
    cs.foldl (fun u k => (u.take k).reverse ++ u.drop k) p = range p.length :=
  let s := result p valid
  ⟨s.len,s.legal,s.moves⟩

/-- API for raw data. Failure means the input is outside the domain. -/
def run (p : Row) : Option Row :=
  if eq : p.mergeSort = range p.length then
    some (solve p (by rw [← eq]; exact (mergeSort_perm ..).symm))
  else none

theorem run_correct (p : Row) (valid : p.Perm (range p.length)) :
    ∃ cs, run p = some cs ∧ cs.length ≤ cap p.length ∧
    (∀ k ∈ cs, 2 ≤ k ∧ k ≤ p.length) ∧ play p cs = range p.length := by
  have eq : p.mergeSort = range p.length := by
    apply Perm.eq_of_pairwise (le:=(· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm)
      _ pairwise_le_range ((mergeSort_perm ..).trans valid)
    have h := pairwise_mergeSort (le:=fun a b : Nat => decide (a ≤ b))
      (by simp; intros;omega) (by simp; intros; omega) p
    simpa using h
  exact ⟨solve p valid,by simp [run,eq],solve_correct p valid⟩

#print axioms solve_correct
#print axioms run_correct
end Pancakes.Direct
