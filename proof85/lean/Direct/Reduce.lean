import Direct.Script

namespace Pancakes.Direct
open List

/-- Cancel neighboring equal-length flips, including pairs exposed by a
previous cancellation. -/
def reduce : Row → Row
  | [] => []
  | k::ks =>
    match reduce ks with
    | [] => [k]
    | j::js => if k = j then js else k::j::js

theorem flipInvolution (p : Row) (k : Nat) : flip (flip p k) k = p := by
  let l := p.take k
  let r := p.drop k
  by_cases less : k ≤ p.length
  · have eq : k = l.reverse.length := by simp [l,Nat.min_eq_left less]
    change flip (l.reverse++r) k = p
    rw [eq]
    simp [flip]
    exact take_append_drop _ _
  · have ge : p.length ≤ k := by omega
    have e : p.reverse.length ≤ k := by simpa
    simp [flip,take_of_length_le ge,drop_eq_nil_of_le ge,take_of_length_le e,drop_eq_nil_of_le e]

theorem reduceSpec (p ks : Row) : (reduce ks).length ≤ ks.length ∧
    reduce ks ⊆ ks ∧ play p (reduce ks) = play p ks := by
  induction ks generalizing p with
  | nil => exact ⟨Nat.le_refl _,fun _ h => h,rfl⟩
  | cons k ks ih =>
    obtain ⟨len,sub,eq⟩ := ih (flip p k)
    rw [reduce]
    cases t : reduce ks with
    | nil =>
      rw [t] at eq
      exact ⟨by simp,by simp,eq⟩
    | cons j js =>
      rw [t] at len sub eq
      dsimp only
      split
      · rename_i same
        subst j
        have h : play p js = play (flip p k) ks := by
          change play (flip (flip p k) k) js = _ at eq
          rwa [flipInvolution] at eq
        exact ⟨by simp at len ⊢;omega,
          fun a ha => mem_cons_of_mem k (sub (mem_cons_of_mem k ha)),h⟩
      · exact ⟨by simpa using len,cons_subset_cons _ sub,eq⟩

def Script.reduceCuts {p q : Row} {k : Nat} (s : Script p q k) : Script p q k :=
  let fact := reduceSpec p s.cuts
  ⟨reduce s.cuts,Nat.le_trans fact.1 s.len,fun i h => s.legal i (fact.2.1 h),
    fact.2.2.trans s.moves⟩

end Pancakes.Direct
