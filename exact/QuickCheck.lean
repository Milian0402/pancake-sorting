import SplitProof

/-!
A quick verifier for the optional in-process interface. Replay first.
A successful replay proves the validity of the input permutation too.
If the gap lower bound settles optimality, no search is required.
Otherwise try the split search, with the original verifier as a fallback.
-/
namespace ExactPancake.Quick
open List
variable {n : Nat} {cs p : Row}

def replay (n : Nat) (p : Row) : Row → Bool
  | [] => p == range n
  | k::ks => (2 ≤ k && k ≤ n) && replay n (turn p k) ks

theorem replay_iff : replay n p cs = true ↔ Solves n p cs := by
  induction cs generalizing p with
  | nil => simp [replay, Solves, Legal, play]
  | cons k ks ih =>
    rw [replay, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq, ih, turn_eq]
    constructor
    · rintro ⟨le,ok,done⟩
      refine ⟨?_,done⟩
      intro i hi
      rcases mem_cons.mp hi with rfl | m
      · exact le
      · exact ok i m
    · rintro ⟨ok,done⟩
      exact ⟨ok k (mem_cons_self ..), fun i hi => ok i (mem_cons_of_mem k hi), done⟩

theorem stays (p cs : Row) : (play p cs).Perm p := by
  induction cs generalizing p with
  | nil => exact Perm.refl _
  | cons k ks ih =>
    have h := (reverse_perm (p.take k)).append_right (p.drop k)
    rw [take_append_drop] at h
    exact (ih (flip p k)).trans h

theorem valid (ok : Solves n p cs) : p.Perm (range n) := by
  have pm := (stays p cs).symm
  rw [ok.2] at pm
  exact pm

def quick (p cs : Row) : Bool :=
  if replay p.length p cs then
    let d := cs.length
    let g := gaps p p.length
    if d ≤ g then true else Limit.blocked p.length (d-1) p (d-1-g)
  else false

theorem quick_sound (h : quick p cs = true) :
    p.Perm (range p.length) ∧ Shortest p.length p cs := by
  unfold quick at h
  split at h
  · rename_i r
    have sol := replay_iff.mp r
    refine ⟨valid sol, sol, fun alt ok => ?_⟩
    dsimp only at h
    split at h
    · exact Nat.le_trans (by assumption) (lower ok.2)
    · rename_i pos
      have impossible := Limit.excludes (s := cs.length-1-gaps p p.length)
        (d := cs.length-1) (by omega) h ok
      omega
  · contradiction

@[export exact_pancake_accept]
def check (p cs : Row) := quick p cs || accepts p cs

theorem check_iff : check p cs = true ↔
    p.Perm (range p.length) ∧ Shortest p.length p cs := by
  rw [check, Bool.or_eq_true, accepts_iff]
  exact ⟨fun h => h.elim quick_sound id, Or.inr⟩

#print axioms check_iff

end ExactPancake.Quick
