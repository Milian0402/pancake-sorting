import Direct.Opening
namespace Pancakes.Direct.First
open List

variable {p q r u v : Row} {n k : Nat}

theorem playAppend (p q ks : Row) (h : ∀ i ∈ ks, i ≤ p.length) :
    play (p++q) ks = play p ks ++ q := by
  induction ks generalizing p with
  | nil => rfl
  | cons i is ih =>
    have le := h i (by simp)
    have tip : flip (p++q) i = flip p i ++ q := by
      simp only [flip,take_append_of_le_length le,drop_append_of_le_length le,append_assoc]
    change play (flip (p++q) i) is = play (flip p i) is ++ q
    rw [tip,ih]
    intro a ha
    rw [(flipPerm p i).length_eq]
    exact h a (by simp [ha])

def appendTail (s : Script p q k) (t : Row) : Script (p++t) (q++t) k :=
  ⟨s.cuts,s.len,by
    intro i hi
    have := s.legal i hi
    rw [length_append];omega,by
    rw [playAppend _ _ _ (fun i m => (s.legal i m).2),s.moves]⟩


def lower (n : Nat) (l r : Row) : Script (l++n::r) ((r.reverse++l)++[n]) 2 := by
  have g := (turn (l++[n]) r).seq (allTurn ((l++[n]).reverse++r))
  simpa [append_assoc] using g

end Pancakes.Direct.First
