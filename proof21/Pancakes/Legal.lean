import Pancakes.Check
namespace Pancakes
open List

def flip (p : Row) (k : Nat) : Row := (p.take k).reverse ++ p.drop k
def play (p : Row) (cuts : List Nat) : Row := cuts.foldl flip p

/-- Eliminate identity flips and output ordinary, legal prefix lengths. -/
theorem Flips.legal {p q : Row} {k : Nat} (h : Flips p q k) :
    ∃ cs : List Nat, cs.length ≤ k ∧ (∀ i ∈ cs, 2 ≤ i ∧ i ≤ p.length) ∧ play p cs = q := by
  induction h with
  | done p => exact ⟨[],by simp,by simp,rfl⟩
  | turn p q =>
    by_cases small : p.length ≤ 1
    · have eq : p.reverse = p := by
        match p with
        | [] => rfl
        | [_] => rfl
        | _::_::_ => simp at small
      exact ⟨[],by simp,by simp,by rw [eq];rfl⟩
    · exact ⟨[p.length],by simp,by simp;omega,by simp [play,flip]⟩
  | @seq p q r a b f g ih ig =>
    obtain ⟨c,lc,vc,hc⟩ := ih
    obtain ⟨d,ld,vd,hd⟩ := ig
    refine ⟨c++d,by rw [length_append];omega,?_,?_⟩
    · intro i hi
      rcases mem_append.mp hi with h|h
      · exact vc i h
      · rw [f.perm.length_eq]
        exact vd i h
    · unfold play at *
      rw [foldl_append,hc,hd]

def Sortable (p : Row) (budget : Nat) :=
  ∃ cs : List Nat, cs.length ≤ budget ∧ (∀ i ∈ cs, 2 ≤ i ∧ i ≤ p.length) ∧
    play p cs = range p.length

theorem certified {prog : Program} {B d pc n : Nat} (ok : check B prog d root pc)
    (p : Row) (pm : p.Perm (range n)) : Sortable p ((21*n+B)/13) := by
  obtain ⟨k,g,b⟩ := fromCertificate ok pm
  obtain ⟨cs,lc,v,eq⟩ := g.legal
  exact ⟨cs,by omega,v,by rw [pm.length_eq,length_range];exact eq⟩
end Pancakes
