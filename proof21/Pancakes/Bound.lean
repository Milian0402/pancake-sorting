import Pancakes.Cache
import Pancakes.Legal
namespace Pancakes
open List
variable {n B w d pc : Nat} {p : Row} {prog : Program}
theorem stackBound (ok : Covered B root) (pm : p.Perm (range n))
    (st : Stack n p w) : Won n B p w := by
  induction w using Nat.strongRecOn generalizing p with
  | ind w ih =>
    have h : Fits n (fun _ => 0) anyVal [Tok.gap] p w :=
      (Piece.hole st (by simp [anyVal])).fit
    have less : Below n B w := fun u hu p hp hs => ih u hu hp hs
    simpa [root] using ok n (fun _ => 0) p w (by simp [root,Holds]) h pm
      (by simpa [root] using less)

theorem sortingBound (ok : accept B prog d pc) (p : Row) (pm : p.Perm (range n)) :
    Sortable p ((21*n+B)/13) := by
  obtain ⟨k,g,b⟩ := stackBound (accepted ok) pm (Stack.start n p)
  obtain ⟨cs,lc,v,eq⟩ := g.legal
  have len := pm.length_eq
  rw [length_range] at len
  exact ⟨cs,by omega,v,by rw [len];exact eq⟩
end Pancakes
