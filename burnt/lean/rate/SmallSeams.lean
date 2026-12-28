import rate.SeamLedger
import rate.Reorient

/-!
Each packet can lose at most two old seams. Each processed row adds
one seam. The cancellation is on multisets of directed bonds and
therefore allows arbitrary repeated stack positions during a play.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Runs
namespace Scan
variable {ps qs : Chain} {es gs hs : Links} {F : Ground} {i j k g b : Nat}

theorem retain {p q : Point} {fixed installed : Edges} {d : Nat}
    (act : Transfer p q d)
    (start : Pieces ps) (last : Pieces qs)
    (before : ps.flatten = p.stack) (after : qs.flatten = q.stack)
    (left : (ps.flatMap bonds).Perm (fixed ++ p.cuts))
    (right : (qs.flatMap bonds).Perm (fixed ++ installed ++ q.cuts))
    (log : p.made.Perm (installed ++ q.made))
    (change : (seams qs.reverse).length ≤ (seams ps.reverse).length+k)
    (sub : gs.Sublist (seams ps.reverse))
    (cost : (seams ps.reverse).length ≤ gs.length+b)
    (safe : F.Safe g gs) :
    ∃ good : Links, good.Sublist (seams qs.reverse) ∧
      (seams qs.reverse).length ≤ good.length + (b+k+2*d) ∧
      (ports good).Nodup ∧ F.Safe g good := by
  obtain ⟨_,_,_,damage,extra,_,_,bill,bal⟩ := act
  have x := (seams_bonds start.nonempty).trans (left.append_right _)
  have y := (seams_bonds last.nonempty).trans (right.append_right _)
  rw [before] at x
  rw [after] at y
  have cancel : (bondsAt (seams qs.reverse) ++ damage).Perm
      (bondsAt (seams ps.reverse) ++ extra) := by
    apply List.perm_iff_count.mpr
    intro e
    have := List.perm_iff_count.mp bal e
    have := List.perm_iff_count.mp x e
    have := List.perm_iff_count.mp y e
    have := List.perm_iff_count.mp log e
    simp only [List.count_append] at *
    omega
  have count := List.Perm.countP_eq (credit gs) cancel
  unfold bondsAt at count
  rw [List.countP_append,List.countP_append,credit_weight,credit_weight] at count
  have loss : damage.countP (credit gs) ≤ 4*d := Nat.le_trans List.countP_le_length bill
  have keep := matched sub
  have nd := seams_ports last
  refine ⟨_,List.filter_sublist,?_,select_ports nd _,survive safe nd⟩
  rw [← List.countP_eq_length_filter]
  omega

end Scan
end BurntLimit.Rate
