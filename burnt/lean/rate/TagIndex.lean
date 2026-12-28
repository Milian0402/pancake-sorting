import rate.RowOwners

/-! Name each physical mark by its item and the index of the owning row. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet BandCode Runs Boxes Register Clocks
namespace Mounting
variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {r h n k t : Nat} {code : List BandEntry}
    {bands : Row → List Batching.Band} {rows : List Row} {y z : Row} {b c : Batching.Band}
    {u w : Word} {x a : Int} {i j : Nat}

open Freezing
variable {L : Nat} {D : Freezing.Data h L rows.length r} {F : Scan.Ground}

structure Indexing (H : Holders bands rows ps) (D : Freezing.Data h L rows.length r) where
  tag : Row × Batching.Band → Freezing.Band
  row : ∀ p ∈ pairs bands rows, (tag p).row = rows.idxOf p.1
  item : ∀ p ∈ pairs bands rows, (tag p).item ∈ p.2.word.map Int.natAbs
  image : D.bands = (pairs bands rows).map tag
  clean : D.bands.Nodup
  eligible : ∀ e ∈ D.good, ∀ a b, Joins e a b → ∀ j, H.owner b.1 = some j → e ∈ D.eligible

namespace Indexing
variable {H : Holders bands rows ps} (I : Indexing H D)

include I in
theorem assigned (real : Scan.Pieces ps) (a : Freezing.Band) (m : a ∈ D.bands) :
    H.owner a.item = some a.row := by
  rw [I.image] at m
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  rw [I.row _ hp]
  exact H.owns real hp (H.point hp (I.item _ hp))

include I in
theorem active (v : State) (t : Nat) :
    Marks bands (rows.filter (fun y => decide (v (rows.idxOf y) = t))) D v t := by
  let ys := rows.filter (fun y => decide (v (rows.idxOf y) = t))
  have sub : (pairs bands ys).Sublist (pairs bands rows) := by
    have order : ys.Sublist rows := List.filter_sublist
    suffices ∀ {xs zs : List Row}, xs.Sublist zs → (pairs bands xs).Sublist (pairs bands zs) from
      this order
    intro xs zs h
    induction h with
    | slnil => exact .slnil
    | cons _ _ ih => exact List.sublist_append_of_sublist_right ih
    | cons_cons _ _ ih => exact ih.append_left _
  refine ⟨fun y b => I.tag (y,b),?_,?_⟩
  · have all := I.clean
    rw [I.image] at all
    simpa only [pairs,List.map_flatMap,List.map_map,Function.comp_def,ys] using (sub.map I.tag).nodup all
  · intro y my b mb
    obtain ⟨m,hit⟩ := List.mem_filter.mp my
    have used : (y,b) ∈ pairs bands rows := pair.mpr ⟨m,mb⟩
    rw [I.image,I.row _ used]
    exact ⟨List.mem_map_of_mem used,of_decide_eq_true hit,I.item _ used⟩

end Indexing

end Mounting
end BurntLimit.Rate
