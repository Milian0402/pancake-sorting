import rate.RowOwners

/-!
Physical bonds never cross row ownership. At time t a row contributes
its own cuts or its own joins, according only to that row's clock.
The fixed stock remains present at every time.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet BandCode Runs Boxes Register Clocks

namespace Mounting
variable {ps : Chain} {fixed : Edges} {out : Int → Int} {r : Nat} {code : List BandEntry}
    {bands : Row → List Band} {rows : List Row}

def whenRow (rows : List Row) (v : Clocks.State) (y : Row) := v (rows.idxOf y)

def current (fixed : Edges) (out : Int → Int) (rows : List Row) (v : Clocks.State) (t : Nat) :=
  fixed ++ joins out (before (whenRow rows v) rows t) ++ cuts out (pending (whenRow rows v) rows t)

private theorem reverse_internal {x y : Int} {w : Word} (m : (x,y) ∈ internal out w) :
    (-y,-x) ∈ internal out w := by
  have rev {z : Int} {xs : Word} (hit : (x,y) ∈ Batching.joins out z xs) :
      (-y,-x) ∈ Batching.joins out z xs := by
    induction xs generalizing z with
    | nil => contradiction
    | cons i xs ih =>
      rw [Batching.joins,List.mem_append] at hit ⊢
      rcases hit with h | h
      · left
        simp [bond] at h ⊢
        grind
      · exact .inr (ih h)
  cases w with
  | nil => contradiction
  | cons => exact rev m

theorem local_bond (real : Scan.Pieces ps) (H : Holders bands rows ps)
    (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out rows))
    (common : Same bands out r code rows)
    {v : Clocks.State} {t : Nat} {x y : Int} (m : (x,y) ∈ current fixed out rows v t) :
    H.owner x.natAbs = H.owner y.natAbs ∧ ∀ u : Clocks.State,
      (H.owner x.natAbs).map v = (H.owner x.natAbs).map u →
      (x,y) ∈ current fixed out rows u t := by
  have owns {a : Row} (ma : a ∈ rows) {i j : Int} (cut : (i,j) ∈ openings out (visit a)) :
      H.owner i.natAbs = some (rows.idxOf a) ∧ H.owner j.natAbs = some (rows.idxOf a) := by
    obtain ⟨w,mw,bond⟩ := List.mem_flatMap.mp ((common a ma).1.cuts cut)
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mw
    have atBand : (a,b) ∈ pairs bands rows := pair.mpr ⟨ma,mb⟩
    obtain ⟨l,r⟩ := Holders.ends bond
    exact ⟨H.owns real atBand (H.point atBand l),H.owns real atBand (H.point atBand r)⟩
  have joined {a : Row} (ma : a ∈ rows) {i j : Int} (made : (i,j) ∈ internal out (visit a)) :
      H.owner i.natAbs = some (rows.idxOf a) := by
    have present : -i ∈ labelsOf (openings out (visit a)) :=
      (row_ports out _ (common a ma).1.live).symm.subset
        (List.mem_append_left _ (List.mem_map_of_mem made))
    obtain ⟨⟨z,l⟩,mz,eq⟩ := List.mem_map.mp present
    have e : z = i := by change -z = -i at eq; omega
    subst z
    exact (owns ma mz).1
  rcases List.mem_append.mp m with old | due
  · rcases List.mem_append.mp old with f | made
    · obtain ⟨w,mw,h⟩ := List.mem_flatMap.mp (stock.symm.subset (List.mem_append_left _ f))
      obtain ⟨l,r⟩ := Holders.ends h
      exact ⟨H.uniform real mw l r,fun _ _ => List.mem_append_left _ (List.mem_append_left _ f)⟩
    obtain ⟨w,mw,h⟩ := List.mem_flatMap.mp made
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mw
    obtain ⟨mem,time⟩ := List.mem_filter.mp ma
    have xl := joined mem h
    have yr : H.owner y.natAbs = some (rows.idxOf a) := by
      simpa using joined mem (reverse_internal h)
    refine ⟨xl.trans yr.symm,fun u same => List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem (a := a) (List.mem_filter.mpr ⟨mem,?_⟩),h⟩))⟩
    have clock : whenRow rows v a = whenRow rows u a := by
      simpa only [xl,Option.map_some,Option.some.injEq] using same
    rw [← clock]
    exact time
  obtain ⟨w,mw,h⟩ := List.mem_flatMap.mp due
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mw
  obtain ⟨mem,time⟩ := List.mem_filter.mp ma
  obtain ⟨xl,yr⟩ := owns mem h
  refine ⟨xl.trans yr.symm,fun u same => List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem (a := a) (List.mem_filter.mpr ⟨mem,?_⟩),h⟩)⟩
  have clock : whenRow rows v a = whenRow rows u a := by
    simpa only [xl,Option.map_some,Option.some.injEq] using same
  rw [← clock]
  exact time

end Mounting
end BurntLimit.Rate
