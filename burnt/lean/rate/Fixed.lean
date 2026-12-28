import rate.Protected
import rate.Supports
import rate.Footprints

/-!
The fixed graph for batching on the uncontracted stack. Use both signed
ends of each item. The old adjacencies and the new requested adjacencies
each use each end at most once.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Supports Scan
namespace Permanent

def next (es : Edges) (i : Nat) :=
  (es.filter (fun e => e.1.natAbs == i)).map (fun e => e.2.natAbs)

variable {es : Edges} {out : Int → Int} {bs : Group} {before : Chain}

theorem two (nd : (labelsOf es).Nodup) (i : Nat) : (next es i).length ≤ 2 := by
  let src := (labelsOf es).filter (fun x => x.natAbs == i)
  have short : src ⊆ [(i : Int),-(i : Int)] := by
    intro x m
    have := beq_iff_eq.mp (List.mem_filter.mp m).2
    simp only [List.mem_cons]
    omega
  have bound := subset_length (List.filter_sublist.nodup nd) short
  simpa [src,labelsOf,next,List.filter_map,Function.comp_def] using bound

structure Plan (before : Chain) (out : Int → Int) (bs : Group) : Prop where
  start : Scan.Pieces before
  cuts : (labelsOf (before.flatMap bonds)).Nodup
  contacts : (labelsOf (built out bs)).Nodup

theorem plan (start : Scan.Pieces before) (clean : (stock out bs).Nodup) :
    Plan before out bs := by
  have p := (boundary_perm before).nodup (distinct_faces start.valid)
  exact ⟨start,(List.nodup_append.mp p).1,labels_unique clean true⟩

def graph (p : Plan before out bs) : Ground where
  fixed i := next (before.flatMap bonds) i ++ next (built out bs) i
  cap i := by
    rw [List.length_append]
    exact Nat.add_le_add (two p.cuts i) (two p.contacts i)

theorem edge (p : Plan before out bs) {x y : Int}
    (m : (x,y) ∈ before.flatMap bonds ++ built out bs) :
    y.natAbs ∈ (graph p).fixed x.natAbs := by
  have one (es : Edges) (e : (x,y) ∈ es) : y.natAbs ∈ next es x.natAbs :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨e,by simp⟩,rfl⟩
  exact List.mem_append.mpr ((List.mem_append.mp m).imp (one _) (one _))

theorem surviving (clean : (stock out bs).Nodup) (skip : Nat → Bool) :
    (stock out (Blocks.kept bs skip)).Nodup := by
  have s : (Blocks.kept bs skip).Sublist bs := by
    rw [kept]
    simpa only [List.zipIdx_map_fst] using
      (List.filter_sublist (p := fun p : Chain × Nat => !skip p.2) (l := bs.zipIdx)).map Prod.fst
  have sub {u v : Group} (z : u.Sublist v) : (stock out u).Sublist (stock out v) := by
    induction z with
    | slnil => exact .slnil
    | cons x _ ih => exact ih.trans (List.sublist_append_right (slotsOf out x) _)
    | cons_cons x _ ih => exact ih.append_left (slotsOf out x)
  exact (sub s).nodup clean

end Permanent
end BurntLimit.Rate
