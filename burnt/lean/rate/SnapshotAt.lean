import rate.IndexedMarks
import rate.RealRanks
import rate.RealTimes
import rate.LocalBonds

/-! Realize the provisional matching at each time on a valid physical inventory. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet BandCode Runs Boxes Register Clocks
namespace Mounting
variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {r h n k t : Nat} {code : List BandEntry}
    {bands : Row → List Batching.Band} {rows : List Row} {y z : Row} {b c : Batching.Band}
    {u w : Word} {x a : Int} {i j : Nat}

open Freezing
variable {L : Nat} {D : Freezing.Data h L rows.length r} {v : State}
    {H : Holders bands rows ps}

structure SnapshotAt (n : Nat) (D : Freezing.Data h L k r) (fixed : Edges)
    (out : Int → Int) (rows : List Row) (v : State) (t : Nat) where
  R : Freezing.Pairing
  piece : Nat → Nat
  rank : Slot → Nat
  describes : ∀ a b, R.bond a b ↔ ∃ x y : Int, (x,y) ∈ current fixed out rows v t ∧
    a = Freezing.decode (-x) ∧ b = Freezing.decode y
  old : ∀ a b, R.bond a b → D.ground.Route a.1 b.1 1 []
  within : ∀ a b, R.bond a b → a.1 ∈ List.range' 1 n
  rise : ∀ a b, R.bond a b → piece a.1 = piece b.1 ∧ rank a < rank (turn b)
  free : ∀ a b, R.bond a b → a ∉ (Scan.ports D.good).map Freezing.decode
  apart : ∀ a ∈ D.bands, ∀ b ∈ D.bands, v a.row = t → v b.row = t →
    piece a.item = piece b.item → a = b

theorem snapshot (real : Scan.Pieces ps) (H : Holders bands rows ps)
    (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out rows))
    (common : Same bands out r code rows)
    (inside : ps.flatten.map Int.natAbs ⊆ List.range' 1 n)
    (I : Indexing H D) (sub : D.good.Sublist (Scan.seams ps.reverse))
    (graph : ∀ x y, (x,y) ∈ fixed ++ Mounting.joins out rows ++ cuts out rows →
      D.ground.Route x.natAbs y.natAbs 1 []) (v : State) (t : Nat) :
    Nonempty (SnapshotAt n D fixed out rows v t) := by
  obtain ⟨qs,valid,names,inv,subset,survive⟩ := real_time real stock common H (whenRow rows v) t
  obtain ⟨R,piece,rank,desc,rise,diff⟩ := ranked valid
  refine ⟨⟨R,piece,rank,?_,?_,?_,rise,?_,?_⟩⟩
  · intro a b
    simpa only [current,inv.mem_iff] using desc a b
  · intro a b edge
    obtain ⟨x,y,m,rfl,rfl⟩ := (desc a b).mp edge
    simp only [Freezing.decode,Int.natAbs_neg]
    apply graph
    rcases List.mem_append.mp (inv.subset m) with prev|todo
    · rcases List.mem_append.mp prev with base|done
      · exact List.mem_append_left _ (List.mem_append_left _ base)
      obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp done
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mw
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_,List.mem_map_of_mem (List.mem_filter.mp mz).1,e⟩))
    obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp todo
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mw
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,List.mem_map_of_mem (List.mem_filter.mp mz).1,e⟩)
  · intro a b edge
    obtain ⟨x,y,m,rfl,rfl⟩ := (desc a b).mp edge
    obtain ⟨u,mu,e⟩ := List.mem_flatMap.mp m
    simp only [Freezing.decode,Int.natAbs_neg]
    apply inside
    apply names.subset
    rw [List.map_flatten]
    exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem mu,(Holders.ends e).1⟩
  · intro a b edge hit
    obtain ⟨x,y,m,rfl,rfl⟩ := (desc a b).mp edge
    obtain ⟨z,mz,eq⟩ := List.mem_map.mp hit
    have d := (List.nodup_append.mp ((boundary_perm ps).nodup (distinct_faces real.valid))).2.2
    exact d _ (subset (List.mem_map_of_mem m)) _ (exposed_ports real _ sub mz) (decode_eq eq).symm
  · intro a ma b mb ta tb eq
    rw [I.image] at ma mb
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp ma
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mb
    rw [I.row _ mp] at ta
    rw [I.row _ mq] at tb
    obtain ⟨w,mw,ew⟩ := List.mem_map.mp (survive p mp ta)
    obtain ⟨u,mu,eu⟩ := List.mem_map.mp (survive q mq tb)
    have l := (same_key ew).1.symm.subset (H.point mp (I.item _ mp))
    have r := (same_key eu).1.symm.subset (H.point mq (I.item _ mq))
    have same := diff _ mw _ mu _ l _ r eq
    exact congrArg I.tag (H.unique mp mq (by rw [← ew,← eu,same]))

end Mounting
end BurntLimit.Rate
