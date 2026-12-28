import rate.Preserved
import rate.MarkedBonds

/-!
Derive an entire subround from one presentation on its starting pieces.
All intermediate subsets, piece slots, row identifiers, predecessor
records and symbolic gap actions are constructed in the proof.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Runs Boxes
namespace Register
variable {ids done : List Nat} {ps qs : Chain} {fixed : Edges}
    {out : Int → Int} {row : Nat → Word} {words : Nat → Chain} {i j : Nat}
    {u w : Word} {r : Nat} {data : Tiles.Data}

open BandCode

def carriers (r : Nat) (data : Tiles.Data) (i : Nat) :=
  (Tiles.columns r).map (fun j => (data i j).word)

structure Opening (ps : Chain) (fixed : Edges) (ids : List Nat)
    (out : Int → Int) (row : Nat → Word) (r : Nat) (data : Tiles.Data) : Prop where
  start : Scan.Pieces ps
  stock : (ps.flatMap bonds).Perm (fixed ++ (ids.map row).flatMap (openings out))
  work : ∀ i ∈ ids, Working out (row i) (Tiles.order data i r)
  same : ∀ i ∈ ids, ∀ j ∈ ids, pack (row i) (Tiles.order data i r) =
    pack (row j) (Tiles.order data j r)
  distinct : ((ids.flatMap (carriers r data)).map blockKey).Nodup
  whole : (ids.flatMap (carriers r data)).map blockKey ⊆ ps.map blockKey

namespace Opening
variable {n k : Nat} {H : List Nat} (o : Opening ps fixed ids out row r data)
include o

theorem players : Players ps fixed ids out row (carriers r data) := by
  refine ⟨o.start,o.stock,fun i m => (o.work i m).live,o.distinct,o.whole,?_⟩
  intro i m
  have coverage := (o.work i m).cuts
  rw [Tiles.order,List.map_map] at coverage
  exact coverage

theorem capacity (size : ps.flatten.length ≤ n) : ps.length + ids.length ≤ n := by
  have count (us : Chain) (ne : ∀ u ∈ us, u ≠ []) :
      (us.flatMap bonds).length + 2*us.length = 2*us.flatten.length := by
    induction us with
    | nil => rfl
    | cons w us ih =>
      have := ih (fun _ m => ne _ (.tail _ m))
      have := List.length_pos_iff.mpr (ne w (.head _))
      rw [List.flatMap_cons,List.length_append,bond_length,List.length_cons,
        List.flatten_cons,List.length_append]
      omega
  have visits (ws : Chain) (ne : ∀ u ∈ ws, u ≠ []) :
      2*ws.length ≤ (ws.flatMap (openings out)).length := by
    induction ws with
    | nil => exact Nat.le_refl _
    | cons w ws ih =>
      have := ih (fun _ m => ne _ (.tail _ m))
      have := List.length_pos_iff.mpr (ne w (.head _))
      rw [List.flatMap_cons,List.length_append,opened_size,List.length_cons]
      omega
  have cut := visits (ids.map row) (by
    intro w m
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    exact (o.work i mi).live)
  rw [List.length_map] at cut
  have stock := o.stock.length_eq
  rw [List.length_append] at stock
  have := count ps o.start.nonempty
  omega

private theorem subset {done : List Nat} :
    (((remainingIds ids done).flatMap (carriers r data)).map blockKey).Nodup := by
  have sub {as bs : List Nat} (e : as.Sublist bs) :
      (as.flatMap (carriers r data)).Sublist (bs.flatMap (carriers r data)) := by
    induction e with
    | slnil => exact .slnil
    | cons _ _ ih => exact ih.trans (List.sublist_append_right ..)
    | cons_cons _ _ ih => exact ih.append_left _
  exact (List.Sublist.map _ (sub List.filter_sublist)).nodup o.distinct

theorem present (size : ps.flatten.length ≤ n) (nonempty : ids ≠ [])
    (order : (H ++ ids).Sublist (List.range k)) (later : Nat) (cuts made : Edges) :
    ∃ B : Book, Presented n k r H B ∧ B.ids = ids ∧ B.origin = ps ∧
      B.row = row ∧ B.out = out ∧ B.later = later ∧ B.cuts = cuts ∧ B.made = made := by
  obtain ⟨j,mj⟩ := List.exists_mem_of_ne_nil _ nonempty
  have nd := (List.nodup_append.mp (order.nodup List.nodup_range)).2.1
  have names : (labelsOf ((ids.map row).flatMap (openings out))).Nodup := by
    have clean := (List.nodup_append.mp ((boundary_perm ps).nodup
      (distinct_faces o.start.valid))).1
    have valid := (o.stock.map (fun x : Int × Int => -x.1)).nodup clean
    rw [List.map_append] at valid
    exact (List.nodup_append.mp valid).2.1
  have common (i : Nat) (mi : i ∈ ids) : row i ≠ [] ∧ (row i).length = (row j).length :=
    ⟨(o.work _ mi).live,(o.work _ mi).size.symm.trans
      ((congrArg List.length (o.same i mi j mj)).trans (o.work _ mj).size)⟩
  obtain ⟨owner,cutID,hc,hid⟩ := identifiers nd common names
  let B : Book := ⟨ids,nd,ps,ps.flatten.map Int.natAbs,fixed,out,row,(row j).length,owner,
    cutID,r,fun _ => data,later,cuts,made⟩
  have init : B.Fits [] B.origin := by
    refine ⟨o.start,.refl _,?_⟩
    have clean : B.pending [] = ids := List.filter_eq_self.mpr (by simp)
    rw [Book.stock,clean,show B.created [] = [] from rfl,List.append_nil]
    exact o.stock
  refine ⟨B,Carriers.presented (List.length_pos_iff.mpr nonempty) rfl order
    (o.capacity size) init hc hid ?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro c _ d sub ok
  have pending : B.pending d ⊆ ids := List.filter_sublist.subset
  obtain ⟨_,⟨real,inv,stock⟩,_⟩ := ok
  exact ⟨fun i mi => o.work i (pending mi),
    fun i mi j mj => o.same i (pending mi) j (pending mj),
    o.subset (done := d),o.players.survives sub real inv stock⟩

end Opening

end Register
end BurntLimit.Rate
