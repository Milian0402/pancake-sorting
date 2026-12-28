import rate.PhysicalSeries

/-!
Translate a list of whole working bands per row into the column
indexing used by the batching proof. The physical display reads
the columns in descending order.
-/
namespace BurntLimit.Rate.Register
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Runs Boxes BandCode

variable {ids : List Nat} {ps : Chain} {fixed : Edges}
    {out : Int → Int} {row : Nat → Word} {r : Nat}

private def tableOf (bands : Nat → List Band) : Tiles.Data :=
  fun i j => ((bands i).reverse[j]?).getD ⟨[],rfl⟩

private theorem read_table (bands : Nat → List Band) (i : Nat) (len : (bands i).length = r) :
    Tiles.order (tableOf bands) i r = bands i := by
  have eq : (List.range r).map (tableOf bands i) = (bands i).reverse := by
    apply List.ext_getElem
    · simp [len]
    intro j _ hj
    rw [List.getElem_map,List.getElem_range]
    exact (by simp only [tableOf,List.getElem?_eq_getElem hj,Option.getD_some])
  rw [Tiles.order,Tiles.columns,List.map_reverse,eq,List.reverse_reverse]

theorem opening_of_bands (start : Scan.Pieces ps)
    (stock : (ps.flatMap bonds).Perm (fixed ++ (ids.map row).flatMap (openings out)))
    (bands : Nat → List Band) (arity : ∀ i ∈ ids, (bands i).length = r)
    (work : ∀ i ∈ ids, Working out (row i) (bands i))
    (same : ∀ i ∈ ids, ∀ j ∈ ids, pack (row i) (bands i) = pack (row j) (bands j))
    (distinct : ((ids.flatMap (fun i => (bands i).map Band.word)).map blockKey).Nodup)
    (whole : (ids.flatMap (fun i => (bands i).map Band.word)).map blockKey ⊆ ps.map blockKey) :
    ∃ data : Tiles.Data, Opening ps fixed ids out row r data := by
  have eq : ids.flatMap (carriers r (tableOf bands)) =
      ids.flatMap (fun i => (bands i).map Band.word) := by
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_inj_left.mpr
    intro i mi
    rw [← read_table bands i (arity i mi),Tiles.order,List.map_map]
    rfl
  refine ⟨tableOf bands,start,stock,?_,?_,by rw [eq]; exact distinct,by rw [eq]; exact whole⟩
  · intro i mi
    rw [read_table _ _ (arity i mi)]
    exact work i mi
  · intro i mi j mj
    rw [read_table _ _ (arity i mi),read_table _ _ (arity j mj)]
    exact same i mi j mj

end BurntLimit.Rate.Register
