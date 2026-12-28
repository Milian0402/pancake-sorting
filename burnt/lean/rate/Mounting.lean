import rate.WholeBands
import rate.Located
import rate.Reference

/-!
For a subround it is enough to locate each original band as a
contiguous interval of its own signed piece. Derive the numbering,
the padding, the common code on whole pieces and the opening.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open BandCode Runs Boxes Register Schedule.Sheet

namespace Mounting
variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {n k r j : Nat}
    {bands : Row → List Band} {rows : List Row} {code : List BandEntry}

def Located (bands : Row → List Band) (ps : Chain) (rows : List Row) : Prop :=
  ∃ full : Row → Band → Word,
    (∀ y ∈ rows, ∀ b ∈ bands y, ∃ l r, full y b = l ++ b.word ++ r) ∧
    let used := (rows.flatMap (fun y => (bands y).map (full y))).map blockKey
    used.Nodup ∧ used ⊆ ps.map blockKey

def Same (bands : Row → List Band) (out : Int → Int) (r : Nat) (code : List BandEntry)
    (rows : List Row) : Prop :=
  ∀ y ∈ rows, Working out (visit y) (bands y) ∧ (bands y).length = r ∧
    pack (visit y) (bands y) = code

private theorem indices (rows : List Row) (j : Nat) :
    ∃ atRow : Nat → Row, (List.range' j rows.length).map atRow = rows := by
  refine ⟨fun i => rows[i-j]?.getD ([],0), List.ext_getElem (by simp) ?_⟩
  intro i hi hj
  rw [List.getElem_map,List.getElem_range']
  simp [List.getElem?_eq_getElem hj]

theorem start (real : Scan.Pieces ps) (bound : ps.flatten.length ≤ n)
    (stock : (ps.flatMap bonds).Perm (fixed ++ (rows.map visit).flatMap (openings out)))
    (active : rows ≠ []) (room : j + rows.length ≤ k)
    (common : Same bands out r code rows) (place : Located bands ps rows) :
    ∃ row : Nat → Word, let ids := List.range' j rows.length
                       ids.map row = rows.map visit ∧
                       Start n k r (List.range j) ps fixed ids out row := by
  let ids := List.range' j rows.length
  obtain ⟨atRow,eq⟩ := indices rows j
  have inside (i : Nat) (m : i ∈ ids) : atRow i ∈ rows :=
    eq ▸ List.mem_map_of_mem (f := atRow) m
  let row := visit ∘ atRow
  have names : ids.map row = rows.map visit := by rw [← eq, List.map_map]
  refine ⟨row,names,?_,bound,?_,?_⟩
  · intro empty
    exact active (by rw [← eq,empty];rfl)
  · rw [List.range'_eq_map_range,← List.range_add]
    exact List.range_sublist.mpr room
  obtain ⟨full,loc,nd,sub⟩ := place
  obtain ⟨bs,ok⟩ := located (ids := ids) (out := out) (row := row) (bs := bands ∘ atRow)
    (full := full ∘ atRow) (fun i m => (common _ (inside i m)).1) (fun i m => loc _ (inside i m))
  have keys : ids.flatMap (fun i => (bs i).map Band.word) =
      rows.flatMap (fun y => (bands y).map (full y)) := by
    rw [← eq,List.flatMap_map]
    exact congrArg List.flatten (List.map_congr_left (fun i m => (ok i m).2.2.2))
  have equal (i : Nat) (m : i ∈ ids) : pack (row i) (bs i) = code :=
    (ok i m).2.2.1.trans (common _ (inside i m)).2.2
  exact opening_of_bands real (by rw [names];exact stock) bs
    (fun i m => (ok i m).2.1.trans (common _ (inside i m)).2.1)
    (fun i m => (ok i m).1) (fun i mi j mj => (equal i mi).trans (equal j mj).symm)
    (by rw [keys];exact nd) (by rw [keys];exact sub)

end Mounting
end BurntLimit.Rate
