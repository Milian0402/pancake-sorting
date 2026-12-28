import rate.SameSlice

/-!
Every nonpermanent physical edge belongs to a retained block.
Outside the active class its state is determined by the class order.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Supports
namespace Schedule
variable {xs : Word} {h : Nat} {red E base more kept : Edges}
    {a : Roster red E h} {x : Trim a} {ds : Word}
    {hs : History} {c : Int → Nat}
    {l : Displayed xs x more base kept} {g : Graph x (boundary l.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    {d : x.Routing (connections (label ds) hs)}

open BandCode Runs
namespace Sheet.Display
variable {s : Sheet l g bounds d c} {p : Display s}
    {fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst)}
    {rows : List Row} {done todo : List (List Row)} {q : Point} {bnd : Nat}
    (z : Checkpoint p fixed done (rows::todo) q bnd) {y : Row}

theorem supported (s : Sheet l g bounds d c) {i : Nat} (hi : i < s.blocks.length)
    {x : Int} (m : x ∈ slotsOf a.out s.blocks[i]) : x ∈ boundary l.pieces :=
  (packed l s.split s.short).on_subset hi m

private theorem slot_index {w : Chain} {i : Nat} (m : (w,i) ∈ s.retained) :
    ∃ hi : i < s.blocks.length, s.skip i = false ∧ s.blocks[i] = w := by
  obtain ⟨index,kept⟩ := List.mem_filter.mp m
  have pos := List.mem_zipIdx index
  simp only [Nat.zero_add,Nat.sub_zero] at pos
  exact ⟨pos.2.1,by simpa using kept,pos.2.2.symm⟩

private theorem by_block (out : Int → Int) (ws : Group) :
    openings out ws.flatten.flatten = ws.flatMap (fun w => openings out w.flatten) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatten_cons,List.flatten_append,List.flatMap_cons,← ih]
    exact List.flatMap_append

include z in
theorem edge_class (my : y ∈ rows) {u v : Int} (hit : (-u,v) ∈ z.pieces.flatMap bonds)
    (away : (-u,v) ∉ base ++ both kept) :
    ∃ i, ∃ hi : i < s.blocks.length, s.skip i = false ∧
      u ∈ slotsOf a.out s.blocks[i] ∧ v ∈ slotsOf a.out s.blocks[i] ∧
      (s.color i = s.color y.2 ∨
        (-u,v) ∈ Supports.edges a.out (decide (s.color i < s.color y.2)) s.blocks[i]) := by
  obtain ⟨past,future⟩ := same_slice z my
  rcases List.mem_append.mp (z.stock.subset hit) with old|cut
  · obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp ((List.mem_append.mp old).resolve_left away)
    obtain ⟨i,mem,le⟩ := past w mw
    obtain ⟨hi,live,eq⟩ := slot_index mem
    have now : (-u,v) ∈ Supports.edges a.out true w := e
    obtain ⟨left,right⟩ := Supports.present now
    refine ⟨i,hi,live,?_⟩
    rw [eq]
    refine ⟨left,right,?_⟩
    rcases Nat.eq_or_lt_of_le le with h|h
    · exact .inl h
    · exact .inr (by rw [decide_eq_true h];exact now)
  · have openAt := z.cuts.subset cut
    rw [by_block] at openAt
    obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp openAt
    obtain ⟨i,mem,le⟩ := future w mw
    obtain ⟨hi,live,eq⟩ := slot_index mem
    have now : (-u,v) ∈ Supports.edges a.out false w := e
    obtain ⟨left,right⟩ := Supports.present now
    refine ⟨i,hi,live,?_⟩
    rw [eq]
    exact ⟨left,right,.inr (by rw [decide_eq_false (Nat.not_lt.mpr le)];exact now)⟩

end Sheet.Display
end Schedule
end BurntLimit.Rate
