import rate.ProjectOutside

/-!
Read a live row's refined time from the block that owns its entry.
Distinct entry classes retain their original order.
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

theorem refine_time (s : Sheet l g bounds d c) :
    ∃ τ : Word → Nat,
      (∀ i, ∀ hi : i < s.blocks.length, ∀ w ∈ s.blocks[i], τ w = s.color i) ∧
      (∀ u ∈ x.live, ∀ v ∈ x.live, c (entry a.out u) < c (entry a.out v) → τ u < τ v) := by
  let τ := fun w => s.color (Supports.owner a.out s.blocks (entry a.out w))
  have all : s.blocks.flatten.Perm x.live := by
    rw [Sheet.blocks,List.flatten_flatten,s.split]
    exact d.rows
  have slot {i : Nat} (hi : i < s.blocks.length) {w : Word} (mw : w ∈ s.blocks[i]) :
      entry a.out w ∈ slotsOf a.out s.blocks[i] := by
    have live := all.subset (List.mem_flatten.mpr ⟨_,List.getElem_mem hi,mw⟩)
    exact included_slot (y := (s.blocks[i],i)) mw
      ((row_ports a.out w (x.short _ live).1).symm.subset (List.mem_append_right _ (.head _)))
  have time (i : Nat) (hi : i < s.blocks.length) (w : Word) (mw : w ∈ s.blocks[i]) :
      τ w = s.color i := congrArg s.color
        (Supports.located (packed l s.split s.short).clean hi (slot hi mw))
  have find (w : Word) (mw : w ∈ x.live) : ∃ i, ∃ hi : i < s.blocks.length, w ∈ s.blocks[i] := by
    obtain ⟨b,mb,member⟩ := List.mem_flatten.mp (all.symm.subset mw)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mb
    exact ⟨i,hi,member⟩
  refine ⟨τ,time,?_⟩
  intro u mu v mv lt
  obtain ⟨i,hi,left⟩ := find u mu
  obtain ⟨j,hj,right⟩ := find v mv
  rw [time i hi u left,time j hj v right]
  exact s.earlier hi hj (slot hi left) (slot hj right) lt

end Sheet.Display
end Schedule
end BurntLimit.Rate
