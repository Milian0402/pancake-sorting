import rate.BlockPlay

/-! Cancel the common row contacts before assigning history tags to seams. -/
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
    (z : Checkpoint p fixed done (rows::todo) q bnd)
open Register Freezing Clocks

open Mounting
variable {r : Nat} {code : List BandEntry}

variable {y : Row} {w : Word} {u v : Int}

theorem block_live (m : y ∈ s.retained) : y.1 ⊆ x.live := by
  obtain ⟨hi,_,eq⟩ := index_of_row m
  intro w mw
  apply d.rows.subset
  rw [← s.split,← List.flatten_flatten]
  exact List.mem_flatten.mpr ⟨_,List.getElem_mem hi,eq.symm ▸ mw⟩

theorem row_old (m : y ∈ s.retained) (mw : w ∈ y.1)
    (edge : (-u,v) ∈ openings a.out w ++ internal a.out w) :
    Route g.frame (vertex (boundary l.pieces) u) (vertex (boundary l.pieces) v) 1 [] := by
  have hw := block_live m mw
  have e : (-u,v) ∈ Rate.cuts a x ++ contacts a x := by
    rcases List.mem_append.mp edge with mem|mem
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,hw,mem⟩)
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hw,mem⟩)
  exact .old (base_edge g e).1 (base_edge g e).2

theorem surviving_seams (s : Sheet l g bounds d c) :
    s.blocks.flatMap (bridges a.out) ⊆ both (connections (label ds) hs) := by
  have stock : s.blocks.flatten.Perm x.live := by
    rw [Sheet.blocks,List.flatten_flatten,s.split]
    exact d.rows
  have ne (b : Chain) (mb : b ∈ s.blocks) : b.flatten ≠ [] := by
    obtain ⟨w,mw⟩ := List.exists_mem_of_ne_nil _ (s.short _ mb).1
    have live := stock.subset (List.mem_flatten.mpr ⟨_,mb,mw⟩)
    obtain ⟨z,mz⟩ := List.exists_mem_of_ne_nil _ (x.short w live).1
    exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨_,mw,mz⟩)
  obtain ⟨lost,p,_⟩ := skipped a.out d.live s.split (drop := []) (keep := s.blocks)
    (List.Perm.refl _) ne
  have rhs := (assembled a.out d.paths d.cycles).trans
    ((d.rows.flatMap_right _).append d.paired)
  have lhs := p.trans (((roll_all a.out s.blocks).trans
    ((stock.flatMap_right _).append_right _)).append_right lost)
  rw [List.append_assoc] at lhs
  exact (List.subset_append_left _ lost).trans
    ((List.perm_append_left_iff _).mp (lhs.symm.trans rhs)).subset

theorem seam_route (m : y ∈ s.retained) (hit : (-u,v) ∈ bridges a.out y.1) :
    ∃ e ∈ hs, ((label ds e.1 = u ∧ label ds e.2 = v) ∨ (label ds e.1 = v ∧ label ds e.2 = u)) ∧
      Route g.frame (vertex (boundary l.pieces) u) (vertex (boundary l.pieces) v) 1 [e] := by
  obtain ⟨hi,_,eq⟩ := index_of_row m
  have join := surviving_seams s (List.mem_flatMap.mpr ⟨_,List.getElem_mem hi,eq.symm ▸ hit⟩)
  obtain ⟨e,mem,side⟩ := List.mem_flatMap.mp join
  obtain ⟨⟨j,k⟩,mz,rfl⟩ := List.mem_map.mp mem
  have left : g.frame.item j = vertex (boundary l.pieces) (label ds j) :=
    if_pos (bounds _ mz).1
  have right : g.frame.item k = vertex (boundary l.pieces) (label ds k) :=
    if_pos (bounds _ mz).2
  simp [PhaseRows.both,bond] at side
  refine ⟨_,mz,?_⟩
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨.inl ⟨rfl,rfl⟩,by rw [← left,← right]; exact .added _ _⟩
  · exact ⟨.inr ⟨rfl,rfl⟩,by rw [← left,← right]; exact .backward _ _⟩

end Sheet.Display
end Schedule
end BurntLimit.Rate
