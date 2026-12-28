import rate.AtColor

/-! Deleting all other blocks of the active class keeps every piece used by this one. -/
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

variable {y : Row} {w : Word} {j : Int}

theorem shield (my : y ∈ rows) (mw : w ∈ z.pieces)
    (mj : j ∈ slotsOf a.out y.1) (wj : j.natAbs ∈ w.map Int.natAbs) :
    bonds w ⊆ bare s y := by
  have perm : p.groups.flatten.Perm s.retained := byType_perm p.tag s.retained
  rw [z.split,List.flatten_append] at perm
  have indexed : (s.blocks.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have nd : s.retained.Nodup :=
    List.filter_sublist.nodup (indexed.of_map _ (fun a b ne eq => ne (by rw [eq])))
  have sep := (List.nodup_append.mp (perm.symm.nodup nd)).2.2
  have order := p.slice_order
  rw [z.split] at order
  obtain ⟨_,later,first⟩ := List.pairwise_append.mp order
  rintro ⟨i,k⟩ e
  have step {u : Row} (m : u ∈ s.retained) (same : s.color u.2 = s.color y.2)
      (slot : -i ∈ slotsOf a.out u.1) : y = u :=
    same_block z my m same mw mj slot wj (by rw [Int.natAbs_neg];exact (Holders.ends e).1)
  rcases List.mem_append.mp (z.stock.subset (List.mem_flatMap.mpr ⟨_,mw,e⟩)) with prev|rest
  · rcases List.mem_append.mp prev with baseEdge|contact
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ baseEdge))
    obtain ⟨u,mu,hit⟩ := List.mem_flatMap.mp contact
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mu
    have mem := perm.subset (List.mem_append_left _ mv)
    obtain ⟨xs,mxs,inxs⟩ := List.mem_flatten.mp mv

    have lt : s.color v.2 < s.color y.2 := by
      apply Nat.lt_of_le_of_ne (first _ mxs _ (.head _) _ inxs _ my)
      intro eq
      have slot := (row_ports a.out (visit v) (s.data mem).2.1).symm.subset
        (List.mem_append_left _ (List.mem_map_of_mem hit))
      exact sep v mv y (List.mem_append_left _ my) (step mem eq slot).symm
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem (List.mem_filter.mpr
        ⟨mem,decide_eq_true lt⟩),hit⟩)))
  have cuts' (ws : Group) : openings a.out ws.flatten.flatten =
      ws.flatMap (fun w => openings a.out w.flatten) := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.flatten_cons,List.flatten_append,List.flatMap_cons,← ih]
      exact List.flatMap_append
  have act := z.cuts.subset rest
  rw [cuts'] at act
  obtain ⟨u,mu,hit⟩ := List.mem_flatMap.mp act
  obtain ⟨i,mem,le⟩ := (same_slice z my).2 u mu
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · have same := step mem eq.symm (List.mem_map_of_mem hit)
    exact List.mem_append_right _ (by rw [same];exact hit)
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,decide_eq_true lt⟩),hit⟩))

end Sheet.Display
end Schedule
end BurntLimit.Rate
