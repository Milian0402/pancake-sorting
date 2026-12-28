import rate.Realization

/-!
Grouping by band code refines the order on classes. At a checkpoint
only the current class can have members on both sides of the split.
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

theorem slice_order (p : Display s) :
    p.groups.Pairwise (fun left right => ∀ x ∈ left, ∀ y ∈ right,
      s.color x.2 ≤ s.color y.2) := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ (groupTypes_order _)
  intro u v le x mx y my
  change (p.tag x).cls ≤ (p.tag y).cls
  rw [beq_iff_eq.mp (List.mem_filter.mp mx).2,beq_iff_eq.mp (List.mem_filter.mp my).2]
  exact le

include z in
theorem same_slice (my : y ∈ rows) :
    (∀ w ∈ payload done, ∃ i, (w,i) ∈ s.retained ∧ s.color i ≤ s.color y.2) ∧
    (∀ w ∈ payload (rows::todo), ∃ i, (w,i) ∈ s.retained ∧ s.color y.2 ≤ s.color i) := by
  have order := p.slice_order
  rw [z.split] at order
  obtain ⟨_,rest,before⟩ := List.pairwise_append.mp order
  have after := (List.pairwise_cons.mp rest).1
  have kept := byType_perm p.tag s.retained
  change p.groups.flatten.Perm s.retained at kept
  rw [z.split,List.flatten_append] at kept
  constructor
  · intro w m
    obtain ⟨⟨u,i⟩,mi,rfl⟩ := List.mem_map.mp m
    refine ⟨i,kept.subset (List.mem_append_left _ mi),?_⟩
    obtain ⟨xs,mxs,hit⟩ := List.mem_flatten.mp mi
    exact before _ mxs _ (.head _) _ hit y my
  · intro w m
    obtain ⟨⟨u,i⟩,mi,rfl⟩ := List.mem_map.mp m
    refine ⟨i,kept.subset (List.mem_append_right _ mi),?_⟩
    obtain ⟨xs,mxs,hit⟩ := List.mem_flatten.mp mi
    rcases List.mem_cons.mp mxs with rfl|later
    · have here : xs ∈ p.groups := by rw [z.split];exact List.mem_append_right _ (.head _)
      exact Nat.le_of_eq (congrArg BandType.cls ((p.uniform here).same _ my _ hit))
    · exact after _ later _ my _ hit

end Sheet.Display
end Schedule
end BurntLimit.Rate
