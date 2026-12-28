import rate.Realization

/-!
Each current edge and each proposed contact of the next group is
already present in the permanent graph. The group ordering changes
the partition into old cuts and completed rows but cannot add any
other kind of edge to the stock of unfused pieces.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Supports

theorem Permanent.unit {before : Chain} {out : Int → Int} {bs : Group}
    (fixed : Permanent.Plan before out bs) {x y : Int}
    (hit : (x,y) ∈ before.flatMap bonds ++ built out bs) :
    (Permanent.graph fixed).Route x.natAbs y.natAbs 1 [] := by
  have inv : (-y,-x) ∈ before.flatMap bonds ++ built out bs := by
    rcases List.mem_append.mp hit with cut | contact
    · obtain ⟨w,m,edge⟩ := List.mem_flatMap.mp cut
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨w,m,Fragments.swap edge⟩)
    · apply List.mem_append_right
      exact Supports.flip_edge (out := out) (bs := bs) (c := true) (x := -x)
        (by rw [Int.neg_neg];exact contact)
  exact .old (Permanent.edge fixed hit) (by simpa using Permanent.edge fixed inv)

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
    {U : Edges}

theorem inventory_graph (stock : (z.pieces.flatMap bonds).Perm (U ++ Mounting.cuts a.out rows)) :
    ∀ x y, (x,y) ∈ U ++ Mounting.joins a.out rows ++ Mounting.cuts a.out rows →
      (Permanent.graph fixed).Route x.natAbs y.natAbs 1 [] := by
  have groups : p.groups.flatten.Perm s.retained := byType_perm p.tag s.retained
  rw [z.split,List.flatten_append] at groups
  have blocks : (payload done ++ payload (rows::todo)).Perm (s.retained.map Prod.fst) := by
    rw [payload,payload,← List.map_append]
    exact groups.map _
  have orig := blocks.flatten.flatten.flatMap_right (fun i => bond (a.out i) (-a.out (-i)))
  rw [List.flatten_append,List.flatten_append,List.flatMap_append] at orig
  have opened : (openings a.out (payload done).flatten.flatten ++
      openings a.out (payload (rows::todo)).flatten.flatten).Perm
      (openings a.out (s.retained.map Prod.fst).flatten.flatten) := orig
  have past := blocks.flatMap_right (fun b => internal a.out b.flatten)
  rw [List.flatMap_append] at past
  have made : (built a.out (payload done) ++ built a.out (payload (rows::todo))).Perm
      (built a.out (s.retained.map Prod.fst)) := past
  have plan : built a.out (payload (rows::todo)) =
      Mounting.joins a.out rows ++ built a.out (payload todo) := by
    simp [built,payload,Mounting.joins,List.flatMap_map,visit]
  have prior : z.pieces.flatMap bonds ⊆
      s.layout.before.flatMap bonds ++ built a.out (s.retained.map Prod.fst) := by
    intro e me
    rcases List.mem_append.mp (z.stock.subset me) with h|m
    · rcases List.mem_append.mp h with old|done
      · exact List.mem_append_left _ (s.inventory.symm.subset (List.mem_append_left _ old))
      · exact List.mem_append_right _ (made.subset (List.mem_append_left _ done))
    · have orig := opened.subset (List.mem_append_right _ (z.cuts.subset m))
      exact List.mem_append_left _ (s.inventory.symm.subset (List.mem_append_right _ orig))
  intro i j m
  apply Permanent.unit fixed
  rcases List.mem_append.mp m with used | cut
  · rcases List.mem_append.mp used with old | new
    · exact prior (stock.symm.subset (List.mem_append_left _ old))
    · rw [plan] at made
      exact List.mem_append_right _ (made.subset
        (List.mem_append_right _ (List.mem_append_left _ new)))
  · exact prior (stock.symm.subset (List.mem_append_right _ cut))

end Sheet.Display
end Schedule
end BurntLimit.Rate
