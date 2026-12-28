import rate.Billing

/-!
Expose the current rows in the physical stock. The other bonds can
include frozen seams without displacing any requested opening.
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
    (z : Checkpoint p fixed done (rows::todo) q bnd)
open Register Freezing Clocks

theorem plain_stock :
    Scan.Pieces z.pieces ∧ z.pieces.flatten.length ≤ xs.length ∧
    ∃ other : Edges, (z.pieces.flatMap bonds).Perm
      (other ++ (rows.map visit).flatMap (openings a.out)) := by
  obtain ⟨_,cuts,_⟩ := charges z (List.Perm.refl (rows.map visit))
  have inv := z.stock.trans ((cuts.trans List.perm_append_comm).append_left _)
  rw [← List.append_assoc] at inv
  refine ⟨z.real,?_,_,inv⟩
  have eq := z.names.length_eq
  rw [List.length_map,List.length_map] at eq
  rw [z.stack]
  exact Nat.le_of_eq eq

theorem current_stock (seed : Scan.Links) (sub : seed.Sublist z.good) :
    Scan.Pieces (fuse seed z.pieces) ∧ (fuse seed z.pieces).flatten.length ≤ xs.length ∧
    ∃ other : Edges, ((fuse seed z.pieces).flatMap bonds).Perm
      (other ++ (rows.map visit).flatMap (openings a.out)) := by
  obtain ⟨p,size,other,inv⟩ := plain_stock z
  obtain ⟨eq,ok,_⟩ := fuse_spec seed p
  have pm := (Scan.fused_inventory p (sub.trans z.part)).trans List.perm_append_comm
  have ready := pm.trans (inv.append_left _)
  rw [← List.append_assoc] at ready
  exact ⟨ok,by rw [eq]; exact size,_,ready⟩

end Sheet.Display
end Schedule
end BurntLimit.Rate
