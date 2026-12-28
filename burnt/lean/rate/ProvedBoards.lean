import rate.PhysicalBoards
import rate.InventoryGraph

/-! Construct the large-group data for any placement on a labelled stack. -/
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

def Placed (p : Display s)
    (fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst)) : Prop :=
  ∀ done rows todo q bnd, ∀ z : Checkpoint p fixed done (rows::todo) q bnd,
    Located p.bands z.pieces rows

theorem provisional (labels : xs.map Int.natAbs ⊆ List.range' 1 xs.length)
    (arity : ∀ y ∈ rows, (p.bands y).length = r)
    (place : Located p.bands z.pieces rows) : Provisional r z := by
  have member : rows ∈ p.groups := by rw [z.split];exact List.mem_append_right _ (.head _)
  have U := p.uniform member
  obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ U.live
  have eq : Same p.bands a.out r (p.tag x).entries rows :=
    fun y m => ⟨p.work y (U.used m),arity y m,congrArg BandType.entries (U.same _ m _ mx)⟩
  have len := fun y m => (s.data (z := y) (U.used m)).1
  obtain ⟨H⟩ := holders place
  obtain ⟨real,_,other,stock⟩ := plain_stock z
  have graph := inventory_graph z stock
  obtain ⟨D,gnd,links,⟨I⟩⟩ := indexed real H eq len graph z.part z.once z.safe
  have inside : z.pieces.flatten.map Int.natAbs ⊆ List.range' 1 xs.length :=
    by rw [z.stack];exact List.Subset.trans z.names.subset labels
  obtain ⟨S,rest⟩ := board real H stock eq inside I (by rw [links];exact z.part)
    (by rw [links];exact z.once) (by rw [gnd];exact graph)
  exact ⟨other,D,S,stock,gnd,links,rest⟩

theorem Placed.starts (labels : xs.map Int.natAbs ⊆ List.range' 1 xs.length)
    (place : p.Placed fixed) : p.GroupStarts fixed := by
  intro done rows todo q bnd z r _ _ arity
  have atStart := place _ _ _ _ _ z
  exact ⟨atStart,fun _ => provisional z labels arity atStart⟩

end Sheet.Display
end Schedule
end BurntLimit.Rate
