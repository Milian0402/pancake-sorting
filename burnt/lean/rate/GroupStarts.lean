import rate.Automatic

/-!
Every group now requires a single placement on the original pieces.
For a large group supply the local matchings before choosing the seams.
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

open Mounting
variable {r : Nat} {code : List BandEntry}

def Provisional (r : Nat) (z : Checkpoint p fixed done (rows::todo) q bnd) : Prop :=
  ∃ (other : Edges) (D : Freezing.Data h (groupLimit h) rows.length r)
      (S : Signals),
    (z.pieces.flatMap bonds).Perm (other ++ Mounting.cuts a.out rows) ∧
    D.ground = Permanent.graph fixed ∧ D.good = z.good ∧
    ∃ B : Boards xs.length D S, ∀ v, ∀ m : v ∈ draw D.ws,
      Anchored (B v m) a.out other p.bands rows

theorem Provisional.sites (eq : Same p.bands a.out r code rows)
    (place : Located p.bands z.pieces rows) (before : Provisional r z) :
    Sites r z := by
  obtain ⟨other,D,S,stock,ground,links,B,work⟩ := before
  refine ⟨D,S,ground,links,B,?_⟩
  intro v m seed sub _ clear rest inv
  have within : seed.Sublist z.good := links ▸ sub
  exact automatic z.real (within.trans z.part) stock eq place (work v m) clear inv

def GroupStarts (p : Display s)
    (fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst)) : Prop :=
  ∀ done rows todo q bnd, ∀ z : Checkpoint p fixed done (rows::todo) q bnd,
  ∀ r, 0 < r → r ≤ 2*h → (∀ y ∈ rows, (p.bands y).length = r) →
    Located p.bands z.pieces rows ∧
    (xs.length ≤ rows.length*h^2*groupLimit h → Provisional r z)

theorem GroupStarts.places (loc : p.GroupStarts fixed) : p.Places fixed := by
  intro done rows todo q bnd z r hr rh arity
  have member : rows ∈ p.groups := by rw [z.split];exact List.mem_append_right _ (.head _)
  have U := p.uniform member
  obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ U.live
  have eq : Same p.bands a.out r (p.tag x).entries rows :=
    fun y m => ⟨p.work y (U.used m),arity y m,congrArg BandType.entries (U.same _ m _ mx)⟩
  obtain ⟨place,work⟩ := loc _ _ _ _ _ z r hr rh arity
  exact ⟨fun _ => place,fun big => Provisional.sites z eq place (work big)⟩

end Sheet.Display
end Schedule
end BurntLimit.Rate
