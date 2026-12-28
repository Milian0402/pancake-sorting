import rate.EndRestart
import rate.Boards

/-!
Large groups from provisional slot matchings and static presentations
of the separated subrounds. Derive a common deletion diagram for each
draw, a physical reset and a protected continuation on the real pieces.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Supports
namespace Schedule
variable {xs ys : Word} {h i j N : Nat} {red blue E F base more kept : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {x : Trim a} {y : Trim b} {ds la lb : Word}
    {hs : History} {c : Int → Nat} {gs : List Group}
    {l : Displayed xs x more base kept} {g : Graph x (boundary l.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    {d : x.Routing (connections (label ds) hs)}

open BandCode Runs
namespace Sheet.Display
variable {s : Sheet l g bounds d c} (p : Display s)
    (fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst))
    {rows : List Row} {done todo : List (List Row)} {q : Point} {bnd : Nat}

open Register
variable {p : Display s} {fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst)}
    (z : Checkpoint p fixed done (rows::todo) q bnd)
    {r : Nat} {u : Point} {ps : Chain} {seed : Scan.Links}

open Freezing Clocks

def Packed (r : Nat) (z : Checkpoint p fixed done (rows::todo) q bnd)
    (seed : Scan.Links) : Prop :=
  ∃ (B : Book) (t : Nat) (Q : Layer),
    B.origin = fuse seed z.pieces ∧ t ≤ rounds h ∧
    Series xs.length rows.length r [] B t rows.length Q ∧
    Due B q.visits q.cuts q.made ∧ ∀ y ∈ Q.states, Pending a.out todo (Q.atState y)

def Major (r : Nat) (z : Checkpoint p fixed done (rows::todo) q bnd) : Prop :=
  ∃ (D : Freezing.Data h (groupLimit h) rows.length r) (S : Signals),
    D.ground = Permanent.graph fixed ∧ D.good = z.good ∧
    ∃ B : Boards xs.length D S, ∀ v, ∀ m : v ∈ draw D.ws,
      ∀ seed : Scan.Links, seed.Sublist D.good →
        (∀ e ∈ seed, D.unmarked v e) → Freezing.Clear (B v m) seed → Packed r z seed

theorem restart (scale : ScaleOK xs.length h (groupLimit h)) (hr : 0 < r) (rh : r ≤ 2*h)
    (large : xs.length ≤ rows.length*h^2*groupLimit h) (major : Major r z) :
    ∃ F : Survey xs.length h (groupLimit h) rows.length r, ∀ v ∈ draw F.wheels,
      ∃ (pieces : List Word) (t : Nat) (Q : Layer),
        pieces.flatten = q.stack ∧ pieces.length ≤ 1+bnd+F.opened v ∧ t ≤ rounds h ∧
        Q.size ≤ xs.length ∧ Session xs.length rows.length h r (rack r) t rows.length
          (resetLayer q pieces) Q ∧ Exposes h (groupLimit h) rows.length Q
          (fun u => Nonempty (Checkpoint p fixed (done ++ [rows]) todo u rows.length)) := by
  obtain ⟨D,S,ground,links,roads,present⟩ := major
  have hp := Nat.lt_of_lt_of_le (by decide : 0 < 4) scale.hh
  let P := roads.study
  refine ⟨survey hp P,?_⟩
  intro v m
  change v ∈ draw D.ws at m
  let G := P v m
  have sub : G.frozen.Sublist D.good := List.filter_sublist
  obtain ⟨B,t,Q,origin,cap,plan,owed,pending⟩ :=
    present v m G.frozen sub G.avoids_marks (roads.clear v m)
  have joined : (D.instrument S).good = z.good := links
  obtain ⟨eq,_,len⟩ := G.fused z.real (joined.symm ▸ z.part) (joined.symm ▸ z.cost)
  have safe : D.ground.Safe (girth h (groupLimit h)) G.frozen := G.safe
  rw [ground] at safe
  obtain ⟨size,run⟩ := plan.big owed scale hr rh large
  refine ⟨B.origin,t,Q,?_,?_,cap,size,run,terminal z plan owed origin
    (sub.trans (links.symm ▸ z.part)) safe pending⟩
  · rw [origin,eq,z.stack]
  · change B.origin.length ≤ 1+bnd+Freezing.charge P v
    change v ∈ draw (D.instrument S).ws at m
    rw [Freezing.charge,dif_pos m,origin]
    exact len

end Sheet.Display
end Schedule
end BurntLimit.Rate
