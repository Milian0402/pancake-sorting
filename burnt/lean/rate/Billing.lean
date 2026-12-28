import rate.StaticGroups
import rate.PhysicalSeries

/-!
Derive the static presentations from the working bands on the real
pieces at the start of each subround. The rows may be rearranged in
any order. The ledger passed to each successive book is derived from
the remaining ordered groups.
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
variable {ws : Chain}

include z in
theorem charges (perm : ws.Perm (rows.map visit)) :
    q.visits = ws.flatten.length + (payload todo).flatten.flatten.length ∧
    q.cuts.Perm (ws.flatMap (openings a.out) ++ openings a.out (payload todo).flatten.flatten) ∧
    q.made.Perm (ws.flatMap (internal a.out) ++ built a.out (payload todo)) := by
  have cut : openings a.out (payload (rows :: todo)).flatten.flatten =
      (rows.map visit).flatMap (openings a.out) ++ openings a.out (payload todo).flatten.flatten := by
    have aux (ws : Chain) : openings a.out ws.flatten = ws.flatMap (openings a.out) := by
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        rw [List.flatten_cons,List.flatMap_cons,← ih]
        exact List.flatMap_append
    rw [← aux]
    simp [payload,List.flatten_flatten,Function.comp_def,openings]
    rfl
  have make : built a.out (payload (rows :: todo)) =
      (rows.map visit).flatMap (internal a.out) ++ built a.out (payload todo) := by
    simp [built,payload,List.flatMap_map,visit]
  have bill := z.visits
  rw [perm.flatten.length_eq]
  refine ⟨?_,z.cuts.trans ((List.Perm.of_eq cut).trans ((perm.symm.flatMap_right _).append_right _)),
    z.made.trans ((List.Perm.of_eq make).trans ((perm.symm.flatMap_right _).append_right _))⟩
  rw [bill]
  simp [payload,List.flatten_flatten,List.map_map,Function.comp_def,visit]

def One (r : Nat) (z : Checkpoint p fixed done (rows::todo) q bnd) :=
  ∃ (other : Edges) (ids : List Nat) (row : Nat → Word),
    Start xs.length rows.length r [] z.pieces other ids a.out row ∧
    (ids.map row).Perm (rows.map visit)

theorem one (legal : One r z) : Minor r z := by
  obtain ⟨other,ids,row,start,perm⟩ := legal
  obtain ⟨B,part,es,origin,rs,dir,time,o,u,_⟩ := start.compile
    (payload todo).flatten.flatten.length (openings a.out (payload todo).flatten.flatten)
      (built a.out (payload todo))
  obtain ⟨v,cuts,made⟩ := charges z perm
  refine ⟨B,part,by rw [es];simpa using perm.length_eq,origin,?_,time,
    List.Perm.of_eq o,List.Perm.of_eq u⟩
  constructor
  · rw [time,es,rs];exact v
  · rw [Book.opened,dir,rs,es,o];exact cuts
  · rw [Book.created,dir,rs,es,u];exact made

def Many (r : Nat) (z : Checkpoint p fixed done (rows::todo) q bnd)
    (seed : Scan.Links) : Prop :=
  ∃ t ≤ rounds h, ∃ ws, ws.Perm (rows.map visit) ∧
    Rounds xs.length rows.length r a.out [] (fuse seed z.pieces) ws t

theorem many (legal : Many r z seed) : Packed r z seed := by
  obtain ⟨t,cap,ws,perm,exec⟩ := legal
  obtain ⟨B,Q,plan,origin,owed,late⟩ := exec.compile (payload todo).flatten.flatten.length
    (openings a.out (payload todo).flatten.flatten) (built a.out (payload todo))
  rw [perm.length_eq,List.length_map] at plan
  obtain ⟨v,cuts,made⟩ := charges z perm
  refine ⟨B,t,Q,origin,cap,plan,⟨v.trans owed.time,cuts.trans owed.openCuts,
    made.trans owed.contacts⟩,?_⟩
  intro f m
  obtain ⟨t,c,d⟩ := late f m
  exact ⟨t,List.Perm.of_eq c,List.Perm.of_eq d⟩

def Frozen (r : Nat) (z : Checkpoint p fixed done (rows::todo) q bnd) : Prop :=
  ∃ (D : Freezing.Data h (groupLimit h) rows.length r) (S : Signals),
    D.ground = Permanent.graph fixed ∧ D.good = z.good ∧
    ∃ B : Boards xs.length D S, ∀ v, ∀ m : v ∈ draw D.ws,
      ∀ seed : Scan.Links, seed.Sublist D.good →
        (∀ e ∈ seed, D.unmarked v e) → Freezing.Clear (B v m) seed → Many r z seed

def Physical (p : Display s)
    (fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst)) : Prop :=
  ∀ done rows todo q bnd, ∀ z : Checkpoint p fixed done (rows::todo) q bnd,
  ∀ r, 0 < r → r ≤ 2*h → ∀ action : Word,
    (∀ y ∈ rows, (p.bands y).length = r ∧
      ∃ u, Run a.out (visit y) (display (p.bands y)) u ∧ gaps u = action) →
    (rows.length*h^2*groupLimit h < xs.length → One r z) ∧
    (xs.length ≤ rows.length*h^2*groupLimit h → Frozen r z)

theorem Physical.exhibits (ok : p.Physical fixed) : p.Exhibits fixed := by
  intro done rows todo q bnd z r hr rh action play
  obtain ⟨single,full⟩ := ok done rows todo q bnd z r hr rh action play
  refine ⟨fun small => one z (single small),?_⟩
  intro big
  obtain ⟨D,S,ground,links,B,work⟩ := full big
  exact ⟨D,S,ground,links,B,fun v m seed sub fresh clear =>
    many z (work v m seed sub fresh clear)⟩

end Sheet.Display
end Schedule
end BurntLimit.Rate
