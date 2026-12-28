import rate.CurrentStock
import rate.Pictures

/-!
Pass from the locations of bands on actual pieces to the executable
presentations. No row numbers, tile table or handoff maps are given.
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

theorem single (active : rows ≠ []) (eq : Same p.bands a.out r code rows)
    (place : Located p.bands z.pieces rows) : One r z := by
  obtain ⟨real,size,other,stock⟩ := plain_stock z
  obtain ⟨row,name,ok⟩ := Mounting.start real size stock active
    (show 0 + rows.length ≤ rows.length by omega) eq place
  exact ⟨other,_,row,ok,List.Perm.of_eq name⟩

def Views (z : Checkpoint p fixed done (rows::todo) q bnd) (seed : Scan.Links) : Prop :=
  let us := fuse seed z.pieces
  ∀ other : Edges, (us.flatMap bonds).Perm (other ++ Mounting.cuts a.out rows) →
    ∃ parts : List (List Row), parts.flatten.Perm rows ∧ parts.length ≤ rounds h ∧
      Pictures p.bands a.out (us.flatten.map Int.natAbs) other parts

theorem series (active : rows ≠ []) (eq : Same p.bands a.out r code rows)
    (seed : Scan.Links) (sub : seed.Sublist z.good) (place : Views z seed) :
    Many r z seed := by
  obtain ⟨real,size,other,stock⟩ := current_stock z seed sub
  obtain ⟨parts,perm,cap,views⟩ := place other stock
  have inv := stock.trans (((perm.map visit).symm.flatMap_right _).append_left other)
  have live : parts ≠ [] := by
    intro e
    subst parts
    exact active (List.Perm.eq_nil perm.symm)
  have n : ((fuse seed z.pieces).flatten.map Int.natAbs).length ≤ xs.length := by
    simpa only [List.length_map] using size
  have a := script views live (show 0 + parts.flatten.length ≤ rows.length by rw [perm.length_eq];omega)
    n (fun y m => eq y (perm.subset m)) real (List.Perm.refl _) inv
  exact ⟨_,cap,_,perm.map visit,a.compile⟩

def Sites (r : Nat) (z : Checkpoint p fixed done (rows::todo) q bnd) : Prop :=
  ∃ (D : Freezing.Data h (groupLimit h) rows.length r) (S : Signals),
    D.ground = Permanent.graph fixed ∧ D.good = z.good ∧
    ∃ B : Boards xs.length D S, ∀ v, ∀ m : v ∈ draw D.ws,
      ∀ seed : Scan.Links, seed.Sublist D.good →
        (∀ e ∈ seed, D.unmarked v e) → Freezing.Clear (B v m) seed → Views z seed

def Places (p : Display s)
    (fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst)) : Prop :=
  ∀ done rows todo q bnd, ∀ z : Checkpoint p fixed done (rows::todo) q bnd,
  ∀ r, 0 < r → r ≤ 2*h → (∀ y ∈ rows, (p.bands y).length = r) →
    (rows.length*h^2*groupLimit h < xs.length → Located p.bands z.pieces rows) ∧
    (xs.length ≤ rows.length*h^2*groupLimit h → Sites r z)

theorem Places.physical (loc : p.Places fixed) : p.Physical fixed := by
  intro done rows todo q bnd z r hr rh action play
  have member : rows ∈ p.groups := by rw [z.split];exact List.mem_append_right _ (.head _)
  have U := p.uniform member
  obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ U.live
  have eq : Same p.bands a.out r (p.tag x).entries rows :=
    fun y m => ⟨p.work y (U.used m),(play y m).1,congrArg BandType.entries (U.same _ m _ mx)⟩
  obtain ⟨small,big⟩ := loc _ _ _ _ _ z r hr rh (fun y m => (play y m).1)
  refine ⟨fun lt => single z U.live eq (small lt),?_⟩
  intro le
  obtain ⟨D,S,ground,links,B,work⟩ := big le
  exact ⟨D,S,ground,links,B,fun v m seed sub fresh clear =>
    series z U.live eq seed (links ▸ sub) (work v m seed sub fresh clear)⟩

end Sheet.Display
end Schedule
end BurntLimit.Rate
