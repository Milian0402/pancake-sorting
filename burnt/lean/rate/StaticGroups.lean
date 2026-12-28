import rate.LargeGroup

/-!
Derive the whole recursive group protocol from static geometric
presentations. The predicate passed to the counting argument says
exactly that the physical ledger admits a checkpoint at the indicated
position of the sorted group list.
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

def At (u : Point) (b : Nat) (ks : List Nat) :=
  ∃ done todo, todo.map List.length = ks ∧ Nonempty (Checkpoint p fixed done todo u b)

def Exhibits : Prop :=
  ∀ done rows todo q bnd, ∀ z : Checkpoint p fixed done (rows::todo) q bnd,
  ∀ r, 0 < r → r ≤ 2*h → ∀ action : Word,
    (∀ y ∈ rows, (p.bands y).length = r ∧
      ∃ u, Run a.out (visit y) (display (p.bands y)) u ∧ gaps u = action) →
    (rows.length*h^2*groupLimit h < xs.length → Minor r z) ∧
    (xs.length ≤ rows.length*h^2*groupLimit h → Major r z)

theorem protocol (scale : ScaleOK xs.length h (groupLimit h)) (showing : p.Exhibits fixed) :
    Protocol xs.length h (groupLimit h) (p.At fixed) := by
  constructor
  · intro u b ok
    obtain ⟨done,todo,eq,⟨t⟩⟩ := ok
    obtain rfl := List.map_eq_nil_iff.mp eq
    exact Checkpoint.finished p fixed t
  · intro u b k ks ok small
    obtain ⟨done,todo,eq,⟨t⟩⟩ := ok
    cases todo with
    | nil => contradiction
    | cons rows todo =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      have m : rows ∈ p.groups := by rw [t.split];exact List.mem_append_right _ (.head _)
      obtain ⟨r,hr,rh,act,work⟩ := p.shared m
      have minor := (showing _ _ _ _ _ t r hr rh act work).1 small
      obtain ⟨P,Q,s,mem,src,run,after⟩ := sweep t scale.hh rh minor
      exact ⟨r,P,Q,s,rh,mem,src,run,fun _ mt => ⟨_,_,rfl,after _ mt⟩⟩
  · intro u b k ks ok large
    obtain ⟨done,todo,eq,⟨t⟩⟩ := ok
    cases todo with
    | nil => contradiction
    | cons rows todo =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      have m : rows ∈ p.groups := by rw [t.split];exact List.mem_append_right _ (.head _)
      obtain ⟨r,hr,rh,act,work⟩ := p.shared m
      have major := (showing _ _ _ _ _ t r hr rh act work).2 large
      obtain ⟨F,start⟩ := restart t scale hr rh large major
      refine ⟨r,hr,rh,F,?_⟩
      intro v mv
      obtain ⟨ps,j,Q,flat,num,few,size,run,ground,seed,after,d,pieces,reg,slots,safe,finish⟩ :=
        start v mv
      refine ⟨ps,j,Q,flat,num,few,size,run,ground,seed,after,d,pieces,reg,slots,safe,?_⟩
      intro x mx good _ sub cost nd free
      exact ⟨_,_,rfl,finish x mx good sub cost nd free⟩

theorem stages (scale : ScaleOK xs.length h (groupLimit h))
    (available : ∀ fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst),
      ∃ p : Display s, p.Exhibits fixed) :
    Stages a.out xs.length h s.retained s.color s.layout.before := by
  intro fixed
  obtain ⟨p,showing⟩ := available fixed
  refine ⟨p.tag,p.At fixed,p.typed,p.protocol fixed scale showing,?_⟩
  intro layer graph x mx good _ sub cost nd safe
  exact ⟨[],p.groups,(p.sizes scale.hh).2.2,p.first fixed scale.hh x mx good sub cost nd safe⟩

end Sheet.Display
end Schedule
end BurntLimit.Rate
