import rate.BandGroups
import rate.SignedOrders

/-!
Physical ledger at a group boundary. It names all pending visits,
all pieces in their current signed order, and the actual seams
which may be retained by the next group. Check the initial ledger
after grouping the rows and after any allowed signed rearrangement.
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

def payload (rows : List (List Row)) : Group := rows.flatten.map Prod.fst

structure Checkpoint (p : Display s)
    (fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst))
    (done todo : List (List Row)) (q : Point) (bnd : Nat) where
  split : p.groups = done ++ todo
  visits : q.visits = (payload todo).flatten.flatten.length
  cuts : q.cuts.Perm (openings a.out (payload todo).flatten.flatten)
  made : q.made.Perm (built a.out (payload todo))
  pieces : Chain
  real : Scan.Pieces pieces
  stack : pieces.flatten = q.stack
  names : (q.stack.map Int.natAbs).Perm (xs.map Int.natAbs)
  stock : (pieces.flatMap bonds).Perm
    (base ++ both kept ++ built a.out (payload done) ++ q.cuts)
  good : Scan.Links
  part : good.Sublist (Scan.seams pieces.reverse)
  cost : (Scan.seams pieces.reverse).length ≤ good.length + bnd
  once : (Scan.ports good).Nodup
  safe : (Permanent.graph fixed).Safe (girth h (groupLimit h)) good

theorem Checkpoint.finished (t : Checkpoint p fixed done [] q bnd) :
    q.visits = 0 ∧ q.cuts = [] ∧ q.made = [] :=
  ⟨t.visits,List.Perm.eq_nil t.cuts,List.Perm.eq_nil t.made⟩

theorem reordered {us vs : Chain} (real : Scan.Pieces us)
    (perm : (us.map blockKey).Perm (vs.map blockKey)) :
    Scan.Pieces vs ∧ (vs.flatten.map Int.natAbs).Perm (us.flatten.map Int.natAbs) ∧
    (vs.flatMap bonds).Perm (us.flatMap bonds) := by
  obtain ⟨_,_,path⟩ := reorder_blocks perm
  have inv (ws : Chain) : ((ws.map blockKey).flatMap bonds).Perm (ws.flatMap bonds) := by
    induction ws with
    | nil => exact .nil
    | cons w ws ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
      apply List.Perm.append _ ih
      unfold blockKey
      split
      · exact .refl _
      · simp only [bonds,flip_flip]; exact List.perm_append_comm
  refine ⟨⟨path.keeps_valid real.valid,?_⟩,path.keeps_labels.symm,
    (inv _).symm.trans ((perm.symm.flatMap_right _).trans (inv _))⟩
  intro w mw e
  obtain ⟨u,mu,h⟩ := List.mem_map.mp (perm.symm.subset (List.mem_map_of_mem mw))
  apply real.nonempty _ mu
  subst w
  simpa [blockKey_eq,flip] using h

theorem first (hh : 4 ≤ h) :
    let layer := firstLayer s.layout.before a.out (s.retained.map Prod.fst)
    ∀ x ∈ layer.states, ∀ good : Scan.Links,
      let joins := Scan.seams (arrange s.layout.before x).reverse
      good.Sublist joins → joins.length < good.length + xs.length/h →
      (Scan.ports good).Nodup → (Permanent.graph fixed).Safe (girth h (groupLimit h)) good →
      Nonempty (Checkpoint p fixed [] p.groups (layer.atState x) (xs.length/h)) := by
  intro layer state ms good joins sub cost nd safe
  obtain ⟨real,names,inventory⟩ := reordered fixed.start
    (Register.equivalent s.layout.before (mem_initial.mp ms).2.2)
  have grouped : (payload p.groups).Perm (s.retained.map Prod.fst) :=
    (p.sizes hh).2.1.map _
  have visits := grouped.flatten.flatten
  refine ⟨⟨rfl,visits.length_eq.symm,visits.symm.flatMap_right _,
    grouped.symm.flatMap_right _,_,real,rfl,?_,?_,good,sub,Nat.le_of_lt cost,nd,safe⟩⟩
  · rw [s.layout.source] at names
    exact names
  · rw [show built a.out (payload []) = [] from rfl,List.append_nil]
    exact inventory.trans s.inventory

end Sheet.Display
end Schedule
end BurntLimit.Rate
