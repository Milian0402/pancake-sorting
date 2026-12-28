import rate.Checkpoints
import rate.SmallSeams
import rate.FrozenPieces
import rate.Series

/-!
Derive the next group ledger by cancelling the common physical
inventory. Frozen boundaries, if present, remain part of the stock
until the terminal order of the group has been chosen.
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

def Pending (out : Int → Int) (todo : List (List Row)) (u : Point) :=
  u.visits = (payload todo).flatten.flatten.length ∧
  u.cuts.Perm (openings out (payload todo).flatten.flatten) ∧
  u.made.Perm (built out (payload todo))

def method (out : Int → Int) (rows : List Row) := built out (rows.map Prod.fst)

theorem extended (out : Int → Int) (done : List (List Row)) (rows : List Row) :
    built out (payload (done ++ [rows])) = built out (payload done) ++ method out rows := by
  simp [method,built,payload]

include z in
theorem payment (due : Pending a.out todo u) :
    q.made.Perm (method a.out rows ++ u.made) := by
  have eq : built a.out (payload (rows :: todo)) = method a.out rows ++ built a.out (payload todo) := by
    simp [method,built,payload]
  exact z.made.trans ((List.Perm.of_eq eq).trans (due.2.2.symm.append_left _))

include z in
theorem ledger (due : Pending a.out todo u)
    (balance : (ps.flatMap bonds ++ q.cuts ++ u.made).Perm
      (z.pieces.flatMap bonds ++ Scan.bondsAt seed ++ q.made ++ u.cuts)) :
    (ps.flatMap bonds).Perm
      (base ++ both kept ++ built a.out (payload (done ++ [rows])) ++ u.cuts ++ Scan.bondsAt seed) := by
  rw [extended]
  apply List.perm_iff_count.mpr
  intro e
  have := List.perm_iff_count.mp (payment z due) e
  have := List.perm_iff_count.mp z.stock e
  have := List.perm_iff_count.mp balance e
  simp only [List.count_append] at *
  omega

include z in
theorem next (due : Pending a.out todo u) (real : Scan.Pieces ps) (stack : ps.flatten = u.stack)
    (names : (ps.flatten.map Int.natAbs).Perm (z.pieces.flatten.map Int.natAbs))
    (stock : (ps.flatMap bonds).Perm
      (base ++ both kept ++ built a.out (payload (done ++ [rows])) ++ u.cuts))
    {b' : Nat}
    (clear : ∃ good : Scan.Links, good.Sublist (Scan.seams ps.reverse) ∧
      (Scan.seams ps.reverse).length ≤ good.length + b' ∧ (Scan.ports good).Nodup ∧
      (Permanent.graph fixed).Safe (girth h (groupLimit h)) good) :
    Nonempty (Checkpoint p fixed (done ++ [rows]) todo u b') := by
  obtain ⟨good,sub,cost,nd,safe⟩ := clear
  rw [stack,z.stack] at names
  exact ⟨⟨by rw [z.split,List.append_assoc];rfl,due.1,due.2.1,due.2.2,ps,real,stack,
    names.trans z.names,stock,good,sub,cost,nd,safe⟩⟩

end Sheet.Display
end Schedule
end BurntLimit.Rate
