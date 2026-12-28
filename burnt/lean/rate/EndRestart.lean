import rate.SmallGroup
import rate.Thaw

/-!
For a large group, run a series on the pieces glued along frozen
boundaries. At its end, apply the protected-order scan and split
the frozen bonds back out of the pieces. The ledger, item names,
and bound on exceptions for the next group are consequences.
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

open Freezing Boxes
variable {B : Book} {Q : Layer} {t : Nat}

theorem terminal (part : Series xs.length rows.length r [] B t rows.length Q)
    (owed : Due B q.visits q.cuts q.made)
    (origin : B.origin = fuse seed z.pieces)
    (initial : seed.Sublist (Scan.seams z.pieces.reverse))
    (safe : (Permanent.graph fixed).Safe (girth h (groupLimit h)) seed)
    (residual : ∀ s ∈ Q.states, Pending a.out todo (Q.atState s)) :
    Exposes h (groupLimit h) rows.length Q
      (fun u => Nonempty (Checkpoint p fixed (done ++ [rows]) todo u rows.length)) := by
  obtain ⟨after,done',real,reg,final⟩ := part.settlement owed
  have inv (f : Snapshot) (m : f ∈ Q.states) :
      ((arrange after f).flatMap bonds).Perm
        (base ++ both kept ++ built a.out (payload (done ++ [rows])) ++
          (Q.atState f).cuts ++ Scan.bondsAt seed) := by
    have hist := (final f m).2.2.2
    rw [origin] at hist
    exact ledger z (residual _ m) (hist.trans
      (((Scan.fused_inventory z.real initial).append_right _).append_right _))
  have ne {Q : Layer} {t : Nat} {H : List Nat} {C : Book} {m : Nat}
      (e : Series xs.length rows.length r H C t m Q) : ∃ f ∈ Q.states, True := by
    induction e with
    | last c => obtain ⟨s,m⟩ := c.nonempty; exact ⟨s,m,trivial⟩
    | more _ _ _ ih => exact ih
  refine ⟨Permanent.graph fixed,seed,after,done',real,reg,?_,safe,?_⟩
  · obtain ⟨f,m,_⟩ := ne part
    have order := (reg.2 f m).2.2.1
    have old := (reordered real (Register.equivalent after order)).2.2
    exact Scan.clear_seed real (old.symm.trans (inv f m))
  intro f m extra joins sub cost _ keep
  obtain ⟨ps,live,stack,stock,clear⟩ := Scan.thaw (final f m).1 (inv f m) sub cost keep
  have names := (final f m).2.2.1
  rw [origin,(fuse_spec seed z.real).1] at names
  exact next z (residual _ m) live (stack.trans (reg.2 f m).2.2.2.symm)
    (by rw [stack];exact names) stock clear

end Sheet.Display
end Schedule
end BurntLimit.Rate
