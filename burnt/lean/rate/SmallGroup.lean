import rate.NextGroup
import rate.Settlement

/-!
Run the one-row gates from a static presentation. Restrict the layers
by reachability from the actual order. At every remaining endpoint
prove the entire checkpoint invariant for the next group, including
the survival of good boundaries in their new orientations.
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

theorem advance (hr : r ≤ 2*h) (hh : 4 ≤ h)
    (act : Transfer q u (r*rows.length)) (due : Pending a.out todo u)
    (stack : ps.flatten = u.stack) (settled : Settled z.pieces ps q u rows.length) :
    Nonempty (Checkpoint p fixed (done ++ [rows]) todo u (bnd+6*h*rows.length)) := by
  obtain ⟨real,size,names,bal⟩ := settled
  have inv := ledger z (seed := []) due (by
    simp only [Scan.bondsAt,List.flatMap_nil,List.append_nil]; exact bal)
  rw [show Scan.bondsAt [] = [] from rfl,List.append_nil] at inv
  refine next z due real stack names inv ?_
  have step : (Scan.seams ps.reverse).length ≤ (Scan.seams z.pieces.reverse).length+rows.length := by
    rw [Freezing.seams_size,Freezing.seams_size,List.length_reverse,List.length_reverse,size]
    omega
  have stock := inv
  rw [extended,← List.append_assoc] at stock
  obtain ⟨good,sub,cost,nd,safe⟩ := Scan.retain act z.real real z.stack stack z.stock stock
    (payment z due) step z.part z.cost z.safe
  have fee := Nat.mul_le_mul_right rows.length hr
  have := Nat.le_mul_of_pos_left rows.length (by omega : 0 < h)
  rw [Nat.mul_assoc 2] at fee
  rw [Nat.mul_assoc 6]
  exact ⟨good,sub,by omega,nd,safe⟩

def Minor (r : Nat) (z : Checkpoint p fixed done (rows::todo) q bnd) :=
  ∃ B : Book, Presented xs.length rows.length r [] B ∧ B.ids.length = rows.length ∧
    B.origin = z.pieces ∧ Due B q.visits q.cuts q.made ∧
    B.later = (payload todo).flatten.flatten.length ∧
    B.cuts.Perm (openings a.out (payload todo).flatten.flatten) ∧
    B.made.Perm (built a.out (payload todo))

theorem sweep (hh : 4 ≤ h) (hr : r ≤ 2*h) (minor : Minor r z) :
    ∃ P Q : Layer, ∃ t ∈ P.states, P.atState t = q ∧
      Sweep xs.length rows.length r rows.length P Q ∧
      ∀ f ∈ Q.states, Nonempty (Checkpoint p fixed (done ++ [rows]) todo (Q.atState f)
        (bnd+6*h*rows.length)) := by
  obtain ⟨B,part,count,origin,owed,v,cuts,made⟩ := minor
  obtain ⟨t,mt,eq,run⟩ := part.small count (origin ▸ z.stack) owed
  obtain ⟨P,Q,tIn,first,move,last⟩ := Travel.start run mt eq
  refine ⟨P,Q,t,tIn,first,move,?_⟩
  intro f mf
  obtain ⟨end',same,act⟩ := last f mf
  obtain ⟨settled,bill,opened,installed⟩ := part.last owed end'
  rw [same] at act ⊢
  rw [origin,count] at settled
  have stack := ((Carry.final_registered [] part.nonempty).2.2 _ end').2.2.2
  exact advance z hr hh act ⟨bill.trans v,opened.symm ▸ cuts,installed.symm ▸ made⟩
    stack.symm settled

end Sheet.Display
end Schedule
end BurntLimit.Rate
