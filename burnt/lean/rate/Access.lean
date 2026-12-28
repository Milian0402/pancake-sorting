import rate.Sites

/-!
Derive existence of all subround inventories by induction. At each
position only the implication from the stock to the locations of the
bands is used. No decomposition after a subround is supplied.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open BandCode Runs Boxes Register Schedule.Sheet
namespace Mounting

variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {n k r j : Nat}
    {bands : Row → List Band} {rows : List Row} {code : List BandEntry}
    {parts : List (List Row)} {labels : List Nat}

def Access (bands : Row → List Band) (out : Int → Int) (fixed : Edges)
    (parts : List (List Row)) : Prop :=
  ∀ prior now later, parts = prior ++ now :: later → now ≠ [] ∧
    ∀ us : Chain, Scan.Pieces us →
      (us.flatMap bonds).Perm
        (fixed ++ joins out prior.flatten ++ cuts out (now::later).flatten) →
      Located bands us now

private theorem next {rest : List (List Row)}
    (plan : Access bands out fixed (rows :: rest)) :
    Access bands out (fixed ++ joins out rows) rest := by
  intro prior now later eq
  have act := plan (rows::prior) now later (by rw [eq];rfl)
  simpa only [List.flatten_cons,List.map_append,List.flatMap_append,List.append_assoc,joins] using act

private theorem swap (fixed a b : Edges) : (fixed ++ (a ++ b)).Perm (fixed ++ b ++ a) := by
  rw [List.append_assoc]
  exact List.perm_append_comm.append_left _

theorem pictures (plan : Access bands out fixed parts)
    (common : Same bands out r code parts.flatten)
    (real : Scan.Pieces ps) (items : (ps.flatten.map Int.natAbs).Perm labels)
    (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out parts.flatten)) :
    Pictures bands out labels fixed parts := by
  induction parts generalizing fixed ps with
  | nil =>
    intro prior now later eq
    simp at eq
  | cons now later ih =>
    obtain ⟨active,loc⟩ := plan [] now later rfl
    have place := loc ps real (by simpa only [List.flatten_nil,joins,List.map_nil,
      List.flatMap_nil,List.append_nil] using stock)
    intro prior curr rest eq
    cases prior with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      refine ⟨active,ps,real,items,?_,place⟩
      simpa only [List.flatten_nil,joins,List.map_nil,List.flatMap_nil,List.append_nil] using stock
    | cons hd tl =>
      obtain ⟨rfl,split⟩ := List.cons.inj eq
      have first : Same bands out r code now :=
        fun z m => common z (List.mem_append_left _ m)
      have bill : (ps.flatMap bonds).Perm
          (fixed ++ cuts out later.flatten ++ cuts out now) := by
        simp only [List.flatten_cons,cuts,List.map_append,List.flatMap_append] at stock
        exact stock.trans (swap _ _ _)
      obtain ⟨row,name,openNow⟩ := start real (Nat.le_refl _) bill active
        (show 0+now.length ≤ now.length by omega) first place
      obtain ⟨B,_,_,_,_,_,_,_,_,handoff⟩ := openNow.compile 0 [] []
      have inv := handoff.2.2.2
      rw [name,List.append_assoc] at inv
      have tail := ih (next plan) (fun z m => common z (List.mem_append_right _ m))
        handoff.1 (handoff.2.2.1.trans items) (inv.trans (swap _ _ _)) tl curr rest split
      simpa only [List.flatten_cons,List.map_append,List.flatMap_append,List.append_assoc,joins] using tail

end Mounting
end BurntLimit.Rate
