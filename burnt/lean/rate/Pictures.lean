import rate.Mounting

/-!
Each cut of the proposed subround list can be checked in isolation.
The bonds at a cut are exactly the permanent ones, the installed
contacts of the prefix and the unvisited cuts of the suffix.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open BandCode Runs Boxes Register Schedule.Sheet
namespace Mounting

variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {n k r j : Nat}
    {bands : Row → List Band} {rows : List Row} {code : List BandEntry}
    {parts : List (List Row)} {labels : List Nat}

def cuts (out : Int → Int) (rows : List Row) := (rows.map visit).flatMap (openings out)
def joins (out : Int → Int) (rows : List Row) := (rows.map visit).flatMap (internal out)

def Pictures (bands : Row → List Band) (out : Int → Int) (labels : List Nat)
    (fixed : Edges) (parts : List (List Row)) : Prop :=
  ∀ prior now later, parts = prior ++ now :: later →
    now ≠ [] ∧ ∃ us : Chain, Scan.Pieces us ∧ (us.flatten.map Int.natAbs).Perm labels ∧
      (us.flatMap bonds).Perm
        (fixed ++ joins out prior.flatten ++ cuts out (now::later).flatten) ∧
      Located bands us now

private theorem next {rest : List (List Row)}
    (plan : Pictures bands out labels fixed (rows :: rest)) :
    Pictures bands out labels (fixed ++ joins out rows) rest := by
  intro prior now later eq
  have act := plan (rows::prior) now later (by rw [eq];rfl)
  simpa only [List.flatten_cons,List.map_append,List.flatMap_append,List.append_assoc,joins] using act

private theorem locate {rest : List (List Row)}
    (plan : Pictures bands out labels fixed (rows :: rest))
    (real : Scan.Pieces ps) (items : (ps.flatten.map Int.natAbs).Perm labels)
    (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out (rows :: rest).flatten)) :
    rows ≠ [] ∧ Located bands ps rows := by
  obtain ⟨live,us,q,lab,inv,full,loc,once,used⟩ := plan [] rows rest rfl
  rw [show joins out ([] : List (List Row)).flatten = [] from rfl, List.append_nil] at inv
  have eq := same_pieces q real (lab.trans items.symm) (inv.trans stock.symm)
  exact ⟨live,full,loc,once,List.Subset.trans used eq.subset⟩

private theorem swap (fixed a b : Edges) : (fixed ++ (a ++ b)).Perm (fixed ++ b ++ a) := by
  rw [List.append_assoc]
  exact List.perm_append_comm.append_left _

theorem script (plan : Pictures bands out labels fixed parts)
    (live : parts ≠ []) (room : j + parts.flatten.length ≤ k)
    (size : labels.length ≤ n)
    (common : Same bands out r code parts.flatten)
    (real : Scan.Pieces ps) (items : (ps.flatten.map Int.natAbs).Perm labels)
    (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out parts.flatten)) :
    Register.Script n k r out (List.range j) ps (parts.flatten.map visit) parts.length := by
  induction parts generalizing j fixed ps with
  | nil => contradiction
  | cons now later ih =>
    obtain ⟨active,place⟩ := locate plan real items stock
    have load := items.length_eq
    rw [List.length_map] at load
    have first : Same bands out r code now :=
      fun z m => common z (List.mem_append_left _ m)
    have bill : (ps.flatMap bonds).Perm
        (fixed ++ cuts out later.flatten ++ cuts out now) := by
      simp only [List.flatten_cons,cuts,List.map_append,List.flatMap_append] at stock
      exact stock.trans (swap _ _ _)
    rw [List.flatten_cons,List.length_append] at room
    obtain ⟨row,name,openNow⟩ := start real (load ▸ size) bill active
      (show j+now.length ≤ k by omega) first place
    rw [List.flatten_cons,List.map_append,← name,List.length_cons]
    by_cases empty : later = []
    · subst later
      rw [List.flatten_nil,List.map_nil,List.append_nil]
      exact .one openNow
    obtain ⟨B,_,_,_,_,_,_,_,_,handoff⟩ := openNow.compile 0 [] []
    refine .more openNow _ handoff ?_
    rw [List.range'_eq_map_range,← List.range_add]
    apply ih (next plan) empty (by omega)
      (fun z m => common z (List.mem_append_right _ m))
      handoff.1 (handoff.2.2.1.trans items)
    have inv := handoff.2.2.2
    rw [name,List.append_assoc] at inv
    exact inv.trans (swap _ _ _)

end Mounting
end BurntLimit.Rate
