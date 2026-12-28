import rate.Unjoined

/-!
Expose both target cuts of a phase request. Splitting preserves the
phase-start interpretation of each surviving slot and moves the two
ends of each opened bond to the boundary inventory.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Ledger Splices Tally Incidences Phases Orientation Reassembly

variable {blue : Edges} {ds ts us : Chain} {is : List Nat} {es : Edges}

theorem after_motion (m : Orientation.Motion blue ts is es us) (real : Scan.Pieces ts) :
    Scan.Pieces us := by
  refine ⟨m.valid real.valid,?_⟩
  have before := real.nonempty
  clear real
  induction m with
  | shuffle p => exact fun u mu => before _ (p.mem_iff.mpr mu)
  | reflect =>
    intro w mw
    rcases List.mem_cons.mp mw with rfl | m
    · simpa [flip] using before _ (.head _)
    · exact before _ (.tail _ m)
  | split =>
    intro w mw
    rcases List.mem_cons.mp mw with rfl | m
    · simp
    rcases List.mem_cons.mp m with rfl | m
    · simp
    exact before _ (.tail _ m)
  | join =>
    intro w mw
    rcases List.mem_cons.mp mw with rfl | m
    · simp
    exact before _ (.tail _ (.tail _ m))
  | seq _ _ h g => exact g (h before)
  | record _ _ _ h => exact h before

theorem phase_split {blue : Edges} {ds ts : Chain} {s t : Slot} {w : Phases.Setting}
    {k : Phases.Kind} (stable : PhaseRows.Stable blue ds w k ts) (real : Scan.Pieces ts)
    (left : Live blue ds s) (right : Live blue ds t) (ne : s.1 ≠ t.1)
    (nd : (blue.flatMap ports).Nodup) (seen : Orientation.present ts (atCut blue s.1))
    (seen' : Orientation.present ts (atCut blue t.1)) :
    ∃ us, PhaseRows.Stable blue ds w k us ∧ Scan.Pieces us ∧
      (ts.flatMap bonds).Perm (Tally.both [atCut blue s.1,atCut blue t.1] ++ us.flatMap bonds) ∧
      (∀ u : Slot, u.1 = s.1 ∨ u.1 = t.1 → endpoint blue u ∈ boundary us) := by
  obtain ⟨mid,A,p,_,_⟩ := one_split left.1 seen
  have kept : Orientation.present mid (atCut blue t.1) := by
    apply A.keeps _ (.inl seen')
    intro i mi _
    rw [List.mem_singleton.mp mi]
    constructor
    · intro eq
      have clash := congrArg Prod.fst (endpoint_inj nd (s := (t.1,true)) (t := (s.1,true))
        (mem_names.mpr right.1) (mem_names.mpr left.1) (by simp [endpoint,eq]))
      exact ne.symm clash
    · intro eq
      have clash := congrArg Prod.fst (endpoint_inj nd (s := (t.1,true)) (t := (s.1,false))
        (mem_names.mpr right.1) (mem_names.mpr left.1) (by simp [endpoint,eq,Orientation.turn]))
      exact ne.symm clash
  obtain ⟨us,B,q,_,_⟩ := one_split right.1 kept
  have moves : Orientation.Motion blue ts [s.1,t.1] [] us :=
    (A.seq B).record (.swap _ _ _) (.refl _)
  let pair := [atCut blue s.1,atCut blue t.1]
  have bonds_eq : (ts.flatMap bonds).Perm (us.flatMap bonds ++ Tally.both pair) := by
    simpa only [pair,Tally.both,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      (PhaseRows.conservation moves).symm
  refine ⟨us,stable.after moves (by simp),after_motion moves real,
    bonds_eq.trans List.perm_append_comm,?_⟩
  have labels := bonds_eq.map (fun e => -e.1)
  rw [List.map_append] at labels
  change (labelsOf _).Perm (labelsOf _ ++ labelsOf (Tally.both pair)) at labels
  rw [both_ports] at labels
  have same : (faces ts.flatten).Perm (faces us.flatten) := (p.trans q).flatMap_right _
  have inventory := (boundary_perm us).symm.trans (same.symm.trans ((boundary_perm ts).trans
    (labels.append_right _)))
  rw [List.append_assoc] at inventory
  have opened := (List.perm_append_left_iff _).mp inventory
  intro u hu
  apply opened.symm.subset
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨atCut blue u.1,?_,?_⟩
  · rcases hu with eq|eq <;> simp [pair,eq]
  · unfold endpoint
    split <;> simp [ports]

end BurntLimit.Rate.Mounting
