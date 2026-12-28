import rate.Straight

/-!
Contacts oriented away from the remaining cuts can be erased when
passing between two such cuts.  Pull the separating predicate back
along the partial function of contacts.  Only finite paths ending at
a sink count, so no termination hypothesis on the function is needed.
-/
namespace BurntLimit.Rate.Input

open Centers.Projection Batching Ledger Splices Payment Incidences Mounting

private inductive Pull (G : Nat → Nat → Prop) (P : Nat → Prop) : Nat → Prop
  | stop {x : Nat} (sink : ∀ y, ¬ G x y) (ok : P x) : Pull G P x
  | prev {x y : Nat} (edge : G x y) (tail : Pull G P y) : Pull G P x

variable {G : Nat → Nat → Prop} {P : Nat → Prop} {x y : Nat}

private theorem pull_contact (funct : ∀ x y z, G x y → G x z → y = z)
    (edge : G x y) : Pull G P x ↔ Pull G P y := by
  refine ⟨?_,Pull.prev edge⟩
  intro path
  cases path with
  | stop sink _ => exact False.elim (sink _ edge)
  | prev e tail => exact (funct _ _ _ e edge) ▸ tail

private theorem pull_sink (sink : ∀ y, ¬ G x y) : Pull G P x ↔ P x := by
  refine ⟨?_,Pull.stop sink⟩
  intro path
  cases path with
  | stop _ ok => exact ok
  | prev e _ => exact False.elim (sink _ e)

theorem erase_joins {ws : Chain} {τ : Word → Nat} {u : Word} {p q : Int}
    (funct : ∀ x y z, G x y → G x z → y = z)
    (before : ∀ w ∈ ws, τ w < τ u → ∀ a b, (a,b) ∈ directed w →
      G (sideIndex a) (sideIndex (-b)) ∨ G (sideIndex (-b)) (sideIndex a))
    (outside : ∀ w ∈ ws, τ u ≤ τ w → ∀ i ∈ w.map visitIndex, ∀ x y, G x y → x ≠ i ∧ x ≠ i+1)
    (m : u ∈ ws) (left : visitIndex p ∈ u.map visitIndex) (right : visitIndex q ∈ u.map visitIndex)
    (pass : Passage ws τ (τ u) p q) : Straight ws τ (τ u) p q := by
  intro P step seed
  have cut (w : Word) (mw : w ∈ ws) (le : τ u ≤ τ w) (i : Nat) (mi : i ∈ w.map visitIndex) :
      (Pull G P i ↔ P i) ∧ (Pull G P (i+1) ↔ P (i+1)) :=
    ⟨pull_sink (fun y e => (outside w mw le i mi _ y e).1 rfl),
     pull_sink (fun y e => (outside w mw le i mi _ y e).2 rfl)⟩
  have endpt (z : Int) (mz : visitIndex z ∈ u.map visitIndex) :
      Pull G P (sideIndex z) ↔ P (sideIndex z) := by
    obtain ⟨l,r⟩ := cut u m (Nat.le_refl _) _ mz
    unfold sideIndex
    cases decide (z < 0)
    · exact l
    · exact r
  apply (endpt q right).mp
  refine pass (Pull G P) ?_ ?_ ((endpt (-p) (by simpa [visitIndex] using left)).mpr seed)
  · intro w mw lt z mz
    obtain ⟨l,r⟩ := cut w mw (Nat.le_of_lt lt) _ (List.mem_map_of_mem mz)
    exact l.trans ((step w mw lt z mz).trans r.symm)
  · intro w mw lt a b e
    rcases before w mw lt a b e with l|r
    · exact pull_contact funct l
    · exact (pull_contact funct r).symm

end BurntLimit.Rate.Input
