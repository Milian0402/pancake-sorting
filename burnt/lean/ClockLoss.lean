import FinalSteps

/-!
Recover actual withdrawal tags from the very trial used by the clock.
A rejected job releases all its visits. A probe identifies its row
once, even when several tests fire at the same time. Tags may repeat.
-/

namespace BurntLimit.FinalSteps.Work
open Assembly Phases Incidences Wiring Timing Clocks

variable {n h W : Nat} {ps : List Piece} {p : Pool n h} {b : Dependencies.Board}
  {right : Nat → Bool} {r : Local b p ps right} {us : List Interval}
  {part : Partition b (available p) us} {q : Parameters h}

noncomputable def prior (w : Work r part q W) :=
  before r.guide r.distinct ((us.map (w.f.segment b)).map (localize b q.R))

noncomputable def wheels (w : Work r part q W) :=
  let ss := (us.map (w.f.segment b)).map (localize b q.R)
  (catalog p ss w.prior w.jobs).ticks q.ticks

noncomputable def stateAt (w : Work r part q W) (i : Nat) :=
  Clocks.atTrial (w.wheels ++ w.prior) i

noncomputable def jobList (w : Work r part q W) (i : Nat) :=
  w.jobs (Windows.strip w.wheels (w.stateAt i))

noncomputable def probeList (w : Work r part q W) (i : Nat) :=
  w.probes (Windows.strip (marksFor p) (w.stateAt i))

theorem loss_eq (w : Work r part q W) (budget : 10 ≤ W) (hn : h ≤ n) (i : Nat) :
    (w.clock budget hn).loss i =
      omitted (grid p q.K (w.jobList i)) (w.stateAt i) + charges p w.probes (w.stateAt i) := by
  rfl

private def rejected (p : Pool n h) (K : Nat) (js : List Job) (v : State) (j : Job) :=
  if (j.window p K js).bad v then j.visits else []

private theorem rejected_length (p : Pool n h) (K : Nat) (js : List Job) (v : State) :
    (js.flatMap (rejected p K js v)).length = omitted (grid p K js) v := by
  rw [List.length_flatMap,omitted,grid,List.map_map]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro j _
  simp only [Function.comp_apply,rejected]
  split <;> rfl

private def flagged (p : Pool n h) (v : State) (a : Probe) :=
  if (a.tests p).any (fun t => decide (t.fires v = 1)) then [a.row] else []

private theorem binary (v : State) (t : Test) : t.fires v = 0 ∨ t.fires v = 1 := by
  cases t with
  | mark i => simp only [Test.fires, marked]; split <;> simp
  | escape is =>
    simp only [Test.fires]
    induction is with
    | nil => simp [unmarked]
    | cons i is ih =>
      rw [unmarked,marked]
      split <;> simp [ih]

private theorem any_le (v : State) (ts : List Test) :
    (if ts.any (fun t => decide (t.fires v = 1)) then 1 else 0 : Int) ≤
      total ts (fun t => t.fires v) := by
  unfold total
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rcases binary v t with a | a
    · simpa [a] using ih
    · simp [a]
      split at ih <;> omega

private theorem flagged_length (p : Pool n h) (v : State) (rs : List Probe) :
    ((rs.flatMap (flagged p v)).length : Int) ≤ total (tests p rs) (fun t => t.fires v) := by
  unfold tests total
  induction rs with
  | nil => simp
  | cons a rs ih =>
    simp only [List.flatMap_cons, List.length_append, Int.natCast_add,
      List.map_append, List.sum_append]
    apply Int.add_le_add _ ih
    have head := any_le v (a.tests p)
    unfold flagged
    split <;> rename_i cond <;> simpa [cond,total] using head

/-- Every rejected visit ID and every probe owner with at least one firing test. -/
noncomputable def fired (w : Work r part q W) (i : Nat) :=
  (w.jobList i).flatMap (rejected p q.K (w.jobList i) (w.stateAt i)) ++
  (w.probeList i).flatMap (flagged p (w.stateAt i))

theorem mem_fired (w : Work r part q W) (i x : Nat) :
    x ∈ w.fired i ↔
      (∃ j ∈ w.jobList i, (j.window p q.K (w.jobList i)).bad (w.stateAt i) = true ∧
        x ∈ j.visits) ∨
      (∃ a ∈ w.probeList i, x = a.row ∧ ∃ t ∈ a.tests p, t.fires (w.stateAt i) = 1) := by
  simp [fired,flagged,rejected,List.mem_flatMap, List.any_eq_true,and_comm]

theorem withdrawals (w : Work r part q W) (budget : 10 ≤ W) (hn : h ≤ n) (i : Nat) :
    (w.fired i).length ≤ (w.clock budget hn).loss i := by
  rw [fired,List.length_append,rejected_length,loss_eq]
  apply Nat.add_le_add (Nat.le_refl _)
  have bound := flagged_length p (w.stateAt i) (w.probeList i)
  change _ ≤ (total (tests p (w.probeList i)) (fun t => t.fires (w.stateAt i))).toNat
  omega

end BurntLimit.FinalSteps.Work
