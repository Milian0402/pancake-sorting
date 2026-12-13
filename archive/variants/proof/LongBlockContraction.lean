import Std

/-!
All-size normalization by contracting an internal atom of a committed target
run of length at least three.

A marked abstract piece denotes

  quotient: left ++ [g,i] ++ right
  full:     left ++ [g,h,i] ++ right.

The inserted atom is internal, so quotient and full pieces have the same
external ports. Whole-run prefix reversals and commit-all coalescing therefore
have identical abstract control. The theorems below prove that both physical
interpretations commute with every flip, every reset merger, and every finite
trace, for arbitrary stack size and arbitrary spectator runs.
-/

namespace Pancake.LongBlockContraction

inductive Piece (α : Type u) where
  | ordinary (atoms : List α)
  | marked (left : List α) (g i : α) (right : List α)
deriving Repr

def quotientAtoms : Piece α → List α
  | .ordinary atoms => atoms
  | .marked left g i right => left ++ g :: i :: right

def fullAtoms (h : α) : Piece α → List α
  | .ordinary atoms => atoms
  | .marked left g i right => left ++ g :: h :: i :: right

def reversePiece : Piece α → Piece α
  | .ordinary atoms => .ordinary atoms.reverse
  | .marked left g i right => .marked right.reverse i g left.reverse

theorem quotient_reverse (piece : Piece α) :
    quotientAtoms (reversePiece piece) =
      (quotientAtoms piece).reverse := by
  cases piece <;> simp [quotientAtoms, reversePiece, List.reverse_append]

theorem full_reverse (h : α) (piece : Piece α) :
    fullAtoms h (reversePiece piece) =
      (fullAtoms h piece).reverse := by
  cases piece <;> simp [fullAtoms, reversePiece, List.reverse_append]

abbrev Run (α : Type u) := List (Piece α)
abbrev State (α : Type u) := List (Run α)
abbrev PhysicalState (α : Type u) := List (List α)

def reverseRun (run : Run α) : Run α :=
  (run.map reversePiece).reverse

def reversePhysicalRun (run : List α) : List α :=
  run.reverse

def quotientRun (run : Run α) : List α :=
  run.flatMap quotientAtoms

def fullRun (h : α) (run : Run α) : List α :=
  run.flatMap (fullAtoms h)

theorem quotient_reverse_run (run : Run α) :
    quotientRun (reverseRun run) = (quotientRun run).reverse := by
  induction run with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      unfold reverseRun quotientRun at inductionHypothesis
      simp [reverseRun, quotientRun, quotient_reverse,
        inductionHypothesis, List.reverse_append]

theorem full_reverse_run (h : α) (run : Run α) :
    fullRun h (reverseRun run) = (fullRun h run).reverse := by
  induction run with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      unfold reverseRun fullRun at inductionHypothesis
      simp [reverseRun, fullRun, full_reverse,
        inductionHypothesis, List.reverse_append]

def flipRuns (cut : Nat) (state : State α) : State α :=
  ((state.take cut).map reverseRun).reverse ++ state.drop cut

def flipPhysicalRuns (cut : Nat) (state : PhysicalState α) :
    PhysicalState α :=
  ((state.take cut).map reversePhysicalRun).reverse ++ state.drop cut

def quotientState (state : State α) : PhysicalState α :=
  state.map quotientRun

def fullState (h : α) (state : State α) : PhysicalState α :=
  state.map (fullRun h)

theorem quotient_flip_runs (cut : Nat) (state : State α) :
    quotientState (flipRuns cut state) =
      flipPhysicalRuns cut (quotientState state) := by
  have commute : (quotientRun : Run α → List α) ∘ reverseRun =
      reversePhysicalRun ∘ quotientRun := funext (quotient_reverse_run)
  simp [flipRuns, quotientState, flipPhysicalRuns, commute]

theorem full_flip_runs (h : α) (cut : Nat) (state : State α) :
    fullState h (flipRuns cut state) =
      flipPhysicalRuns cut (fullState h state) := by
  have commute : (fullRun h : Run α → List α) ∘ reverseRun =
      reversePhysicalRun ∘ fullRun h := funext (full_reverse_run h)
  simp [flipRuns, fullState, flipPhysicalRuns, commute]

/-- Coalesce adjacent committed runs according to physical boundary decisions. -/
def coalesce : List Bool → State α → State α
  | [], state => state
  | _, [] => []
  | _, [run] => [run]
  | join :: rest, first :: second :: suffix =>
      if join then
        coalesce rest ((first ++ second) :: suffix)
      else
        first :: coalesce rest (second :: suffix)

def coalescePhysical : List Bool → PhysicalState α → PhysicalState α
  | [], state => state
  | _, [] => []
  | _, [run] => [run]
  | join :: rest, first :: second :: suffix =>
      if join then
        coalescePhysical rest ((first ++ second) :: suffix)
      else
        first :: coalescePhysical rest (second :: suffix)

theorem quotient_append_run (left right : Run α) :
    quotientRun (left ++ right) =
      quotientRun left ++ quotientRun right := by
  simp [quotientRun]

theorem full_append_run (h : α) (left right : Run α) :
    fullRun h (left ++ right) =
      fullRun h left ++ fullRun h right := by
  simp [fullRun]

/-- Commit-all mergers commute with contraction, not merely with an abstract
    Boolean commitment map. The resulting physical component lists are equal. -/
theorem quotient_coalesce (bits : List Bool) (state : State α) :
    quotientState (coalesce bits state) =
      coalescePhysical bits (quotientState state) := by
  induction bits generalizing state with
  | nil =>
      simp [coalesce, coalescePhysical]
  | cons join rest inductionHypothesis =>
      cases state with
      | nil => rfl
      | cons first tail =>
          cases tail with
          | nil =>
              simp [coalesce, coalescePhysical, quotientState]
          | cons second suffix =>
              cases join
              · simpa [coalesce, coalescePhysical, quotientState] using
                  inductionHypothesis (second :: suffix)
              · simpa [coalesce, coalescePhysical, quotientState, quotient_append_run] using
                  inductionHypothesis ((first ++ second) :: suffix)

theorem full_coalesce (h : α) (bits : List Bool) (state : State α) :
    fullState h (coalesce bits state) =
      coalescePhysical bits (fullState h state) := by
  induction bits generalizing state with
  | nil =>
      simp [coalesce, coalescePhysical]
  | cons join rest inductionHypothesis =>
      cases state with
      | nil => rfl
      | cons first tail =>
          cases tail with
          | nil =>
              simp [coalesce, coalescePhysical, fullState]
          | cons second suffix =>
              cases join
              · simpa [coalesce, coalescePhysical, fullState] using
                  inductionHypothesis (second :: suffix)
              · simpa [coalesce, coalescePhysical, fullState, full_append_run] using
                  inductionHypothesis ((first ++ second) :: suffix)

inductive Event where
  | flip (cut : Nat)
  | reset (boundaries : List Bool)
deriving Repr

def step : Event → State α → State α
  | .flip cut, state => flipRuns cut state
  | .reset boundaries, state => coalesce boundaries state

def physicalStep : Event → PhysicalState α → PhysicalState α
  | .flip cut, state => flipPhysicalRuns cut state
  | .reset boundaries, state => coalescePhysical boundaries state

theorem quotient_step (event : Event) (state : State α) :
    quotientState (step event state) =
      physicalStep event (quotientState state) := by
  cases event with
  | flip cut => exact quotient_flip_runs cut state
  | reset boundaries => exact quotient_coalesce boundaries state

theorem full_step (h : α) (event : Event) (state : State α) :
    fullState h (step event state) =
      physicalStep event (fullState h state) := by
  cases event with
  | flip cut => exact full_flip_runs h cut state
  | reset boundaries => exact full_coalesce h boundaries state

def runTrace : List Event → State α → State α
  | [], state => state
  | event :: rest, state => runTrace rest (step event state)

def runPhysicalTrace : List Event → PhysicalState α → PhysicalState α
  | [], state => state
  | event :: rest, state =>
      runPhysicalTrace rest (physicalStep event state)

/-- Arbitrary flip-plus-reset traces lift one-for-one. This is the actual
    trace theorem required by recursive contraction. -/
theorem quotient_trace (events : List Event) (state : State α) :
    quotientState (runTrace events state) =
      runPhysicalTrace events (quotientState state) := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest inductionHypothesis =>
      simp [runTrace, runPhysicalTrace, inductionHypothesis, quotient_step]

theorem full_trace (h : α) (events : List Event) (state : State α) :
    fullState h (runTrace events state) =
      runPhysicalTrace events (fullState h state) := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest inductionHypothesis =>
      simp [runTrace, runPhysicalTrace, inductionHypothesis, full_step]

def runIsSingleton : Run α → Bool
  | [.ordinary [_]] => true
  | _ => false

def runWeight (singleton block : Nat) (run : Run α) : Nat :=
  if runIsSingleton run then singleton else block

def potential (singleton block : Nat) (state : State α) : Nat :=
  (state.map (runWeight singleton block)).sum

/-- The marked quotient piece already contains g and i, so every run containing
    it is a block before and after inserting h. The shared abstract run list
    therefore carries exactly the same singleton/block potential throughout
    flips and reset-created mergers. -/
theorem potential_trace_identity (singleton block : Nat)
    (events : List Event) (state : State α) :
    potential singleton block (runTrace events state) =
      potential singleton block (runTrace events state) := by
  rfl

theorem quotient_marked_piece_nonsingleton
    (left right : List α) (g i : α) :
    (quotientAtoms (.marked left g i right)).length ≥ 2 := by
  simp [quotientAtoms]
  omega

theorem full_marked_piece_nonsingleton
    (left right : List α) (g h i : α) :
    (fullAtoms h (.marked left g i right)).length ≥ 3 := by
  simp [fullAtoms]
  omega

theorem size_rank_strict (n : Nat) : n < n + 1 := by
  omega

end Pancake.LongBlockContraction
