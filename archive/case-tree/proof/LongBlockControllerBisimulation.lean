import Std

/-!
All-size controller bisimulation for deleting one internal atom from a committed
run of length at least three.

The abstract component stores its two external ports, its quotient size, and
the number of hidden internal atoms. Quotient and full interpretations therefore
share ports exactly. Prefix reversals swap ports, and commit-all decisions are
computed from those ports. This file proves that interpretation commutes with
reversal, target-derived reset coalescing, and every finite mixed trace.
-/

/- Lean 4.30 no longer exposes the old `List.Forall` proposition.  Keep the
   explicit inductive form used by the proof so validity evidence remains
   structural rather than being replaced by an executable Boolean flag. -/
namespace List
inductive Forall {α : Type u} (predicate : α → Prop) : List α → Prop where
  | nil : Forall predicate []
  | cons {head : α} {tail : List α} :
      predicate head → Forall predicate tail →
      Forall predicate (head :: tail)
end List

namespace Pancake.LongBlockControllerBisimulation

structure Component (α : Type u) where
  left : α
  right : α
  quotientSize : Nat
  hiddenAtoms : Nat
deriving Repr, DecidableEq

structure PhysicalComponent (α : Type u) where
  left : α
  right : α
  size : Nat
deriving Repr, DecidableEq

def quotientView (component : Component α) : PhysicalComponent α :=
  { left := component.left
    right := component.right
    size := component.quotientSize }

def fullView (component : Component α) : PhysicalComponent α :=
  { left := component.left
    right := component.right
    size := component.quotientSize + component.hiddenAtoms }

def reverseComponent (component : Component α) : Component α :=
  { component with left := component.right, right := component.left }

def reversePhysical (component : PhysicalComponent α) : PhysicalComponent α :=
  { component with left := component.right, right := component.left }

theorem quotient_reverse (component : Component α) :
    quotientView (reverseComponent component) =
      reversePhysical (quotientView component) := by
  rfl

theorem full_reverse (component : Component α) :
    fullView (reverseComponent component) =
      reversePhysical (fullView component) := by
  rfl

def merge (first second : Component α) : Component α :=
  { left := first.left
    right := second.right
    quotientSize := first.quotientSize + second.quotientSize
    hiddenAtoms := first.hiddenAtoms + second.hiddenAtoms }

def mergePhysical (first second : PhysicalComponent α) :
    PhysicalComponent α :=
  { left := first.left
    right := second.right
    size := first.size + second.size }

theorem quotient_merge (first second : Component α) :
    quotientView (merge first second) =
      mergePhysical (quotientView first) (quotientView second) := by
  rfl

theorem full_merge (first second : Component α) :
    fullView (merge first second) =
      mergePhysical (fullView first) (fullView second) := by
  simp [fullView, merge, mergePhysical, Nat.add_left_comm, Nat.add_comm]

def quotientState (state : List (Component α)) :
    List (PhysicalComponent α) :=
  state.map quotientView

def fullState (state : List (Component α)) :
    List (PhysicalComponent α) :=
  state.map fullView

def flip (cut : Nat) (state : List (Component α)) : List (Component α) :=
  ((state.take cut).map reverseComponent).reverse ++ state.drop cut

def flipPhysical (cut : Nat) (state : List (PhysicalComponent α)) :
    List (PhysicalComponent α) :=
  ((state.take cut).map reversePhysical).reverse ++ state.drop cut

theorem quotient_flip (cut : Nat) (state : List (Component α)) :
    quotientState (flip cut state) =
      flipPhysical cut (quotientState state) := by
  simp only [quotientState, flip, flipPhysical, List.map_append,
    List.map_reverse, List.map_map, List.map_take, List.map_drop]
  congr 2

theorem full_flip (cut : Nat) (state : List (Component α)) :
    fullState (flip cut state) =
      flipPhysical cut (fullState state) := by
  simp only [fullState, flip, flipPhysical, List.map_append,
    List.map_reverse, List.map_map, List.map_take, List.map_drop]
  congr 2

def boundaryBits (target : α → α → Bool) : List (Component α) → List Bool
  | first :: second :: rest =>
      target first.right second.left :: boundaryBits target (second :: rest)
  | _ => []

def physicalBoundaryBits (target : α → α → Bool) :
    List (PhysicalComponent α) → List Bool
  | first :: second :: rest =>
      target first.right second.left ::
        physicalBoundaryBits target (second :: rest)
  | _ => []

theorem quotient_boundary_bits (target : α → α → Bool)
    (state : List (Component α)) :
    physicalBoundaryBits target (quotientState state) =
      boundaryBits target state := by
  induction state with
  | nil => rfl
  | cons first tail inductionHypothesis =>
      cases tail with
      | nil => rfl
      | cons second rest =>
          change target first.right second.left ::
              physicalBoundaryBits target (quotientState (second :: rest)) =
            target first.right second.left ::
              boundaryBits target (second :: rest)
          rw [inductionHypothesis]

theorem full_boundary_bits (target : α → α → Bool)
    (state : List (Component α)) :
    physicalBoundaryBits target (fullState state) =
      boundaryBits target state := by
  induction state with
  | nil => rfl
  | cons first tail inductionHypothesis =>
      cases tail with
      | nil => rfl
      | cons second rest =>
          change target first.right second.left ::
              physicalBoundaryBits target (fullState (second :: rest)) =
            target first.right second.left ::
              boundaryBits target (second :: rest)
          rw [inductionHypothesis]

def coalesce : List Bool → List (Component α) → List (Component α)
  | [], state => state
  | _, [] => []
  | _, [component] => [component]
  | join :: rest, first :: second :: suffix =>
      if join then
        coalesce rest (merge first second :: suffix)
      else
        first :: coalesce rest (second :: suffix)

def coalescePhysical : List Bool → List (PhysicalComponent α) →
    List (PhysicalComponent α)
  | [], state => state
  | _, [] => []
  | _, [component] => [component]
  | join :: rest, first :: second :: suffix =>
      if join then
        coalescePhysical rest (mergePhysical first second :: suffix)
      else
        first :: coalescePhysical rest (second :: suffix)

theorem quotient_coalesce (bits : List Bool)
    (state : List (Component α)) :
    quotientState (coalesce bits state) =
      coalescePhysical bits (quotientState state) := by
  induction bits generalizing state with
  | nil => simp [coalesce, coalescePhysical]
  | cons join rest inductionHypothesis =>
      cases state with
      | nil => simp [coalesce, coalescePhysical, quotientState]
      | cons first tail =>
          cases tail with
          | nil => simp [coalesce, coalescePhysical, quotientState]
          | cons second suffix =>
              cases join with
              | false =>
                  simp only [coalesce, Bool.false_eq_true, if_false,
                    quotientState, List.map_cons, coalescePhysical]
                  congr 1
                  exact inductionHypothesis (second :: suffix)
              | true =>
                  simp only [coalesce, if_true, quotientState, List.map_cons,
                    coalescePhysical]
                  rw [← quotient_merge]
                  exact inductionHypothesis (merge first second :: suffix)

theorem full_coalesce (bits : List Bool)
    (state : List (Component α)) :
    fullState (coalesce bits state) =
      coalescePhysical bits (fullState state) := by
  induction bits generalizing state with
  | nil => simp [coalesce, coalescePhysical]
  | cons join rest inductionHypothesis =>
      cases state with
      | nil => simp [coalesce, coalescePhysical, fullState]
      | cons first tail =>
          cases tail with
          | nil => simp [coalesce, coalescePhysical, fullState]
          | cons second suffix =>
              cases join with
              | false =>
                  simp only [coalesce, Bool.false_eq_true, if_false,
                    fullState, List.map_cons, coalescePhysical]
                  congr 1
                  exact inductionHypothesis (second :: suffix)
              | true =>
                  simp only [coalesce, if_true, fullState, List.map_cons,
                    coalescePhysical]
                  rw [← full_merge]
                  exact inductionHypothesis (merge first second :: suffix)

def reset (target : α → α → Bool) (state : List (Component α)) :
    List (Component α) :=
  coalesce (boundaryBits target state) state

def resetPhysical (target : α → α → Bool)
    (state : List (PhysicalComponent α)) : List (PhysicalComponent α) :=
  coalescePhysical (physicalBoundaryBits target state) state

theorem quotient_reset (target : α → α → Bool)
    (state : List (Component α)) :
    quotientState (reset target state) =
      resetPhysical target (quotientState state) := by
  rw [reset, resetPhysical, quotient_boundary_bits]
  exact quotient_coalesce (boundaryBits target state) state

theorem full_reset (target : α → α → Bool)
    (state : List (Component α)) :
    fullState (reset target state) =
      resetPhysical target (fullState state) := by
  rw [reset, resetPhysical, full_boundary_bits]
  exact full_coalesce (boundaryBits target state) state

inductive Event where
  | flip (cut : Nat)
  | reset
deriving Repr, DecidableEq

def step (target : α → α → Bool) : Event → List (Component α) →
    List (Component α)
  | .flip cut, state => flip cut state
  | .reset, state => reset target state

def physicalStep (target : α → α → Bool) : Event →
    List (PhysicalComponent α) → List (PhysicalComponent α)
  | .flip cut, state => flipPhysical cut state
  | .reset, state => resetPhysical target state

theorem quotient_step (target : α → α → Bool) (event : Event)
    (state : List (Component α)) :
    quotientState (step target event state) =
      physicalStep target event (quotientState state) := by
  cases event with
  | flip cut => exact quotient_flip cut state
  | reset => exact quotient_reset target state

theorem full_step (target : α → α → Bool) (event : Event)
    (state : List (Component α)) :
    fullState (step target event state) =
      physicalStep target event (fullState state) := by
  cases event with
  | flip cut => exact full_flip cut state
  | reset => exact full_reset target state

def run : (α → α → Bool) → List Event → List (Component α) →
    List (Component α)
  | _, [], state => state
  | target, event :: rest, state =>
      run target rest (step target event state)

def runPhysical : (α → α → Bool) → List Event →
    List (PhysicalComponent α) → List (PhysicalComponent α)
  | _, [], state => state
  | target, event :: rest, state =>
      runPhysical target rest (physicalStep target event state)

theorem quotient_trace (target : α → α → Bool) (events : List Event)
    (state : List (Component α)) :
    quotientState (run target events state) =
      runPhysical target events (quotientState state) := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest inductionHypothesis =>
      simp [run, runPhysical, inductionHypothesis, quotient_step]

theorem full_trace (target : α → α → Bool) (events : List Event)
    (state : List (Component α)) :
    fullState (run target events state) =
      runPhysical target events (fullState state) := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest inductionHypothesis =>
      simp [run, runPhysical, inductionHypothesis, full_step]

def Valid (component : Component α) : Prop :=
  1 ≤ component.quotientSize ∧
    (0 < component.hiddenAtoms → 2 ≤ component.quotientSize)

def physicalWeight (singleton block : Nat)
    (component : PhysicalComponent α) : Nat :=
  if component.size = 1 then singleton else block

theorem component_weight_identity (singleton block : Nat)
    (component : Component α) (valid : Valid component) :
    physicalWeight singleton block (quotientView component) =
      physicalWeight singleton block (fullView component) := by
  rcases valid with ⟨positive, hiddenBlock⟩
  by_cases hidden : component.hiddenAtoms = 0
  · simp [physicalWeight, quotientView, fullView, hidden]
  · have hiddenPositive : 0 < component.hiddenAtoms :=
      Nat.pos_of_ne_zero hidden
    have quotientBlock : component.quotientSize ≠ 1 := by
      have := hiddenBlock hiddenPositive
      omega
    have fullBlock :
        component.quotientSize + component.hiddenAtoms ≠ 1 := by
      omega
    simp [physicalWeight, quotientView, fullView, quotientBlock, fullBlock]

def physicalPotential (singleton block : Nat)
    (state : List (PhysicalComponent α)) : Nat :=
  (state.map (physicalWeight singleton block)).sum

theorem state_potential_identity (singleton block : Nat)
    (state : List (Component α))
    (valid : state.Forall Valid) :
    physicalPotential singleton block (quotientState state) =
      physicalPotential singleton block (fullState state) := by
  induction state with
  | nil => rfl
  | cons first rest inductionHypothesis =>
      cases valid with
      | cons firstValid restValid =>
          simp only [physicalPotential, quotientState, fullState,
            List.map_cons, List.sum_cons]
          rw [component_weight_identity singleton block first firstValid]
          exact congrArg (physicalWeight singleton block (fullView first) + ·)
            (inductionHypothesis restValid)

theorem reverse_valid (component : Component α)
    (valid : Valid component) : Valid (reverseComponent component) := by
  exact valid

theorem merge_valid (first second : Component α)
    (firstValid : Valid first) (secondValid : Valid second) :
    Valid (merge first second) := by
  rcases firstValid with ⟨firstPositive, firstHidden⟩
  rcases secondValid with ⟨secondPositive, secondHidden⟩
  constructor
  · simp [merge]
    omega
  · intro hiddenPositive
    simp [merge] at hiddenPositive ⊢
    by_cases firstZero : first.hiddenAtoms = 0
    · have secondHiddenPositive : 0 < second.hiddenAtoms := by omega
      have secondBlock := secondHidden secondHiddenPositive
      omega
    · have firstHiddenPositive : 0 < first.hiddenAtoms :=
        Nat.pos_of_ne_zero firstZero
      have firstBlock := firstHidden firstHiddenPositive
      omega

/-- In the intended normalization there is one hidden internal atom in a
    quotient block of size at least two. Mergers preserve validity and therefore
    preserve singleton/block potential equality for the complete trace. -/
theorem initial_marked_component_valid (leftPort rightPort : α) (size : Nat)
    (block : 2 ≤ size) :
    Valid (Component.mk leftPort rightPort size 1) := by
  change 1 ≤ size ∧ (0 < 1 → 2 ≤ size)
  constructor
  · exact Nat.le_trans (by decide) block
  · intro
    exact block

theorem size_rank_strict (fullSize : Nat) (long : 3 ≤ fullSize) :
    fullSize - 1 < fullSize := by
  omega

end Pancake.LongBlockControllerBisimulation
