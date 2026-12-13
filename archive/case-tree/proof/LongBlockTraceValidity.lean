import Std

/- This file is checked directly with `lean proof/LongBlockTraceValidity.lean`.
   Direct Lean invocations do not build imported project sources, so keep the
   structural list-validity predicate and controller model self-contained. -/
namespace List
inductive Forall {α : Type u} (predicate : α → Prop) : List α → Prop where
  | nil : Forall predicate []
  | cons {head : α} {tail : List α} :
      predicate head → Forall predicate tail →
      Forall predicate (head :: tail)
end List

/-!
Validity and potential preservation for complete long-block controller traces.

`LongBlockControllerBisimulation` proves quotient/full interpretation commutes
with every target-derived flip and reset. This file proves that the component
validity premise is itself invariant under reversal, merging, coalescing and
arbitrary traces, then instantiates the potential identity at the trace output.

The final section constructs the abstract initial state directly from an
arbitrary list of nonempty spectator runs and one physical run of length at
least three. Consequently the `Forall Valid` premise is discharged for every
recursive long-block contraction, rather than assumed by the caller.
-/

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

def physicalWeight (singleton blockWeight : Nat)
    (component : PhysicalComponent α) : Nat :=
  if component.size = 1 then singleton else blockWeight

def physicalPotential (singleton blockWeight : Nat)
    (state : List (PhysicalComponent α)) : Nat :=
  (state.map (physicalWeight singleton blockWeight)).sum

theorem component_weight_identity (singleton blockWeight : Nat)
    (component : Component α) (valid : Valid component) :
    physicalWeight singleton blockWeight (quotientView component) =
      physicalWeight singleton blockWeight (fullView component) := by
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

theorem state_potential_identity (singleton blockWeight : Nat)
    (state : List (Component α)) (valid : state.Forall Valid) :
    physicalPotential singleton blockWeight (quotientState state) =
      physicalPotential singleton blockWeight (fullState state) := by
  induction state with
  | nil => rfl
  | cons first rest inductionHypothesis =>
      cases valid with
      | cons firstValid restValid =>
          simp only [physicalPotential, quotientState, fullState,
            List.map_cons, List.sum_cons]
          rw [component_weight_identity singleton blockWeight first firstValid]
          exact congrArg
            (physicalWeight singleton blockWeight (fullView first) + ·)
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

private theorem forall_append {P : α → Prop} {left right : List α}
    (leftValid : left.Forall P) (rightValid : right.Forall P) :
    (left ++ right).Forall P := by
  induction leftValid with
  | nil => exact rightValid
  | cons headValid tailValid inductionHypothesis =>
      exact .cons headValid inductionHypothesis

private theorem take_valid (cut : Nat) (state : List (Component α))
    (valid : state.Forall Valid) :
    (state.take cut).Forall Valid := by
  induction cut generalizing state with
  | zero => exact .nil
  | succ remaining inductionHypothesis =>
      cases state with
      | nil => exact .nil
      | cons head tail =>
          cases valid with
          | cons headValid tailValid =>
              exact .cons headValid
                (inductionHypothesis tail tailValid)

private theorem drop_valid (cut : Nat) (state : List (Component α))
    (valid : state.Forall Valid) :
    (state.drop cut).Forall Valid := by
  induction cut generalizing state with
  | zero => exact valid
  | succ remaining inductionHypothesis =>
      cases state with
      | nil => exact .nil
      | cons head tail =>
          cases valid with
          | cons _ tailValid =>
              exact inductionHypothesis tail tailValid

private theorem reverse_valid_list (state : List (Component α))
    (valid : state.Forall Valid) :
    state.reverse.Forall Valid := by
  induction valid with
  | nil => exact .nil
  | @cons head tail headValid tailValid inductionHypothesis =>
      simp only [List.reverse_cons]
      exact forall_append inductionHypothesis
        (.cons headValid .nil)

private theorem reverse_components_valid (state : List (Component α))
    (valid : state.Forall Valid) :
    (state.map reverseComponent).Forall Valid := by
  induction valid with
  | nil => exact .nil
  | @cons head tail headValid tailValid inductionHypothesis =>
      exact .cons (reverse_valid head headValid) inductionHypothesis

theorem flip_valid (cut : Nat) (state : List (Component α))
    (valid : state.Forall Valid) :
    (flip cut state).Forall Valid := by
  unfold flip
  apply forall_append
  · apply reverse_valid_list
    exact reverse_components_valid (state.take cut)
      (take_valid cut state valid)
  · exact drop_valid cut state valid

theorem coalesce_valid (bits : List Bool) (state : List (Component α))
    (valid : state.Forall Valid) :
    (coalesce bits state).Forall Valid := by
  induction bits generalizing state with
  | nil =>
      simpa [coalesce] using valid
  | cons join rest inductionHypothesis =>
      cases state with
      | nil => exact .nil
      | cons first tail =>
          cases tail with
          | nil =>
              simpa [coalesce] using valid
          | cons second suffix =>
              cases valid with
              | cons firstValid tailValid =>
                  cases tailValid with
                  | cons secondValid suffixValid =>
                      cases join with
                      | false =>
                          simp only [coalesce, Bool.false_eq_true, if_false]
                          exact .cons firstValid
                            (inductionHypothesis (second :: suffix)
                              (.cons secondValid suffixValid))
                      | true =>
                          simp only [coalesce, if_true]
                          exact inductionHypothesis
                            (merge first second :: suffix)
                            (.cons
                              (merge_valid first second firstValid secondValid)
                              suffixValid)

theorem reset_valid (target : α → α → Bool)
    (state : List (Component α)) (valid : state.Forall Valid) :
    (reset target state).Forall Valid := by
  exact coalesce_valid (boundaryBits target state) state valid

theorem step_valid (target : α → α → Bool) (event : Event)
    (state : List (Component α)) (valid : state.Forall Valid) :
    (step target event state).Forall Valid := by
  cases event with
  | flip cut => exact flip_valid cut state valid
  | reset => exact reset_valid target state valid

theorem trace_valid (target : α → α → Bool) (events : List Event)
    (state : List (Component α)) (valid : state.Forall Valid) :
    (run target events state).Forall Valid := by
  induction events generalizing state with
  | nil => exact valid
  | cons event rest inductionHypothesis =>
      exact inductionHypothesis (step target event state)
        (step_valid target event state valid)

/-- Quotient and full traces have identical singleton/block potential at every
    finite endpoint, because the hidden atom always remains inside a quotient
    component already containing at least two atoms. -/
theorem trace_potential_identity (singleton block : Nat)
    (target : α → α → Bool) (events : List Event)
    (state : List (Component α)) (valid : state.Forall Valid) :
    physicalPotential singleton block
        (quotientState (run target events state)) =
      physicalPotential singleton block
        (fullState (run target events state)) := by
  exact state_potential_identity singleton block
    (run target events state) (trace_valid target events state valid)

/-- One ordinary maximal committed run. The positive-size proof is part of the
    data supplied by the physical maximal-run decomposition. -/
structure RunSpec (α : Type u) where
  left : α
  right : α
  size : Nat
  positive : 1 ≤ size

/-- The distinguished quotient run obtained by deleting one internal atom.
    Its quotient size is at least two because the original physical run had
    length at least three. -/
structure ContractedRunSpec (α : Type u) where
  left : α
  right : α
  quotientSize : Nat
  block : 2 ≤ quotientSize

def RunSpec.toComponent (run : RunSpec α) : Component α :=
  { left := run.left
    right := run.right
    quotientSize := run.size
    hiddenAtoms := 0 }

def ContractedRunSpec.toComponent (run : ContractedRunSpec α) :
    Component α :=
  { left := run.left
    right := run.right
    quotientSize := run.quotientSize
    hiddenAtoms := 1 }

theorem run_spec_valid (run : RunSpec α) :
    Valid run.toComponent := by
  constructor
  · exact run.positive
  · simp [RunSpec.toComponent]

theorem contracted_run_spec_valid (run : ContractedRunSpec α) :
    Valid run.toComponent := by
  change 1 ≤ run.quotientSize ∧ (0 < 1 → 2 ≤ run.quotientSize)
  constructor
  · exact Nat.le_trans (by decide) run.block
  · intro _
    exact run.block

private theorem run_specs_valid (runs : List (RunSpec α)) :
    (runs.map RunSpec.toComponent).Forall Valid := by
  induction runs with
  | nil => exact .nil
  | cons head tail inductionHypothesis =>
      exact .cons (run_spec_valid head) inductionHypothesis

/-- Abstract state corresponding to arbitrary spectator runs around one
    recursively contracted run. -/
def recursiveInitialState (preceding : List (RunSpec α))
    (marked : ContractedRunSpec α) (suffix : List (RunSpec α)) :
    List (Component α) :=
  preceding.map RunSpec.toComponent ++
    (marked.toComponent :: suffix.map RunSpec.toComponent)

theorem recursive_initial_state_valid (preceding : List (RunSpec α))
    (marked : ContractedRunSpec α) (suffix : List (RunSpec α)) :
    (recursiveInitialState preceding marked suffix).Forall Valid := by
  unfold recursiveInitialState
  exact forall_append (run_specs_valid preceding)
    (.cons (contracted_run_spec_valid marked) (run_specs_valid suffix))

/-- Build the distinguished quotient block directly from a physical run of
    length at least three. -/
def contractedRunFromFull (leftPort rightPort : α) (fullSize : Nat)
    (long : 3 ≤ fullSize) : ContractedRunSpec α :=
  { left := leftPort
    right := rightPort
    quotientSize := fullSize - 1
    block := by omega }

/-- Deleting one internal atom is a strict decrease of the physical-size rank. -/
theorem size_rank_strict (fullSize : Nat) (long : 3 ≤ fullSize) :
    fullSize - 1 < fullSize := by
  omega

/-- The concrete marked component used by the recursive state carries that
    smaller rank, rather than an uninstantiated side condition. -/
theorem recursive_contraction_size_rank_strict
    (leftPort rightPort : α) (fullSize : Nat) (long : 3 ≤ fullSize) :
    (contractedRunFromFull leftPort rightPort fullSize long).quotientSize <
      fullSize := by
  exact size_rank_strict fullSize long

/-- Every recursive contraction starts in a valid abstract state, for arbitrary
    numbers and sizes of spectator runs. -/
theorem recursive_contraction_initial_valid
    (preceding : List (RunSpec α)) (leftPort rightPort : α) (fullSize : Nat)
    (long : 3 ≤ fullSize) (suffix : List (RunSpec α)) :
    (recursiveInitialState preceding
      (contractedRunFromFull leftPort rightPort fullSize long) suffix).Forall Valid := by
  exact recursive_initial_state_valid preceding
    (contractedRunFromFull leftPort rightPort fullSize long) suffix

theorem recursive_contraction_trace_valid
    (target : α → α → Bool) (events : List Event)
    (preceding : List (RunSpec α)) (leftPort rightPort : α) (fullSize : Nat)
    (long : 3 ≤ fullSize) (suffix : List (RunSpec α)) :
    (run target events
      (recursiveInitialState preceding
        (contractedRunFromFull leftPort rightPort fullSize long) suffix)).Forall Valid := by
  exact trace_valid target events
    (recursiveInitialState preceding
      (contractedRunFromFull leftPort rightPort fullSize long) suffix)
    (recursive_contraction_initial_valid
      preceding leftPort rightPort fullSize long suffix)

/-- Trace-wide potential preservation with no uninstantiated validity premise. -/
theorem recursive_contraction_trace_potential_identity
    (singleton block : Nat) (target : α → α → Bool)
    (events : List Event) (preceding : List (RunSpec α))
    (leftPort rightPort : α) (fullSize : Nat) (long : 3 ≤ fullSize)
    (suffix : List (RunSpec α)) :
    physicalPotential singleton block
        (quotientState
          (run target events
            (recursiveInitialState preceding
              (contractedRunFromFull leftPort rightPort fullSize long) suffix))) =
      physicalPotential singleton block
        (fullState
          (run target events
            (recursiveInitialState preceding
              (contractedRunFromFull leftPort rightPort fullSize long) suffix))) := by
  exact trace_potential_identity singleton block target events
    (recursiveInitialState preceding
      (contractedRunFromFull leftPort rightPort fullSize long) suffix)
    (recursive_contraction_initial_valid
      preceding leftPort rightPort fullSize long suffix)

end Pancake.LongBlockControllerBisimulation
