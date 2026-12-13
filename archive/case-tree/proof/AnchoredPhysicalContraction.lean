import Std

/-!
A physical contraction interface for anchored target-walk returns.

The target walk by itself does not make separated runs contiguous. This module
models the extra physical prefix reversals explicitly. Every component carries
an arbitrary nonempty pancake body, so a component-boundary reversal lifts to
one ordinary prefix reversal even when the intervening components are opaque.

A `ContractionWitness` ends with two target-bonded components physically
adjacent, then contracts that one boundary. The theorem proves strict component
descent and the exact near-record accounting bound. It does not claim that the
whole stack is one run; the contracted stack returns to the ordinary root.
-/

namespace Pancake.AnchoredPhysicalContraction

inductive Kind where
  | singleton
  | block
  deriving Repr, DecidableEq

structure Component (Identity : Type u) (Port : Type v)
    (Pancake : Type w) where
  identity : Identity
  topPort : Port
  bottomPort : Port
  body : List Pancake
  body_nonempty : body ≠ []
  kind : Kind

abbrev TargetBond (Identity : Type u) (Port : Type v) :=
  Identity → Port → Identity → Port → Prop

def turn (component : Component Identity Port Pancake) :
    Component Identity Port Pancake :=
  { identity := component.identity
    topPort := component.bottomPort
    bottomPort := component.topPort
    body := component.body.reverse
    body_nonempty := by simpa using component.body_nonempty
    kind := component.kind }

@[simp] theorem turn_kind (component : Component Identity Port Pancake) :
    (turn component).kind = component.kind := by
  rfl

@[simp] theorem turn_body (component : Component Identity Port Pancake) :
    (turn component).body = component.body.reverse := by
  rfl

def flatten (stack : List (Component Identity Port Pancake)) : List Pancake :=
  stack.flatMap Component.body

/-- Reverse a prefix ending at a component boundary. Every component in the
    prefix reverses internally as the physical prefix turns over. -/
def reversePrefix
    (front back : List (Component Identity Port Pancake)) :
    List (Component Identity Port Pancake) :=
  front.reverse.map turn ++ back

def physicalPrefix (cut : Nat) (stack : List Pancake) : List Pancake :=
  (stack.take cut).reverse ++ stack.drop cut

theorem flatten_reverse_turn
    (front : List (Component Identity Port Pancake)) :
    flatten (front.reverse.map turn) = (flatten front).reverse := by
  simp only [flatten, List.flatMap_map]
  rw [List.reverse_flatMap]
  rfl

/-- Component-boundary reversal is exactly a physical pancake-prefix reversal.
    No assumption is made about the sizes or contents of intervening bodies. -/
theorem component_reversal_lifts_through_opaque_intervals
    (front back : List (Component Identity Port Pancake)) :
    flatten (reversePrefix front back) =
      physicalPrefix (flatten front).length (flatten (front ++ back)) := by
  calc
    flatten (reversePrefix front back) =
        flatten (front.reverse.map turn) ++ flatten back := by
          simp [reversePrefix, flatten]
    _ = (flatten front).reverse ++ flatten back := by
          rw [flatten_reverse_turn]
    _ = physicalPrefix (flatten front).length
          (flatten (front ++ back)) := by
          simp [physicalPrefix, flatten]

/-- A nonempty component prefix gives a nonempty physical pancake prefix,
    because every opaque or visible component denotes a nonempty interval. -/
theorem physical_cut_is_positive
    (front : List (Component Identity Port Pancake))
    (nonempty : front ≠ []) :
    0 < (flatten front).length := by
  rw [List.length_pos_iff]
  cases front with
  | nil => contradiction
  | cons head tail =>
      simp only [flatten, List.flatMap_cons]
      intro empty
      have bodies := List.append_eq_nil_iff.mp empty
      exact head.body_nonempty bodies.1

@[simp] theorem reversePrefix_length
    (front back : List (Component Identity Port Pancake)) :
    (reversePrefix front back).length = (front ++ back).length := by
  simp [reversePrefix]

def weight : Kind → Nat
  | .singleton => 1799
  | .block => 2395

def potential (stack : List (Component Identity Port Pancake)) : Nat :=
  (stack.map (fun component => weight component.kind)).sum

@[simp] theorem reversePrefix_potential
    (front back : List (Component Identity Port Pancake)) :
    potential (reversePrefix front back) = potential (front ++ back) := by
  simp only [potential, reversePrefix, List.map_append, List.sum_append,
    List.map_map]
  rw [List.map_reverse, List.sum_reverse]
  rfl

/-- A trace contains only real, nonempty component-boundary prefix reversals. -/
inductive Trace :
    List (Component Identity Port Pancake) → Nat →
      List (Component Identity Port Pancake) → Prop
  | nil (stack) : Trace stack 0 stack
  | cons (front back : List (Component Identity Port Pancake))
      (positive : front ≠ []) {finish flips}
      (tail : Trace (reversePrefix front back) flips finish) :
      Trace (front ++ back) (flips + 1) finish

theorem trace_preserves_length (trace : Trace start cuts finish) :
    finish.length = start.length := by
  induction trace with
  | nil => rfl
  | cons front back positive tail inductionHypothesis =>
      simpa using inductionHypothesis

theorem trace_preserves_potential (trace : Trace start cuts finish) :
    potential finish = potential start := by
  induction trace with
  | nil => rfl
  | cons front back positive tail inductionHypothesis =>
      simpa using inductionHypothesis

def merge (left right : Component Identity Port Pancake) :
    Component Identity Port Pancake :=
  { identity := left.identity
    topPort := left.topPort
    bottomPort := right.bottomPort
    body := left.body ++ right.body
    body_nonempty := by
      intro empty
      have : left.body = [] := by
        exact List.append_eq_nil_iff.mp empty |>.1
      exact left.body_nonempty this
    kind := .block }

structure ContractionWitness
    (target : TargetBond Identity Port) (Pancake : Type w) where
  start : List (Component Identity Port Pancake)
  flips : Nat
  finish : List (Component Identity Port Pancake)
  trace : Trace start flips finish
  before : List (Component Identity Port Pancake)
  left : Component Identity Port Pancake
  right : Component Identity Port Pancake
  suffix : List (Component Identity Port Pancake)
  adjacent : finish = before ++ left :: right :: suffix
  bond : target left.identity left.bottomPort right.identity right.topPort
  budget : flips ≤ 2 ∨
    (flips = 3 ∧ left.kind = .block ∧ right.kind = .block)

def contracted {Identity : Type u} {Port : Type v} {Pancake : Type w}
    {target : TargetBond Identity Port}
    (witness : ContractionWitness target Pancake) :
    List (Component Identity Port Pancake) :=
  witness.before ++ merge witness.left witness.right :: witness.suffix

/-- Every retained witness contracts exactly one physical component boundary. -/
theorem contraction_strictly_reduces_component_count
    {Identity : Type u} {Port : Type v} {Pancake : Type w}
    {target : TargetBond Identity Port}
    (witness : ContractionWitness target Pancake) :
    (contracted witness).length < witness.start.length := by
  have lengthEq := trace_preserves_length witness.trace
  rw [witness.adjacent] at lengthEq
  simp [contracted] at lengthEq ⊢
  omega

/-- Exact near-record accounting. Two-flip contractions are always within 997
    units; a three-flip witness is admitted only for block-block contraction,
    whose larger potential drop leaves deficit 905. -/
theorem contraction_deficit_at_most_997
    {Identity : Type u} {Port : Type v} {Pancake : Type w}
    {target : TargetBond Identity Port}
    (witness : ContractionWitness target Pancake) :
    1100 * witness.flips + potential (contracted witness) ≤
      potential witness.start + 997 := by
  have potentialEq := trace_preserves_potential witness.trace
  rw [witness.adjacent] at potentialEq
  cases leftKind : witness.left.kind <;>
    cases rightKind : witness.right.kind <;>
      simp [potential, contracted, merge, weight, leftKind, rightKind]
        at potentialEq ⊢
  all_goals
    rcases witness.budget with short | ⟨three, leftBlock, rightBlock⟩
    · omega
    · simp_all <;> omega

/-- The contraction result is a root-reset state with one fewer component; it
    is not asserted to be terminal or physically one run. -/
theorem contraction_returns_to_smaller_root
    {Identity : Type u} {Port : Type v} {Pancake : Type w}
    {target : TargetBond Identity Port}
    (witness : ContractionWitness target Pancake) :
    (contracted witness).length < witness.start.length ∧
      1100 * witness.flips + potential (contracted witness) ≤
        potential witness.start + 997 := by
  exact ⟨contraction_strictly_reduces_component_count witness,
    contraction_deficit_at_most_997 witness⟩

end Pancake.AnchoredPhysicalContraction
