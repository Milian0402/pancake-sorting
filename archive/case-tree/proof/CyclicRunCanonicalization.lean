import Std

/-!
A single undirected target-cycle run is a rotation of the canonical order or the
reverse of such a rotation. The list identities below canonicalize a forward
rotation in at most three prefix reversals and a reversed rotation in at most
four. Prefixes of length zero or one may be omitted, so these are upper bounds.
-/

namespace Pancake.CyclicRunCanonicalization

inductive Direction where
  | forward
  | reverse
  deriving Repr, DecidableEq

def targetStep (successor predecessor : α → α) : Direction → α → α
  | .forward => successor
  | .reverse => predecessor

/-- Materialize a path whose edges all belong to one target cycle. -/
def cycleWalk (successor predecessor : α → α) (start : α) :
    List Direction → List α
  | [] => [start]
  | direction :: rest =>
      start :: cycleWalk successor predecessor
        (targetStep successor predecessor direction start) rest

/-- A nonempty physical stack path whose consecutive committed bonds are edges
    of the target cycle. -/
inductive TargetPath (successor predecessor : α → α) : List α → Prop where
  | singleton (value : α) : TargetPath successor predecessor [value]
  | cons (first second : α) (rest : List α)
      (edge : second = successor first ∨ second = predecessor first)
      (tail : TargetPath successor predecessor (second :: rest)) :
      TargetPath successor predecessor (first :: second :: rest)

/-- Extract the actual forward/reverse choice on every committed path edge. -/
theorem target_path_materializes
    (successor predecessor : α → α)
    (start : α) (rest : List α)
    (path : TargetPath successor predecessor (start :: rest)) :
    ∃ directions,
      cycleWalk successor predecessor start directions = start :: rest := by
  induction rest generalizing start with
  | nil => exact ⟨[], rfl⟩
  | cons second tail inductionHypothesis =>
      cases path with
      | cons first actualSecond actualTail edge remainingPath =>
          have materialized := inductionHypothesis second remainingPath
          rcases materialized with ⟨directions, equal⟩
          cases edge with
          | inl forward =>
              subst second
              exact ⟨Direction.forward :: directions, by
                simp [cycleWalk, targetStep, equal]⟩
          | inr reverse =>
              subst second
              exact ⟨Direction.reverse :: directions, by
                simp [cycleWalk, targetStep, equal]⟩

private theorem start_mem_cycleWalk
    (successor predecessor : α → α) (start : α)
    (directions : List Direction) :
    start ∈ cycleWalk successor predecessor start directions := by
  cases directions <;> simp [cycleWalk]

/-- A simple target-cycle walk cannot change direction: doing so would return
    to the vertex from two steps earlier. -/
private theorem first_two_directions_equal
    (successor predecessor : α → α)
    (inverseForward : ∀ value, predecessor (successor value) = value)
    (inverseReverse : ∀ value, successor (predecessor value) = value)
    (start : α) (first second : Direction) (rest : List Direction)
    (simple :
      (cycleWalk successor predecessor start (first :: second :: rest)).Nodup) :
    first = second := by
  cases first <;> cases second
  · rfl
  · have absent := (List.nodup_cons.mp simple).1
    have repeated : start ∈
        cycleWalk successor predecessor (successor start)
          (Direction.reverse :: rest) := by
      simp only [cycleWalk, targetStep, inverseForward]
      exact List.mem_cons.mpr
        (Or.inr (start_mem_cycleWalk successor predecessor start rest))
    exact (absent repeated).elim
  · have absent := (List.nodup_cons.mp simple).1
    have repeated : start ∈
        cycleWalk successor predecessor (predecessor start)
          (Direction.forward :: rest) := by
      simp only [cycleWalk, targetStep, inverseReverse]
      exact List.mem_cons.mpr
        (Or.inr (start_mem_cycleWalk successor predecessor start rest))
    exact (absent repeated).elim
  · rfl

/-- Every direction in a nonempty simple target-cycle walk equals its first
    direction. This is the all-size graph bridge behind the rotation claim. -/
theorem simple_cycle_walk_has_one_orientation
    (successor predecessor : α → α)
    (inverseForward : ∀ value, predecessor (successor value) = value)
    (inverseReverse : ∀ value, successor (predecessor value) = value)
    (start : α) (first : Direction) (rest : List Direction)
    (simple :
      (cycleWalk successor predecessor start (first :: rest)).Nodup) :
    ∀ direction, direction ∈ first :: rest → direction = first := by
  induction rest generalizing start first with
  | nil => simp
  | cons second tail inductionHypothesis =>
      have equal := first_two_directions_equal successor predecessor
        inverseForward inverseReverse start first second tail simple
      subst second
      have tailSimple :
          (cycleWalk successor predecessor
            (targetStep successor predecessor first start)
            (first :: tail)).Nodup := by
        exact (List.nodup_cons.mp simple).2
      have tailOrientation := inductionHypothesis
        (start := targetStep successor predecessor first start)
        (first := first) tailSimple
      intro direction member
      have cases := List.mem_cons.mp member
      cases cases with
      | inl isFirst => exact isFirst
      | inr inTail => exact tailOrientation direction inTail

/-- Empty walks are trivial; every nonempty simple walk chooses one global
    orientation of the target cycle. -/
theorem simple_cycle_path_representation
    (successor predecessor : α → α)
    (inverseForward : ∀ value, predecessor (successor value) = value)
    (inverseReverse : ∀ value, successor (predecessor value) = value)
    (start : α) (directions : List Direction)
    (simple : (cycleWalk successor predecessor start directions).Nodup) :
    directions = [] ∨
      ∃ orientation, ∀ direction, direction ∈ directions →
        direction = orientation := by
  cases directions with
  | nil => exact Or.inl rfl
  | cons first rest =>
      exact Or.inr ⟨first,
        simple_cycle_walk_has_one_orientation successor predecessor
          inverseForward inverseReverse start first rest simple⟩

/-- Full graph statement used by terminal canonicalization: a duplicate-free
    physical path made of target-cycle bonds materializes as one globally
    oriented cycle walk. -/
theorem simple_target_path_has_cycle_orientation
    (successor predecessor : α → α)
    (inverseForward : ∀ value, predecessor (successor value) = value)
    (inverseReverse : ∀ value, successor (predecessor value) = value)
    (start : α) (rest : List α)
    (path : TargetPath successor predecessor (start :: rest))
    (simple : (start :: rest).Nodup) :
    ∃ directions,
      cycleWalk successor predecessor start directions = start :: rest ∧
      (directions = [] ∨
        ∃ orientation, ∀ direction, direction ∈ directions →
          direction = orientation) := by
  rcases target_path_materializes successor predecessor start rest path with
    ⟨directions, materializes⟩
  have walkSimple :
      (cycleWalk successor predecessor start directions).Nodup := by
    rw [materializes]
    exact simple
  exact ⟨directions, materializes,
    simple_cycle_path_representation successor predecessor
      inverseForward inverseReverse start directions walkSimple⟩


def flipPrefix (cut : Nat) (stack : List α) : List α :=
  (stack.take cut).reverse ++ stack.drop cut

private theorem flipPrefix_append_left (left right : List α) :
    flipPrefix left.length (left ++ right) = left.reverse ++ right := by
  simp [flipPrefix]

private theorem flipPrefix_all (stack : List α) :
    flipPrefix stack.length stack = stack.reverse := by
  simp [flipPrefix]

/-- Write the target order as `front ++ back`. A forward cyclic rotation is
    `back ++ front`. -/
theorem forward_rotation (front back : List α) :
    flipPrefix front.length
      (flipPrefix (front.length + back.length)
        (flipPrefix back.length (back ++ front))) =
      front ++ back := by
  rw [flipPrefix_append_left]
  have h : front.length + back.length = (back.reverse ++ front).length := by
    simp [Nat.add_comm]
  rw [h, flipPrefix_all]
  rw [List.reverse_append, List.reverse_reverse]
  simpa using (flipPrefix_append_left front.reverse back)

/-- A reversed cyclic rotation first becomes the corresponding forward rotation
    after one full prefix reversal. -/
theorem reversed_rotation (front back : List α) :
    flipPrefix front.length
      (flipPrefix (front.length + back.length)
        (flipPrefix back.length
          (flipPrefix (front.length + back.length)
            ((back ++ front).reverse)))) =
      front ++ back := by
  have first_flip :
      flipPrefix (front.length + back.length) ((back ++ front).reverse) =
        back ++ front := by
    have h : front.length + back.length = ((back ++ front).reverse).length := by
      simp
    rw [h, flipPrefix_all, List.reverse_reverse]
  rw [first_flip]
  exact forward_rotation front back

end Pancake.CyclicRunCanonicalization
