import Std

/-!
All-size physical semantics for the bounded anchored terminal policies.

The executable policy stores stable physical component identities outside its
bounded canonical window. A physical target-component cycle is oriented once
at the anchor. The visited components are a prefix of that orientation; the
remaining components are its suffix. Canonical endpoint names are therefore
only a window representation and never a progress measure.
-/

namespace Pancake.AnchoredPhysicalProjection

structure Ports (α : Type u) where
  entry : α
  other : α
deriving Repr

def returnPort [DecidableEq α] (entry : α) (ports : α × α) : α :=
  if entry = ports.1 then ports.2 else ports.1

theorem singleton_return_port [DecidableEq α] (a : α) :
    returnPort a (a, a) = a := by
  simp [returnPort]

theorem block_left_return_port [DecidableEq α] (left right : α) :
    returnPort left (left, right) = right := by
  simp [returnPort]

theorem block_right_return_port [DecidableEq α] (left right : α)
    (different : right ≠ left) :
    returnPort right (left, right) = left := by
  simp [returnPort, different]

/-- In an oriented simple cycle, the next component before wraparound has not
    appeared in the visited prefix. This is the stable-identity fact that
    prevents a forgotten physical component from becoming fresh merely because
    the bounded window assigns it a new canonical name. -/
theorem advance_component_not_visited (anchor next : α)
    (visited rest : List α)
    (distinct : (anchor :: visited ++ next :: rest).Nodup) :
    next ∉ anchor :: visited := by
  induction visited generalizing anchor with
  | nil =>
      intro member
      have equal : next = anchor := by
        simpa using member
      have absent := (List.nodup_cons.mp distinct).1
      apply absent
      subst next
      simp
  | cons head tail inductionHypothesis =>
      have anchorAbsent := (List.nodup_cons.mp distinct).1
      have tailDistinct := (List.nodup_cons.mp distinct).2
      have nextAbsent : next ∉ head :: tail := by
        exact inductionHypothesis head tailDistinct
      intro member
      have cases : next = anchor ∨ next ∈ head :: tail := by
        simpa only [List.mem_cons] using member
      cases cases with
      | inl equal =>
          apply anchorAbsent
          subst next
          simp
      | inr contained =>
          exact nextAbsent contained

inductive PhysicalNext (α : Type u) where
  | advance (component : α)
  | close
deriving Repr, DecidableEq

/-- `remaining = []` is exactly physical wraparound to the retained anchor. -/
def physicalNext (remaining : List α) : PhysicalNext α :=
  match remaining with
  | [] => .close
  | next :: _ => .advance next

theorem return_to_anchor_iff_wrap (remaining : List α) :
    physicalNext remaining = PhysicalNext.close ↔ remaining = [] := by
  cases remaining <;> simp [physicalNext]

theorem advance_result (next : α) (rest : List α) :
    physicalNext (next :: rest) = PhysicalNext.advance next := by
  rfl

/-- One nonclosure observation removes exactly one physical component from the
    unvisited suffix, independently of the bounded window representation. -/
theorem scan_rank_strict (next : α) (rest : List α) :
    rest.length < (next :: rest).length := by
  simp

structure ExternalHistory (α : Type u) where
  anchor : α
  visited : List α
  remaining : List α
deriving Repr

structure RuntimeState (α : Type u) (β : Type v) where
  history : ExternalHistory α
  window : β
deriving Repr

def forgetWindow (state : RuntimeState α β) (project : β → γ) :
    RuntimeState α γ :=
  { history := state.history, window := project state.window }

/-- Forgetting or canonical renaming changes only the finite policy projection.
    The stable physical anchor, visited prefix and remaining suffix are
    definitionally unchanged. -/
theorem window_forgetting_preserves_physical_history
    (state : RuntimeState α β) (project : β → γ) :
    (forgetWindow state project).history = state.history := by
  rfl

theorem repeated_window_forgetting_preserves_history
    (state : RuntimeState α β) (first : β → γ) (second : γ → δ) :
    (forgetWindow (forgetWindow state first) second).history =
      state.history := by
  rfl

inductive IdentityDecision where
  | close
  | advance
  | rejectRevisit
deriving Repr, DecidableEq

def classifyIdentity [DecidableEq α] (anchor next : α)
    (visited : List α) : IdentityDecision :=
  if next = anchor then .close
  else if next ∈ visited then .rejectRevisit
  else .advance

theorem anchor_identity_closes [DecidableEq α] (anchor : α)
    (visited : List α) :
    classifyIdentity anchor anchor visited = .close := by
  simp [classifyIdentity]

theorem fresh_identity_advances [DecidableEq α] (anchor next : α)
    (visited : List α) (different : next ≠ anchor)
    (fresh : next ∉ visited) :
    classifyIdentity anchor next visited = .advance := by
  simp [classifyIdentity, different, fresh]

theorem old_nonanchor_identity_rejected [DecidableEq α]
    (anchor next : α) (visited : List α)
    (different : next ≠ anchor) (old : next ∈ visited) :
    classifyIdentity anchor next visited = .rejectRevisit := by
  simp [classifyIdentity, different, old]

/-- The two all-size facts used by the runtime wrapper. A nonempty remainder
    advances to a stable identity not in the physical visited prefix; an empty
    remainder is the unique wraparound event. -/
theorem physical_step_dichotomy (anchor : α) (visited remaining : List α)
    (distinct : (anchor :: visited ++ remaining).Nodup) :
    (remaining = [] ∧ physicalNext remaining = .close) ∨
      ∃ next rest,
        remaining = next :: rest ∧
        physicalNext remaining = .advance next ∧
        next ∉ anchor :: visited ∧
        rest.length < remaining.length := by
  cases remaining with
  | nil =>
      exact Or.inl ⟨rfl, rfl⟩
  | cons next rest =>
      right
      refine ⟨next, rest, rfl, rfl, ?_, by simp⟩
      exact advance_component_not_visited anchor next visited rest distinct

end Pancake.AnchoredPhysicalProjection
