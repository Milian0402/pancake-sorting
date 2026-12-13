import Std

/-!
All-size simulation lemmas for the anchored terminal scan.

The finite policy stores only a bounded visible window.  The proof state also
carries a ghost prefix of the physical target-component cycle.  The ghost
prefix is not reconstructed from canonical endpoint identifiers.
-/

namespace Pancake.AnchoredCycleSimulation

structure GhostScan (α β : Type) where
  anchor : α
  visited : List α
  window : β

def forgetWindow (state : GhostScan α β) (nextWindow : γ) :
    GhostScan α γ :=
  ⟨state.anchor, state.visited, nextWindow⟩

theorem forgetWindow_preserves_anchor
    (state : GhostScan α β) (nextWindow : γ) :
    (forgetWindow state nextWindow).anchor = state.anchor := by
  rfl

theorem forgetWindow_preserves_visited
    (state : GhostScan α β) (nextWindow : γ) :
    (forgetWindow state nextWindow).visited = state.visited := by
  rfl

/-- The physical return port is the other endpoint of a block and the same
endpoint of a singleton. -/
def returnPort [DecidableEq α] (token : α × α) (entry : α) : Option α :=
  if entry = token.1 then
    some token.2
  else if entry = token.2 then
    some token.1
  else
    none

theorem singleton_return_port [DecidableEq α] (port : α) :
    returnPort (port, port) port = some port := by
  simp [returnPort]

theorem block_left_return_port [DecidableEq α] (left right : α) :
    returnPort (left, right) left = some right := by
  simp [returnPort]

theorem block_right_return_port [DecidableEq α] (left right : α)
    (different : right ≠ left) :
    returnPort (left, right) right = some left := by
  simp [returnPort, different]

/-- The next vertex of a simple directed cycle has not appeared in the
already-visited prefix.  The statement is decomposition-based, so it has no
finite-size cutoff and no index arithmetic. -/
theorem next_not_visited (anchor next : α) (visited rest : List α)
    (distinct : (anchor :: visited ++ next :: rest).Nodup) :
    next ∉ anchor :: visited := by
  induction visited generalizing anchor with
  | nil =>
      intro member
      have equal : next = anchor := by simpa using member
      have absent := (List.nodup_cons.mp distinct).1
      exact absent (by simp [equal])
  | cons first tail inductionHypothesis =>
      intro member
      have split : next = anchor ∨ next ∈ first :: tail := by
        simpa using member
      cases split with
      | inl equal =>
          have absent := (List.nodup_cons.mp distinct).1
          exact absent (by simp [equal])
      | inr inTail =>
          have tailDistinct :
              (first :: tail ++ next :: rest).Nodup :=
            (List.nodup_cons.mp distinct).2
          exact
            (inductionHypothesis
              (anchor := first)
              tailDistinct)
              inTail

def nextAfterPrefix (anchor : α) : List α → α
  | [] => anchor
  | next :: _ => next

/-- In a simple cycle represented as `anchor :: forward`, the directed scan
returns to the anchor exactly when no unvisited forward component remains. -/
theorem anchor_next_iff_wrap [DecidableEq α]
    (anchor : α) (remaining : List α)
    (anchorAbsent : anchor ∉ remaining) :
    nextAfterPrefix anchor remaining = anchor ↔ remaining = [] := by
  cases remaining with
  | nil =>
      simp [nextAfterPrefix]
  | cons next rest =>
      have different : next ≠ anchor := by
        intro equal
        apply anchorAbsent
        simp [equal]
      simp [nextAfterPrefix, different]

/-- Every proper physical advance strictly lowers the number of unvisited
components. -/
theorem unvisited_rank_strict (total visited : Nat)
    (proper : visited < total) :
    total - (visited + 1) < total - visited := by
  omega

/-- A finite sequence of visible-window updates cannot alter the ghost path. -/
theorem repeated_forgetting_preserves_visited
    (state : GhostScan α β) (windows : List β) :
    (windows.foldl
      (fun current nextWindow => forgetWindow current nextWindow)
      state).visited = state.visited := by
  induction windows generalizing state with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      simp [List.foldl, forgetWindow]
      exact inductionHypothesis (forgetWindow state head)

end Pancake.AnchoredCycleSimulation
