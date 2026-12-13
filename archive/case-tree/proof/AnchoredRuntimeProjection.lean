import proof.AnchoredPortCycle

/-!
Projection of an actual stable-identity target-cycle history into the finite
classes consumed by the anchored policy tables.

The runtime first takes one physical step from `History`. Only afterwards does
it ask whether the reached stable component identity is visible in the bounded
window. Thus a step is exactly one of:

* close, with an actual final target bond to the anchor incoming port and an
  empty remaining suffix;
* visible advance to a fresh stable identity;
* hidden advance to a fresh stable identity, carrying one of the three local
  token shapes.

Changing or forgetting the finite visibility map cannot alter the physical
history, target bonds, visited prefix, or remaining suffix.
-/

namespace Pancake.AnchoredRuntimeProjection

open Pancake.AnchoredPortCycle

inductive LocalShape where
  | singleton
  | forwardBlock
  | reverseBlock
  deriving Repr, DecidableEq

/-- The finite token shape is tied to the component's actual oriented ports.
    A singleton has one physical port; either block orientation has two. -/
def ShapeValid (component : Component Identity Port) : LocalShape → Prop
  | .singleton => component.incoming = component.outgoing
  | .forwardBlock | .reverseBlock =>
      HasOppositePorts component

inductive ProjectedStep where
  | close
  | visibleAdvance (index : Nat)
  | hiddenAdvance (shape : LocalShape)
  deriving Repr, DecidableEq

structure RuntimeState {Identity : Type u} {Port : Type v}
    (target : TargetBond Identity Port) where
  history : History target
  visible : Identity → Option Nat
  shape : Identity → LocalShape
  shape_valid : ∀ component,
    component ∈ history.anchor :: history.visited ++ history.remaining →
      ShapeValid component (shape component.identity)


def classifyStep (state : RuntimeState target) : ProjectedStep :=
  match state.history.remaining with
  | [] => .close
  | next :: _ =>
      match state.visible next.identity with
      | some index => .visibleAdvance index
      | none => .hiddenAdvance (state.shape next.identity)


def replaceWindow {Identity : Type u} {Port : Type v}
    {target : TargetBond Identity Port}
    (state : RuntimeState target)
    (visible : Identity → Option Nat) : RuntimeState target :=
  { history := state.history
    visible := visible
    shape := state.shape
    shape_valid := state.shape_valid }

/-- Forgetting or recanonicalizing the bounded window leaves the actual
    physical history byte-for-byte unchanged. -/
theorem replace_window_preserves_history
    {Identity : Type u} {Port : Type v}
    {target : TargetBond Identity Port}
    (state : RuntimeState target)
    (visible : Identity → Option Nat) :
    (replaceWindow state visible).history = state.history := by
  rfl

/-- Forgetting visibility preserves every stable identity in the physical
    history, not just its current component. -/
theorem replace_window_preserves_stable_identities
    {Identity : Type u} {Port : Type v}
    {target : TargetBond Identity Port}
    (state : RuntimeState target)
    (visible : Identity → Option Nat) :
    identities (replaceWindow state visible).history.visited =
        identities state.history.visited ∧
      identities (replaceWindow state visible).history.remaining =
        identities state.history.remaining := by
  exact ⟨rfl, rfl⟩

/-- The projected classifier is sound for every actual physical history. It
    also returns the advanced `History`, so the same invariant is executable at
    the next policy observation. -/
theorem projected_step_dichotomy
    {Identity : Type u} {Port : Type v}
    {target : TargetBond Identity Port}
    (state : RuntimeState target) :
    (state.history.remaining = [] ∧
      classifyStep state = .close ∧
      target state.history.current.identity
        state.history.current.outgoing
        state.history.anchor.identity
        state.history.anchor.incoming) ∨
    ∃ next rest, ∃ advanced : History target,
      state.history.remaining = next :: rest ∧
      target state.history.current.identity
        state.history.current.outgoing next.identity next.incoming ∧
      next.identity ∉
        state.history.anchor.identity :: identities state.history.visited ∧
      rest.length < state.history.remaining.length ∧
      advanced.anchor = state.history.anchor ∧
      advanced.current = next ∧
      advanced.visited = state.history.visited ++ [next] ∧
      advanced.remaining = rest ∧
      ((∃ index,
          state.visible next.identity = some index ∧
          classifyStep state = .visibleAdvance index) ∨
        (state.visible next.identity = none ∧
          classifyStep state =
            .hiddenAdvance (state.shape next.identity) ∧
          ShapeValid next (state.shape next.identity))) := by
  rcases port_cycle_step_dichotomy state.history with closing | advancing
  · rcases closing with ⟨remaining, bond, _walk⟩
    left
    exact ⟨remaining, by simp [classifyStep, remaining], bond⟩
  · rcases advancing with
      ⟨next, rest, remaining, bond, _walk, fresh, rank,
        advanced, anchorEq, currentEq, visitedEq, remainingEq⟩
    right
    refine ⟨next, rest, advanced, remaining, bond, fresh, rank,
      anchorEq, currentEq, visitedEq, remainingEq, ?_⟩
    cases visibility : state.visible next.identity with
    | none =>
        right
        refine ⟨rfl, by simp [classifyStep, remaining, visibility], ?_⟩
        apply state.shape_valid next
        simp [remaining]
    | some index =>
        left
        exact ⟨index, rfl,
          by simp [classifyStep, remaining, visibility]⟩

/-- Every hidden physical component has exactly one of the three finite local
    token shapes because the runtime shape function is total. -/
theorem hidden_shape_total
    {Identity : Type u} {Port : Type v}
    {target : TargetBond Identity Port}
    (state : RuntimeState target)
    (identity : Identity) :
    state.shape identity = .singleton ∨
    state.shape identity = .forwardBlock ∨
    state.shape identity = .reverseBlock := by
  cases state.shape identity <;> simp

/-- If the retained anchor is a block, its shape witness proves that the
    incoming return port is physically opposite its outgoing port. -/
theorem block_anchor_has_opposite_return_port
    {Identity : Type u} {Port : Type v}
    {target : TargetBond Identity Port}
    (state : RuntimeState target)
    (block : state.shape state.history.anchor.identity = .forwardBlock ∨
      state.shape state.history.anchor.identity = .reverseBlock) :
    state.history.anchor.outgoing ≠ state.history.anchor.incoming := by
  have valid := state.shape_valid state.history.anchor (by simp)
  cases block with
  | inl forward =>
      rw [forward] at valid
      exact Ne.symm valid
  | inr reverse =>
      rw [reverse] at valid
      exact Ne.symm valid

end Pancake.AnchoredRuntimeProjection
