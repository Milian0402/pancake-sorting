import Std

/-!
Port-level all-size semantics of the anchored terminal scan.

A committed target component has a stable physical identity and two oriented
ports. An `OrientedCycle` is not merely a duplicate-free list: its recursive
`OrientedSuffix` witness proves that every current-outgoing to next-incoming
incidence is an actual target bond and that the final outgoing incidence closes
through the anchor incoming port. A `History` additionally proves that the
current component is the last visited component.

Advancing appends the next component to the stable visited prefix and preserves
all these invariants. Exact wraparound is therefore the only closing step.
-/

namespace Pancake.AnchoredPortCycle

structure Component (Identity : Type u) (Port : Type v) where
  identity : Identity
  incoming : Port
  outgoing : Port
deriving Repr

structure Observation (Identity : Type u) (Port : Type v) where
  sourcePort : Port
  targetPort : Port
  targetIdentity : Identity
  closes : Bool
deriving Repr

/-- A directed physical target bond, including both stable component identities
    and the exact oriented port incidences. -/
abbrev TargetBond (Identity : Type u) (Port : Type v) :=
  Identity → Port → Identity → Port → Prop

def walkFrom (anchor current : Component Identity Port) :
    List (Component Identity Port) → List (Observation Identity Port)
  | [] =>
      [{ sourcePort := current.outgoing
         targetPort := anchor.incoming
         targetIdentity := anchor.identity
         closes := true }]
  | next :: rest =>
      { sourcePort := current.outgoing
        targetPort := next.incoming
        targetIdentity := next.identity
        closes := false } ::
      walkFrom anchor next rest

def anchoredWalk (anchor : Component Identity Port)
    (forward : List (Component Identity Port)) :
    List (Observation Identity Port) :=
  walkFrom anchor anchor forward

/-- A physical block has two different oriented target ports. A singleton may
    use the same physical port for both incidences. -/
def HasOppositePorts (component : Component Identity Port) : Prop :=
  component.incoming ≠ component.outgoing

theorem nonclosure_uses_outgoing_and_next_incoming
    (anchor current next : Component Identity Port)
    (rest : List (Component Identity Port)) :
    walkFrom anchor current (next :: rest) =
      { sourcePort := current.outgoing
        targetPort := next.incoming
        targetIdentity := next.identity
        closes := false } ::
      walkFrom anchor next rest := by
  rfl

theorem closure_uses_anchor_return_port
    (anchor current : Component Identity Port) :
    walkFrom anchor current [] =
      [{ sourcePort := current.outgoing
         targetPort := anchor.incoming
         targetIdentity := anchor.identity
         closes := true }] := by
  rfl

theorem walk_is_nonempty (anchor current : Component Identity Port)
    (remaining : List (Component Identity Port)) :
    (walkFrom anchor current remaining).length > 0 := by
  cases remaining <;> simp [walkFrom]

def identities (components : List (Component Identity Port)) :
    List Identity :=
  components.map Component.identity

/-- Before wraparound, the physical successor's stable identity is absent from
    the stable visited prefix. -/
theorem next_identity_not_visited (anchor next : Identity)
    (visited rest : List Identity)
    (distinct : (anchor :: visited ++ next :: rest).Nodup) :
    next ∉ anchor :: visited := by
  induction visited generalizing anchor with
  | nil =>
      intro member
      have equal : next = anchor := by simpa using member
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

theorem next_component_identity_not_visited
    (anchor next : Component Identity Port)
    (visited rest : List (Component Identity Port))
    (distinct :
      (anchor.identity ::
        identities visited ++ next.identity :: identities rest).Nodup) :
    next.identity ∉ anchor.identity :: identities visited := by
  exact next_identity_not_visited anchor.identity next.identity
    (identities visited) (identities rest) distinct

/-- The last visited component, using the anchor before any advance. -/
def lastFrom (anchor : Component Identity Port) :
    List (Component Identity Port) → Component Identity Port
  | [] => anchor
  | next :: rest => lastFrom next rest

theorem lastFrom_append_singleton
    (anchor next : Component Identity Port)
    (visited : List (Component Identity Port)) :
    lastFrom anchor (visited ++ [next]) = next := by
  induction visited generalizing anchor with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      simpa [lastFrom] using (inductionHypothesis head)

/-- Recursive proof that the remaining oriented suffix follows actual target
    bonds and returns to the retained anchor through its incoming port. -/
inductive OrientedSuffix
    (target : TargetBond Identity Port)
    (anchor : Component Identity Port) :
    Component Identity Port → List (Component Identity Port) → Prop
  | close {current : Component Identity Port}
      (bond : target current.identity current.outgoing
        anchor.identity anchor.incoming) :
      OrientedSuffix target anchor current []
  | advance {current next : Component Identity Port}
      {rest : List (Component Identity Port)}
      (bond : target current.identity current.outgoing
        next.identity next.incoming)
      (tail : OrientedSuffix target anchor next rest) :
      OrientedSuffix target anchor current (next :: rest)

/-- A complete simple physical target-component cycle, oriented at `anchor`. -/
structure OrientedCycle {Identity : Type u} {Port : Type v}
    (target : TargetBond Identity Port) where
  anchor : Component Identity Port
  forward : List (Component Identity Port)
  distinct : (anchor.identity :: identities forward).Nodup
  bonds : OrientedSuffix target anchor anchor forward

/-- Runtime state after visiting `anchor :: visited`. The current component is
    proved to be the last member of that prefix. -/
structure History {Identity : Type u} {Port : Type v}
    (target : TargetBond Identity Port) where
  anchor : Component Identity Port
  current : Component Identity Port
  visited : List (Component Identity Port)
  remaining : List (Component Identity Port)
  current_is_last : current = lastFrom anchor visited
  distinct :
    (anchor.identity ::
      (identities visited ++ identities remaining)).Nodup
  bonds : OrientedSuffix target anchor current remaining

def initialHistory (cycle : OrientedCycle target) : History target :=
  { anchor := cycle.anchor
    current := cycle.anchor
    visited := []
    remaining := cycle.forward
    current_is_last := rfl
    distinct := by simpa [identities] using cycle.distinct
    bonds := cycle.bonds }

/-- Advance to the first remaining component. The new history contains the
    recursive tail target-bond witness, so repeated advances remain on the same
    oriented physical cycle. -/
def advanceHistory {Identity : Type u} {Port : Type v}
    {target : TargetBond Identity Port}
    (history : History target)
    (next : Component Identity Port)
    (rest : List (Component Identity Port))
    (remaining_eq : history.remaining = next :: rest)
    (tail : OrientedSuffix target history.anchor next rest) :
    History target :=
  { anchor := history.anchor
    current := next
    visited := history.visited ++ [next]
    remaining := rest
    current_is_last := by
      symm
      exact lastFrom_append_singleton
        history.anchor next history.visited
    distinct := by
      have distinct := history.distinct
      rw [remaining_eq] at distinct
      simpa [identities, List.map_append, List.append_assoc] using distinct
    bonds := tail }

/-- Advancing moves exactly one stable component from the remaining suffix to
    the visited prefix. It does not change the complete physical cycle order. -/
theorem advanceHistory_preserves_component_order
    {Identity : Type u} {Port : Type v}
    {target : TargetBond Identity Port}
    (history : History target)
    (next : Component Identity Port)
    (rest : List (Component Identity Port))
    (remaining_eq : history.remaining = next :: rest)
    (tail : OrientedSuffix target history.anchor next rest) :
    history.anchor ::
        (advanceHistory history next rest remaining_eq tail).visited ++
          (advanceHistory history next rest remaining_eq tail).remaining =
      history.anchor :: history.visited ++ history.remaining := by
  simp [advanceHistory, remaining_eq, List.append_assoc]

/-- A one-component physical target cycle closes immediately from the anchor's
    outgoing port to its incoming port. This is an actual target bond, not an
    abstract one-token terminal sink. -/
theorem one_component_cycle_closes
    {Identity : Type u} {Port : Type v}
    {target : TargetBond Identity Port}
    (cycle : OrientedCycle target)
    (no_forward : cycle.forward = []) :
    target cycle.anchor.identity cycle.anchor.outgoing
        cycle.anchor.identity cycle.anchor.incoming ∧
      anchoredWalk cycle.anchor cycle.forward =
        [{ sourcePort := cycle.anchor.outgoing
           targetPort := cycle.anchor.incoming
           targetIdentity := cycle.anchor.identity
           closes := true }] := by
  have suffix := cycle.bonds
  rw [no_forward] at suffix
  cases suffix with
  | close bond =>
      exact ⟨bond, by simp [anchoredWalk, no_forward, walkFrom]⟩

/-- For a one-component block, immediate closure uses the opposite physical
    anchor port. The source and return incidences therefore cannot collapse to
    one canonical endpoint. -/
theorem one_block_cycle_closes_through_opposite_port
    {Identity : Type u} {Port : Type v}
    {target : TargetBond Identity Port}
    (cycle : OrientedCycle target)
    (no_forward : cycle.forward = [])
    (block : HasOppositePorts cycle.anchor) :
    target cycle.anchor.identity cycle.anchor.outgoing
        cycle.anchor.identity cycle.anchor.incoming ∧
      cycle.anchor.outgoing ≠ cycle.anchor.incoming := by
  exact ⟨(one_component_cycle_closes cycle no_forward).1,
    Ne.symm block⟩

inductive StepKind where
  | advance
  | close
deriving Repr, DecidableEq

def stepKind : List (Component Identity Port) → StepKind
  | [] => .close
  | _ :: _ => .advance

theorem close_iff_no_remaining_components
    (remaining : List (Component Identity Port)) :
    stepKind remaining = .close ↔ remaining = [] := by
  cases remaining <;> simp [stepKind]

theorem advance_strictly_reduces_remaining
    (next : Component Identity Port)
    (rest : List (Component Identity Port)) :
    rest.length < (next :: rest).length := by
  simp

structure ProjectedRuntime {Identity : Type u} {Port : Type v}
    (target : TargetBond Identity Port) (Window : Type w) where
  history : History target
  window : Window

def projectWindow (state : ProjectedRuntime target Window)
    (projection : Window → OtherWindow) :
    ProjectedRuntime target OtherWindow :=
  { history := state.history, window := projection state.window }

theorem forgetting_preserves_anchor_visited_and_remaining
    (state : ProjectedRuntime target Window)
    (projection : Window → OtherWindow) :
    (projectWindow state projection).history = state.history := by
  rfl

/-- Exact all-size physical dichotomy. The theorem now requires and preserves
    an actual oriented target-cycle witness, not merely a duplicate-free list.
    Before wraparound the observation follows the current-outgoing to
    next-incoming target bond and reaches a new stable identity. At wraparound
    it follows the final target bond to the anchor incoming port. -/
theorem port_cycle_step_dichotomy
    (history : History target) :
    (history.remaining = [] ∧
      target history.current.identity history.current.outgoing
        history.anchor.identity history.anchor.incoming ∧
      walkFrom history.anchor history.current history.remaining =
        [{ sourcePort := history.current.outgoing
           targetPort := history.anchor.incoming
           targetIdentity := history.anchor.identity
           closes := true }]) ∨
    ∃ next rest,
      history.remaining = next :: rest ∧
      target history.current.identity history.current.outgoing
        next.identity next.incoming ∧
      walkFrom history.anchor history.current history.remaining =
        { sourcePort := history.current.outgoing
          targetPort := next.incoming
          targetIdentity := next.identity
          closes := false } ::
        walkFrom history.anchor next rest ∧
      next.identity ∉
        history.anchor.identity :: identities history.visited ∧
      rest.length < history.remaining.length ∧
      ∃ advanced : History target,
        advanced.anchor = history.anchor ∧
        advanced.current = next ∧
        advanced.visited = history.visited ++ [next] ∧
        advanced.remaining = rest := by
  cases remaining_eq : history.remaining with
  | nil =>
      left
      have suffix := history.bonds
      rw [remaining_eq] at suffix
      cases suffix with
      | close bond =>
          exact ⟨rfl, bond, rfl⟩
  | cons next rest =>
      right
      have suffix := history.bonds
      rw [remaining_eq] at suffix
      cases suffix with
      | advance bond tail =>
          refine ⟨next, rest, rfl, bond, ?_, ?_, ?_, ?_⟩
          · rfl
          · have distinct := history.distinct
            rw [remaining_eq] at distinct
            have normalized :
                (history.anchor.identity ::
                  identities history.visited ++
                    next.identity :: identities rest).Nodup := by
              simpa [identities, List.map_append, List.append_assoc]
                using distinct
            exact next_component_identity_not_visited
              history.anchor next
              history.visited rest normalized
          · simp
          · refine ⟨advanceHistory history next rest remaining_eq tail,
              rfl, rfl, rfl, rfl⟩

end Pancake.AnchoredPortCycle
