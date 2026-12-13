import Std

/-!
All-size local partition used by the ordinary root dispatcher.

After boundary normalization, every maximal committed run has size one or two.
A target neighbor outside the top run is therefore either a singleton, the left
endpoint of a block, or the right endpoint of a block. The Gates-
Papadimitriou root classifier is exactly the exhaustive decision tree below.
The final order bit distinguishes cases 8 and 9.

The list-splitting theorem records the separate all-size fact used by symbolic
gaps: any located physical component has arbitrary spectator prefixes and
suffixes, so a finite pattern gap may absorb any number of spectators.
-/

namespace Pancake.OrdinaryNormalizedDispatch

inductive EndpointRole where
  | singleton
  | left
  | right
  deriving Repr, DecidableEq

inductive RelativeOrder where
  | leftBeforeRight
  | rightBeforeLeft
  deriving Repr, DecidableEq

inductive RootContext where
  | singletonTop (first second : EndpointRole)
  | blockTop (leftOutside rightOutside : EndpointRole)
      (order : RelativeOrder)
  deriving Repr, DecidableEq

inductive RootCase where
  | case1 | case2 | case3
  | case4 | case5 | case6 | case7 | case8 | case9
  deriving Repr, DecidableEq


def classifySingleton (first second : EndpointRole) : RootCase :=
  if first = .singleton ∨ second = .singleton then
    .case1
  else if first = .left ∨ second = .left then
    .case2
  else
    .case3


def classifyBlock (leftOutside rightOutside : EndpointRole)
    (order : RelativeOrder) : RootCase :=
  match leftOutside with
  | .singleton => .case4
  | .left => .case5
  | .right =>
      match rightOutside with
      | .left => .case6
      | .right => .case7
      | .singleton =>
          match order with
          | .leftBeforeRight => .case8
          | .rightBeforeLeft => .case9


def classify : RootContext → RootCase
  | .singletonTop first second => classifySingleton first second
  | .blockTop leftOutside rightOutside order =>
      classifyBlock leftOutside rightOutside order

/-- Every normalized local root context selects a case by construction. -/
theorem classification_total (context : RootContext) :
    ∃ selected, classify context = selected := by
  exact ⟨classify context, rfl⟩

/-- The selected root case is unique. -/
theorem classification_unique (context : RootContext)
    (first second : RootCase)
    (firstProof : classify context = first)
    (secondProof : classify context = second) : first = second := by
  calc
    first = classify context := firstProof.symm
    _ = second := secondProof

/-- Singleton-top contexts partition exactly into cases 1, 2 and 3. -/
theorem singleton_partition (first second : EndpointRole) :
    classify (.singletonTop first second) = .case1 ∨
    classify (.singletonTop first second) = .case2 ∨
    classify (.singletonTop first second) = .case3 := by
  cases first <;> cases second <;>
    simp [classify, classifySingleton]

/-- Block-top contexts partition exactly into cases 4 through 9. -/
theorem block_partition (leftOutside rightOutside : EndpointRole)
    (order : RelativeOrder) :
    classify (.blockTop leftOutside rightOutside order) = .case4 ∨
    classify (.blockTop leftOutside rightOutside order) = .case5 ∨
    classify (.blockTop leftOutside rightOutside order) = .case6 ∨
    classify (.blockTop leftOutside rightOutside order) = .case7 ∨
    classify (.blockTop leftOutside rightOutside order) = .case8 ∨
    classify (.blockTop leftOutside rightOutside order) = .case9 := by
  cases leftOutside <;> cases rightOutside <;> cases order <;>
    simp [classify, classifyBlock]

/-- Any located element in an arbitrary finite spectator list has a prefix and
    suffix decomposition. This is the all-size semantics of one symbolic gap
    position and does not impose a bound on the number of spectators. -/
theorem member_split (value : α) (values : List α)
    (member : value ∈ values) :
    ∃ pre suf, values = pre ++ value :: suf := by
  induction values with
  | nil => simp at member
  | cons head tail inductionHypothesis =>
      have alternatives : value = head ∨ value ∈ tail := by
        simpa only [List.mem_cons] using member
      cases alternatives with
      | inl equal =>
          subst value
          exact ⟨[], tail, rfl⟩
      | inr contained =>
          rcases inductionHypothesis contained with
            ⟨pre, suf, decomposition⟩
          exact ⟨head :: pre, suf, by simp [decomposition]⟩

/-- A normalized run size is either singleton or block. -/
theorem normalized_run_shape (size : Nat) (positive : 1 ≤ size)
    (normalized : size ≤ 2) : size = 1 ∨ size = 2 := by
  omega

/-!
The preceding partition is deliberately small.  The definitions below are
the bridge which makes it applicable to a physical stack of arbitrary size.
A normalized physical run contains exactly one or two pancakes, so locating a
target pancake in such a run constructs its endpoint role rather than assuming
one.  All other runs are carried in lists and may therefore be arbitrarily
numerous.
-/

inductive NormalizedRun (α : Type) where
  | singleton (value : α)
  | block (left right : α)
  deriving Repr

namespace NormalizedRun

def values : NormalizedRun α → List α
  | .singleton value => [value]
  | .block left right => [left, right]

def endpointRole? [DecidableEq α] (value : α) :
    NormalizedRun α → Option EndpointRole
  | .singleton only => if value = only then some .singleton else none
  | .block left right =>
      if value = left then some .left
      else if value = right then some .right
      else none

/-- Membership in a normalized run always produces one of the three physical
    endpoint roles.  There is no internal position left to account for. -/
theorem endpointRole_total [DecidableEq α] (value : α)
    (run : NormalizedRun α) (member : value ∈ run.values) :
    ∃ role, run.endpointRole? value = some role := by
  cases run with
  | singleton only =>
      simp [values] at member
      subst value
      exact ⟨.singleton, by simp [endpointRole?]⟩
  | block left right =>
      simp [values] at member
      rcases member with equal | equal
      · subst value
        exact ⟨.left, by simp [endpointRole?]⟩
      · subst value
        by_cases same : right = left
        · subst right
          exact ⟨.left, by simp [endpointRole?]⟩
        · exact ⟨.right, by simp [endpointRole?, same]⟩

end NormalizedRun

/-- A located physical endpoint.  The proof field binds the finite role to
    the actual pancake and normalized run which produced it. -/
structure LocatedEndpoint (α : Type) [DecidableEq α] where
  value : α
  run : NormalizedRun α
  role : EndpointRole
  value_mem : value ∈ run.values
  role_eq : run.endpointRole? value = some role

/-- Construct a located endpoint from physical membership. -/
theorem locatedEndpoint_exists [DecidableEq α] (value : α)
    (run : NormalizedRun α) (member : value ∈ run.values) :
    ∃ located : LocatedEndpoint α,
      located.value = value ∧ located.run = run := by
  rcases run.endpointRole_total value member with ⟨role, roleProof⟩
  exact ⟨⟨value, run, role, member, roleProof⟩, rfl, rfl⟩

/-- The physical information needed at an ordinary root.  `remaining` is
    intentionally an arbitrary list: components not named by the local
    witnesses are spectators.  The target-edge and list-membership fields
    bind each local observation to the actual top run and physical stack.
    Endpoint roles are certified by `LocatedEndpoint.role_eq`, not supplied
    as unchecked tags. -/
inductive PhysicalRootContext (α : Type) [DecidableEq α]
    (targetAdjacent : α → α → Prop) where
  | singletonTop
      (top : α)
      (remaining : List (NormalizedRun α))
      (first second : LocatedEndpoint α)
      (first_mem : first.run ∈ remaining)
      (second_mem : second.run ∈ remaining)
      (first_target : targetAdjacent top first.value)
      (second_target : targetAdjacent top second.value)
  | blockTop
      (topLeft topRight : α)
      (remaining : List (NormalizedRun α))
      (leftOutside rightOutside : LocatedEndpoint α)
      (leftIndex rightIndex : Nat)
      (left_at : remaining[leftIndex]? = some leftOutside.run)
      (right_at : remaining[rightIndex]? = some rightOutside.run)
      (top_bond : targetAdjacent topLeft topRight)
      (left_target : targetAdjacent topLeft leftOutside.value)
      (right_target : targetAdjacent topRight rightOutside.value)

def physicalOrder (leftIndex rightIndex : Nat) : RelativeOrder :=
  if leftIndex < rightIndex then .leftBeforeRight else .rightBeforeLeft

def physicalRootContext [DecidableEq α] {targetAdjacent : α → α → Prop} :
    PhysicalRootContext α targetAdjacent → RootContext
  | .singletonTop _ _ first second _ _ _ _ =>
      .singletonTop first.role second.role
  | .blockTop _ _ _ leftOutside rightOutside leftIndex rightIndex
      _ _ _ _ _ =>
      .blockTop leftOutside.role rightOutside.role
        (physicalOrder leftIndex rightIndex)

def classifyPhysical [DecidableEq α] {targetAdjacent : α → α → Prop}
    (context : PhysicalRootContext α targetAdjacent) : RootCase :=
  classify (physicalRootContext context)

/-- Every arbitrary-size normalized physical root context has exactly one
    ordinary root dispatch. -/
theorem physical_classification_total [DecidableEq α]
    {targetAdjacent : α → α → Prop}
    (context : PhysicalRootContext α targetAdjacent) :
    ∃ selected : RootCase,
      classifyPhysical context = selected ∧
      ∀ candidate, classifyPhysical context = candidate →
        candidate = selected := by
  refine ⟨classifyPhysical context, rfl, ?_⟩
  intro candidate candidateProof
  exact candidateProof.symm

/-- The physical constructor lands in the archived nine-case root grammar,
    with the singleton/block top split preserved. -/
theorem physical_partition [DecidableEq α]
    {targetAdjacent : α → α → Prop}
    (context : PhysicalRootContext α targetAdjacent) :
    (classifyPhysical context = .case1 ∨
      classifyPhysical context = .case2 ∨
      classifyPhysical context = .case3) ∨
    (classifyPhysical context = .case4 ∨
      classifyPhysical context = .case5 ∨
      classifyPhysical context = .case6 ∨
      classifyPhysical context = .case7 ∨
      classifyPhysical context = .case8 ∨
      classifyPhysical context = .case9) := by
  cases context with
  | singletonTop top remaining first second firstMem secondMem
      firstTarget secondTarget =>
      left
      simpa [classifyPhysical, physicalRootContext] using
        singleton_partition first.role second.role
  | blockTop topLeft topRight remaining leftOutside rightOutside
      leftIndex rightIndex leftAt rightAt topBond leftTarget rightTarget =>
      right
      simpa [classifyPhysical, physicalRootContext] using
        block_partition leftOutside.role rightOutside.role
          (physicalOrder leftIndex rightIndex)

inductive Attachment where
  | floating
  | top
  | bottom
  | both
  deriving Repr, DecidableEq

inductive ObservationCell where
  | coincidence (visibleIndex : Nat)
  | gap (visibleBefore : Nat) (role : EndpointRole)
      (attachment : Attachment)
  deriving Repr, DecidableEq

def countVisible (visible : α → Bool) : List α → Nat
  | [] => 0
  | head :: tail =>
      (if visible head then 1 else 0) + countVisible visible tail

def boundaryAttachment (above below : Bool) : Attachment :=
  match above, below with
  | false, false => .floating
  | true, false => .top
  | false, true => .bottom
  | true, true => .both

def lastVisible (visible : α → Bool) (values : List α) : Bool :=
  match values.reverse with
  | [] => false
  | value :: _ => visible value

def firstVisible (visible : α → Bool) : List α → Bool
  | [] => false
  | value :: _ => visible value

/-- Quantize an observation after splitting the physical component list at
    the located target.  Invisible components in `before` and `after` are
    arbitrary spectators absorbed by the surrounding symbolic gap. -/
def observationFromSplit (visible : α → Bool)
    (before after : List α) (target : α) (role : EndpointRole) :
    ObservationCell :=
  if visible target then
    .coincidence (countVisible visible before)
  else
    .gap
      (countVisible visible before)
      role
      (boundaryAttachment
        (lastVisible visible before)
        (firstVisible visible after))

/-- Locating a target in any finite physical component list always gives a
    finite observation cell.  The prefix and suffix are unbounded lists, so
    this theorem does not impose a permutation-size or spectator cutoff. -/
theorem observation_partition_total (visible : α → Bool)
    (values : List α) (target : α) (member : target ∈ values)
    (role : EndpointRole) :
    ∃ before after cell,
      values = before ++ target :: after ∧
      observationFromSplit visible before after target role = cell := by
  rcases member_split target values member with
    ⟨before, after, decomposition⟩
  exact ⟨before, after,
    observationFromSplit visible before after target role,
    decomposition, rfl⟩

/-- Inserting arbitrarily many invisible spectators does not change a gap's
    visible-object anchor. -/
theorem invisible_spectators_absorbed (visible : α → Bool)
    (spectators values : List α)
    (invisible : ∀ value ∈ spectators, visible value = false) :
    countVisible visible (spectators ++ values) =
      countVisible visible values := by
  induction spectators with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      have headInvisible : visible head = false :=
        invisible head (by simp)
      have tailInvisible : ∀ value ∈ tail, visible value = false := by
        intro value valueInTail
        exact invisible value (by simp [valueInTail])
      simp [countVisible, headInvisible,
        inductionHypothesis tailInvisible]

end Pancake.OrdinaryNormalizedDispatch
