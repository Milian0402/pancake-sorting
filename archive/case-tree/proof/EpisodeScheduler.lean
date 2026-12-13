import Std

/-!
Atomic episode scheduler for the normalized record controller.

Normalization is inspected only at a root episode boundary, before any paid
prefix reversal. A boundary action is therefore either:

* a zero-flip normalization step with nonincreasing potential and strict size
  rank; or
* one complete ordinary macro carrying its already verified payment
  inequality.

Observation dispatch is read-only and belongs to selection of the atomic macro;
it is not a paid transition. There is deliberately no constructor for
interrupting a macro after a proper prefix of its flips. The trace theorem below
therefore telescopes only complete certified episodes.
-/

namespace Pancake.EpisodeScheduler

inductive Kind where
  | normalize
  | ordinary
  deriving Repr, DecidableEq

structure Episode (flipCost : Nat) where
  kind : Kind
  beforePotential : Nat
  afterPotential : Nat
  physicalFlips : Nat
  sizeBefore : Nat
  sizeAfter : Nat
  pays : flipCost * physicalFlips + afterPotential ≤ beforePotential
  normalizationZeroFlip : kind = .normalize → physicalFlips = 0
  normalizationStrictSize : kind = .normalize → sizeAfter < sizeBefore
  ordinarySizeUnchangedDuringMacro : kind = .ordinary → sizeAfter = sizeBefore

/-- A scheduler action is atomic. No paid proper-prefix action exists. -/
inductive BoundaryAction (flipCost : Nat) where
  | normalize (episode : Episode flipCost)
      (kind : episode.kind = .normalize)
  | ordinaryMacro (episode : Episode flipCost)
      (kind : episode.kind = .ordinary)


def BoundaryAction.episode : BoundaryAction flipCost → Episode flipCost
  | .normalize episode _ => episode
  | .ordinaryMacro episode _ => episode


def totalCharge (flipCost : Nat) : List (Episode flipCost) → Nat
  | [] => 0
  | episode :: rest =>
      flipCost * episode.physicalFlips + totalCharge flipCost rest

/-- Consecutive complete episodes with matching boundary potentials. -/
inductive Chain (flipCost : Nat) :
    Nat → Nat → List (Episode flipCost) → Prop
  | nil (potential : Nat) : Chain flipCost potential potential []
  | cons (episode : Episode flipCost)
      (rest : List (Episode flipCost)) (finish : Nat)
      (tail : Chain flipCost episode.afterPotential finish rest) :
      Chain flipCost episode.beforePotential finish (episode :: rest)

/-- Complete certified episodes telescope. -/
theorem chain_pays (chain : Chain flipCost start finish episodes) :
    totalCharge flipCost episodes + finish ≤ start := by
  induction chain with
  | nil potential =>
      simp [totalCharge]
  | cons episode rest finish tail inductionHypothesis =>
      simp only [totalCharge]
      calc
        flipCost * episode.physicalFlips + totalCharge flipCost rest + finish =
            flipCost * episode.physicalFlips +
              (totalCharge flipCost rest + finish) := by
                simp [Nat.add_assoc]
        _ ≤ flipCost * episode.physicalFlips + episode.afterPotential :=
          Nat.add_le_add_left inductionHypothesis _
        _ ≤ episode.beforePotential := episode.pays

def Chain.charge
    (_chain : Chain flipCost start finish episodes) : Nat :=
  totalCharge flipCost episodes

theorem Chain.charge_pays
    (chain : Chain flipCost start finish episodes) :
    chain.charge + finish ≤ start := by
  exact chain_pays chain

/-- A normalization action carries no paid prefix. -/
theorem normalization_has_zero_charge
    (action : BoundaryAction flipCost)
    (kind : action.episode.kind = .normalize) :
    action.episode.physicalFlips = 0 := by
  exact action.episode.normalizationZeroFlip kind

/-- Any paid action selected at a boundary is a complete ordinary macro. -/
theorem positive_flip_action_is_complete_macro
    (action : BoundaryAction flipCost)
    (positive : 0 < action.episode.physicalFlips) :
    action.episode.kind = .ordinary := by
  cases action with
  | normalize episode kind =>
      change 0 < episode.physicalFlips at positive
      have zero := episode.normalizationZeroFlip kind
      omega
  | ordinaryMacro episode kind =>
      exact kind

/-- Normalization strictly lowers the outer size rank. -/
theorem normalization_rank_strict
    (action : BoundaryAction flipCost)
    (kind : action.episode.kind = .normalize) :
    action.episode.sizeAfter < action.episode.sizeBefore := by
  exact action.episode.normalizationStrictSize kind

/-!
The concrete controller state machine.  Observation transitions preserve the
boundary potential and size and strictly consume finite dispatch depth.  The
only transition leaving an observation phase with flips is one whole ordinary
episode.  Thus the theorem below derives `Chain`; callers do not supply one.
-/

inductive ControllerState where
  | boundary (potential size : Nat)
  | observing (potential size remainingDepth : Nat)
  deriving Repr, DecidableEq

def ControllerState.potential : ControllerState → Nat
  | .boundary potential _ => potential
  | .observing potential _ _ => potential

/-- Actual finite executions of the boundary-normalized controller. -/
inductive Execution (flipCost : Nat) :
    ControllerState → ControllerState → List (Episode flipCost) → Prop where
  | done (state : ControllerState) : Execution flipCost state state []
  | normalize
      (episode : Episode flipCost)
      (kind : episode.kind = .normalize)
      (rest : List (Episode flipCost))
      (finish : ControllerState)
      (tail : Execution flipCost
        (.boundary episode.afterPotential episode.sizeAfter) finish rest) :
      Execution flipCost
        (.boundary episode.beforePotential episode.sizeBefore) finish
        (episode :: rest)
  | beginObservation
      (potential size remainingDepth : Nat)
      (rest : List (Episode flipCost))
      (finish : ControllerState)
      (tail : Execution flipCost
        (.observing potential size remainingDepth) finish rest) :
      Execution flipCost (.boundary potential size) finish rest
  | observe
      (potential size beforeDepth afterDepth : Nat)
      (strict : afterDepth < beforeDepth)
      (rest : List (Episode flipCost))
      (finish : ControllerState)
      (tail : Execution flipCost
        (.observing potential size afterDepth) finish rest) :
      Execution flipCost
        (.observing potential size beforeDepth) finish rest
  | executeMacro
      (episode : Episode flipCost)
      (kind : episode.kind = .ordinary)
      (remainingDepth : Nat)
      (rest : List (Episode flipCost))
      (finish : ControllerState)
      (tail : Execution flipCost
        (.boundary episode.afterPotential episode.sizeAfter) finish rest) :
      Execution flipCost
        (.observing episode.beforePotential episode.sizeBefore remainingDepth)
        finish (episode :: rest)

/-- Every actual controller execution transports to a paying episode chain. -/
theorem execution_to_chain
    (execution : Execution flipCost start finish episodes) :
    Chain flipCost start.potential finish.potential episodes := by
  induction execution with
  | done state => exact Chain.nil state.potential
  | normalize episode kind rest finish tail inductionHypothesis =>
      exact Chain.cons episode rest finish.potential inductionHypothesis
  | beginObservation potential size remainingDepth rest finish tail
      inductionHypothesis =>
      exact inductionHypothesis
  | observe potential size beforeDepth afterDepth strict rest finish tail
      inductionHypothesis =>
      exact inductionHypothesis
  | executeMacro episode kind remainingDepth rest finish tail
      inductionHypothesis =>
      exact Chain.cons episode rest finish.potential inductionHypothesis

/-- Telescoping is a consequence of an actual controller execution. -/
theorem execution_pays
    (execution : Execution flipCost start finish episodes) :
    totalCharge flipCost episodes + finish.potential ≤ start.potential := by
  exact chain_pays (execution_to_chain execution)

/-- Paid proper-prefix preemption is absent from the transition grammar. -/
theorem execution_paid_steps_are_complete
    (execution : Execution flipCost start finish episodes)
    (episode : Episode flipCost)
    (member : episode ∈ episodes)
    (positive : 0 < episode.physicalFlips) :
    episode.kind = .ordinary := by
  induction execution with
  | done state => simp at member
  | normalize head kind rest finish tail inductionHypothesis =>
      simp only [List.mem_cons] at member
      cases member with
      | inl equal =>
          subst episode
          have zero := head.normalizationZeroFlip kind
          omega
      | inr contained => exact inductionHypothesis contained
  | beginObservation potential size remainingDepth rest finish tail
      inductionHypothesis =>
      exact inductionHypothesis member
  | observe potential size beforeDepth afterDepth strict rest finish tail
      inductionHypothesis =>
      exact inductionHypothesis member
  | executeMacro head kind remainingDepth rest finish tail
      inductionHypothesis =>
      simp only [List.mem_cons] at member
      cases member with
      | inl equal => simpa [equal] using kind
      | inr contained => exact inductionHypothesis contained

/-- The only bounded-deficit episode classes admitted by the controller. -/
inductive ExceptionalKind where
  | hard8cA
  | hard8cN
  deriving Repr, DecidableEq

/--
A hard anchored policy is not a terminal action. At target-cycle wrap it makes
a complete physical contraction, pays from one bounded additive allowance,
and returns to the ordinary root. It is kept outside `Chain`, so its flips
cannot also be charged as an ordinary paying episode.
-/
structure ExceptionalEpisode (flipCost : Nat) where
  kind : ExceptionalKind
  beforePotential : Nat
  afterPotential : Nat
  physicalFlips : Nat
  componentsBefore : Nat
  componentsAfter : Nat
  additiveAllowance : Nat
  strictComponentDescent : componentsAfter < componentsBefore
  returnsToRootBoundary : Bool
  rootReset : returnsToRootBoundary = true
  covered :
    flipCost * physicalFlips + afterPotential ≤
      beforePotential + additiveAllowance

/--
A controller run contains either only paying episodes or one exceptional
episode between two paying chains. The suffix makes root redispatch after the
hard contraction explicit.
-/
inductive Run (flipCost : Nat) : Nat → Nat → Nat → Nat → Prop where
  | paying
      (chain : Chain flipCost start finish episodes) :
      Run flipCost start finish chain.charge 0
  | exceptional
      (exception : ExceptionalEpisode flipCost)
      (preChain : Chain flipCost start exception.beforePotential preEpisodes)
      (postChain : Chain flipCost exception.afterPotential finish postEpisodes) :
      Run flipCost start finish
        (preChain.charge +
          flipCost * exception.physicalFlips +
          postChain.charge)
        exception.additiveAllowance

/-- A complete run pays, with at most its single exceptional allowance. -/
theorem run_pays
    (run : Run flipCost start finish charge additiveAllowance) :
    charge + finish ≤ start + additiveAllowance := by
  cases run with
  | paying chain =>
      simpa using chain.charge_pays
  | exceptional exception preChain postChain =>
      have preBound := preChain.charge_pays
      have postBound := postChain.charge_pays
      calc
        preChain.charge + flipCost * exception.physicalFlips +
              postChain.charge + finish ≤
            preChain.charge +
              (flipCost * exception.physicalFlips + exception.afterPotential) := by
                omega
        _ ≤ preChain.charge +
              (exception.beforePotential + exception.additiveAllowance) :=
          Nat.add_le_add_left exception.covered _
        _ ≤ start + exception.additiveAllowance := by
          omega

/-- The run datatype admits no second exceptional charge. -/
theorem exceptional_allowance_is_single
    (run : Run flipCost start finish charge additiveAllowance) :
    additiveAllowance = 0 ∨
      ∃ exception : ExceptionalEpisode flipCost,
        additiveAllowance = exception.additiveAllowance := by
  cases run with
  | paying chain => exact Or.inl rfl
  | exceptional exception preChain postChain => exact Or.inr ⟨exception, rfl⟩

/-- Final cyclic-run canonicalization is separate from the controller run. -/
structure FinalCanonicalization (flipCost : Nat) where
  beforePotential : Nat
  afterPotential : Nat
  physicalFlips : Nat
  flipBound : physicalFlips ≤ 4
  potentialNonincreasing : afterPotential ≤ beforePotential

/-- Adding final canonicalization costs at most four more flips. -/
theorem run_with_final_canonicalization_pays
    (finalization : FinalCanonicalization flipCost)
    (run : Run flipCost start finalization.beforePotential charge allowance) :
    charge + flipCost * finalization.physicalFlips +
        finalization.afterPotential ≤
      start + allowance + 4 * flipCost := by
  have controllerBound := run_pays run
  have canonicalizationBound :
      flipCost * finalization.physicalFlips ≤ flipCost * 4 :=
    Nat.mul_le_mul_left flipCost finalization.flipBound
  have potentialBound := finalization.potentialNonincreasing
  omega

end Pancake.EpisodeScheduler
