import Std

/-!
All-size component-trace simulation for the guarded `9-1c-p` contraction.

The quotient controller has one distinguished committed component ending at G.
The full controller inserts H next to G inside the same component. Prefix
reversals are taken only at component boundaries, so they reverse lists of
whole oriented components.
-/

namespace Pancake.StarTraceSimulation

inductive QuotientComponent (α : Type)
  | ordinary (atoms : List α)
  | starred (predecessor : List α) (g : α) (reversed : Bool)
  deriving Repr, DecidableEq

inductive FullComponent (α : Type)
  | ordinary (atoms : List α)
  | starred (predecessor : List α) (g h : α) (reversed : Bool)
  deriving Repr, DecidableEq

def reverseQuotient : QuotientComponent α → QuotientComponent α
  | .ordinary atoms => .ordinary atoms.reverse
  | .starred predecessor g reversed =>
      .starred predecessor g (!reversed)

def reverseFull : FullComponent α → FullComponent α
  | .ordinary atoms => .ordinary atoms.reverse
  | .starred predecessor g h reversed =>
      .starred predecessor g h (!reversed)

def expandComponent (h : α) : QuotientComponent α → FullComponent α
  | .ordinary atoms => .ordinary atoms
  | .starred predecessor g reversed =>
      .starred predecessor g h reversed

theorem expand_reverse (h : α) (component : QuotientComponent α) :
    expandComponent h (reverseQuotient component) =
      reverseFull (expandComponent h component) := by
  cases component <;> rfl

def expandState (h : α) (state : List (QuotientComponent α)) :
    List (FullComponent α) :=
  state.map (expandComponent h)

def flipQuotient (cut : Nat) (state : List (QuotientComponent α)) :
    List (QuotientComponent α) :=
  ((state.take cut).map reverseQuotient).reverse ++ state.drop cut

def flipFull (cut : Nat) (state : List (FullComponent α)) :
    List (FullComponent α) :=
  ((state.take cut).map reverseFull).reverse ++ state.drop cut

theorem expand_flip (h : α) (cut : Nat)
    (state : List (QuotientComponent α)) :
    expandState h (flipQuotient cut state) =
      flipFull cut (expandState h state) := by
  have commute : expandComponent h ∘ reverseQuotient =
      reverseFull ∘ expandComponent h := funext (expand_reverse h)
  simp [expandState, flipQuotient, flipFull, commute]

def runQuotient : List Nat → List (QuotientComponent α) →
    List (QuotientComponent α)
  | [], state => state
  | cut :: cuts, state =>
      runQuotient cuts (flipQuotient cut state)

def runFull : List Nat → List (FullComponent α) →
    List (FullComponent α)
  | [], state => state
  | cut :: cuts, state =>
      runFull cuts (flipFull cut state)

theorem expand_trace (h : α) (cuts : List Nat)
    (state : List (QuotientComponent α)) :
    expandState h (runQuotient cuts state) =
      runFull cuts (expandState h state) := by
  induction cuts generalizing state with
  | nil => rfl
  | cons cut rest inductionHypothesis =>
      simp only [runQuotient, runFull]
      rw [inductionHypothesis, expand_flip]

def quotientAtoms : QuotientComponent α → List α
  | .ordinary atoms => atoms
  | .starred predecessor g false => predecessor ++ [g]
  | .starred predecessor g true => g :: predecessor.reverse

def fullAtoms : FullComponent α → List α
  | .ordinary atoms => atoms
  | .starred predecessor g h false => predecessor ++ [g, h]
  | .starred predecessor g h true => h :: g :: predecessor.reverse

theorem quotient_star_length (predecessor : List α) (g : α)
    (reversed : Bool) :
    (quotientAtoms (.starred predecessor g reversed)).length =
      predecessor.length + 1 := by
  cases reversed <;> simp [quotientAtoms]

theorem full_star_length (predecessor : List α) (g h : α)
    (reversed : Bool) :
    (fullAtoms (.starred predecessor g h reversed)).length =
      predecessor.length + 2 := by
  cases reversed <;> simp [fullAtoms]

def runWeight (singleton block length : Nat) : Nat :=
  if length = 1 then singleton else block

theorem starred_weight_identity (singleton block : Nat)
    (predecessor : List α) (nonempty : predecessor ≠ []) :
    runWeight singleton block (predecessor.length + 2) =
      runWeight singleton block (predecessor.length + 1) := by
  cases predecessor with
  | nil => simp at nonempty
  | cons first rest =>
      simp [runWeight]

structure QuotientCommitments (β : Type) where
  ordinary : List β
  gi : Bool
  deriving Repr, DecidableEq

structure FullCommitments (β : Type) where
  ordinary : List β
  gh : Bool
  hi : Bool
  deriving Repr, DecidableEq

def expandCommitments (state : QuotientCommitments β) :
    FullCommitments β :=
  ⟨state.ordinary, true, state.gi⟩

def contractCommitments (state : FullCommitments β) :
    QuotientCommitments β :=
  ⟨state.ordinary, state.gh && state.hi⟩

theorem commitment_round_trip (state : QuotientCommitments β) :
    contractCommitments (expandCommitments state) = state := by
  cases state with
  | mk ordinary gi =>
      cases gi <;> rfl

/-- Any sequence of quotient commit-all states has an exact full-state image.
This is the reset bisimulation used between recursive physical episodes. -/
theorem reset_trace_round_trip
    (trace : List (QuotientCommitments β)) :
    trace.map (fun state =>
      contractCommitments (expandCommitments state)) = trace := by
  induction trace with
  | nil => rfl
  | cons head tail inductionHypothesis =>
      simp [commitment_round_trip]

theorem terminal_component_expands (h : α)
    (component : QuotientComponent α) :
    (expandState h [component]).length = 1 := by
  rfl

theorem size_rank_strict (quotientSize : Nat) :
    quotientSize < quotientSize + 1 := by
  omega

end Pancake.StarTraceSimulation
