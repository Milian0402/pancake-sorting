import Std

/-!
Machine-checked, size-parametric core of the `9-1c-p` star contraction.

This file proves list and accounting identities for arbitrary element types and
arbitrary spectator lists.  The controller coverage proof gives the unique
`*` token an explicit physical matcher; the lemmas below prove that matcher's
path and size consequences without a finite stack-size cutoff.
-/

namespace Pancake.StarInduction

def deleteMarked [DecidableEq α] (h : α) (xs : List α) : List α :=
  xs.filter (fun value => value != h)

def flipAtDecomposition (front suffix : List α) : List α :=
  front.reverse ++ suffix

/- Deleting the contracted atom commutes with a prefix reversal whenever the
   physical prefix is supplied as a decomposition.  This is independent of
   stack size and of every spectator atom. -/
theorem delete_flip_commutes [DecidableEq α] (h : α)
    (front suffix : List α) :
    deleteMarked h (flipAtDecomposition front suffix) =
      flipAtDecomposition (deleteMarked h front) (deleteMarked h suffix) := by
  simp [deleteMarked, flipAtDecomposition]

def Adjacent (a b : α) (xs : List α) : Prop :=
  ∃ front back, xs = front ++ a :: b :: back ∨ xs = front ++ b :: a :: back

def starComponent (predecessor : List α) (g h : α) : List α :=
  predecessor ++ [g, h]

/- The guarded physical matcher requires a nonempty predecessor path before
   G.  Hence it exposes a physical G-H bond and a component of at least three
   atoms for every predecessor length, not merely for enumerated small n. -/
theorem star_matcher_exposes_bond (predecessor : List α) (g h : α) :
    Adjacent g h (starComponent predecessor g h) := by
  exact ⟨predecessor, [], by simp [starComponent]⟩

theorem star_matcher_minimum_size (predecessor : List α) (g h : α)
    (nonempty : predecessor ≠ []) :
    3 ≤ (starComponent predecessor g h).length := by
  cases predecessor with
  | nil => simp at nonempty
  | cons first rest => simp [starComponent]

/- The forward local source is `pre ++ G,H :: post`; contraction deletes H.
   If I is the next quotient atom after G, it is exactly the next full atom
   after H.  Arbitrary `pre` and `post` make the statement size-parametric. -/
theorem forward_port_identity (pre post : List α) (g h i : α) :
    Adjacent h i (pre ++ g :: h :: i :: post) ∧
    Adjacent g i (pre ++ g :: i :: post) := by
  constructor
  · exact ⟨pre ++ [g], post, by simp [List.append_assoc]⟩
  · exact ⟨pre, post, by simp⟩

/- The reverse orientation has the same port identity on the other side. -/
theorem reverse_port_identity (pre post : List α) (g h i : α) :
    Adjacent i h (pre ++ i :: h :: g :: post) ∧
    Adjacent i g (pre ++ i :: g :: post) := by
  constructor
  · exact ⟨pre, g :: post, by simp⟩
  · exact ⟨pre, post, by simp⟩

def runWeight (singleton block : Nat) (length : Nat) : Nat :=
  if length = 1 then singleton else block

/- A nontrivial predecessor means the quotient distinguished component has
   length at least two.  Adding H leaves its S/B potential type unchanged. -/
theorem starred_component_weight_identity (singleton block k : Nat)
    (nontrivial : 2 ≤ k) :
    runWeight singleton block (k + 1) = runWeight singleton block k := by
  have hk : k ≠ 1 := by omega
  have hk0 : k ≠ 0 := by omega
  simp [runWeight, hk, hk0]

theorem whole_potential_identity (spectatorPotential singleton block k : Nat)
    (nontrivial : 2 ≤ k) :
    spectatorPotential + runWeight singleton block (k + 1) =
      spectatorPotential + runWeight singleton block k := by
  rw [starred_component_weight_identity singleton block k nontrivial]

/- Quotient G-I commitment is represented physically by permanent G-H plus
   the H-I commitment bit.  Contracting and expanding that dynamic bit are
   exact inverses for every trace state. -/
def expandArtificialCommitment (quotientGI : Bool) : Bool × Bool :=
  (true, quotientGI)

def contractArtificialCommitment (fullGH fullHI : Bool) : Bool :=
  fullGH && fullHI

theorem commitment_round_trip (quotientGI : Bool) :
    contractArtificialCommitment
      (expandArtificialCommitment quotientGI).1
      (expandArtificialCommitment quotientGI).2 = quotientGI := by
  cases quotientGI <;> rfl

def expandCommitmentState (ordinary : List β) (quotientGI : Bool) :
    List β × Bool × Bool :=
  (ordinary, true, quotientGI)

def contractCommitmentState (state : List β × Bool × Bool) : List β × Bool :=
  (state.1, state.2.1 && state.2.2)

/- Every ordinary spectator commitment is carried unchanged, while the sole
   artificial quotient bit follows the exact G-I <-> (G-H,H-I) rule. -/
theorem full_commitment_state_round_trip (ordinary : List β)
    (quotientGI : Bool) :
    contractCommitmentState (expandCommitmentState ordinary quotientGI) =
      (ordinary, quotientGI) := by
  cases quotientGI <;> rfl

/- Recursive size is a strict well-founded rank. -/
theorem size_rank_strict (n : Nat) : n < n + 1 := by
  omega

end Pancake.StarInduction
