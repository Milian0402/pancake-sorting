import Diameter
import Columns
import Negative

/-!
Sharp leading coefficient for the all-negative identity.

Projecting a sequence onto a smaller label set skips the flips that
become empty. To go in the other direction, a new bottom pancake can be
turned in place with at most three flips. We use whichever end of a
twelve-label interval is nearer. These are bounds on one explicit stack
at each size. They do not give an upper bound on the diameter.
-/

namespace BurntLimit

private theorem shortest (xs ys : List Int) (m : Nat) (path : Path xs ys m) :
    ∃ d, Path xs ys d ∧ ∀ k, Path xs ys k → d ≤ k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : ∃ k, k < m ∧ Path xs ys k
    · obtain ⟨k, lt, p⟩ := small
      exact ih k lt p
    · exact ⟨m, path, fun k p => Nat.le_of_not_gt (fun lt => small ⟨k, lt, p⟩)⟩

private theorem witness_exists (n : Nat) :
    ∃ d, Path (negative n) (sorted n) d ∧ ∀ k, Path (negative n) (sorted n) k → d ≤ k := by
  obtain ⟨m, _, p⟩ := sufficient_three n (negative n) (by rw [negative_labels])
  exact shortest _ _ m p

/-- Minimum number of signed prefix reversals for the negative identity. -/
noncomputable def witnessDistance (n : Nat) := Classical.choose (witness_exists n)

theorem witness_spec (n : Nat) :
    Path (negative n) (sorted n) (witnessDistance n) ∧
    ∀ k, Path (negative n) (sorted n) k → witnessDistance n ≤ k :=
  Classical.choose_spec (witness_exists n)

theorem witness_le_diameter (n : Nat) : witnessDistance n ≤ diameter n := by
  obtain ⟨k, le, p⟩ := sufficient_diameter n (negative n) (by rw [negative_labels])
  exact Nat.le_trans ((witness_spec n).2 k p) le

private theorem sorted_last (n : Nat) :
    sorted (n+1) = sorted n ++ [Int.ofNat (1+n)] := by
  simp [sorted, List.range'_1_concat]

private theorem negative_last (n : Nat) :
    negative (n+1) = negative n ++ [-Int.ofNat (1+n)] := by
  simp [negative, sorted_last]

private def keep (n : Nat) (x : Int) : List Int :=
  if x.natAbs ≤ n then [x] else []

private theorem keep_turn (n : Nat) (x : Int) :
    keep n (-x) = flip (keep n x) := by
  simp only [keep, Int.natAbs_neg]
  split <;> rfl

private theorem keep_ends (n m : Nat) :
    (negative m).flatMap (keep n) = negative (min m n) ∧
    (sorted m).flatMap (keep n) = sorted (min m n) := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [negative_last, sorted_last, List.flatMap_append, List.flatMap_append, ih.1, ih.2]
    by_cases h : 1 + m ≤ n
    · rw [show min (m + 1) n = m + 1 by omega, show min m n = m by omega,
          negative_last, sorted_last]
      simp [keep]
      omega
    · rw [show min (m + 1) n = n by omega, show min m n = n by omega]
      simp [keep]
      omega

/-- Delete all labels greater than n throughout a shortest sequence. -/
theorem witness_mono {n m : Nat} (h : n ≤ m) : witnessDistance n ≤ witnessDistance m := by
  obtain ⟨k, le, p⟩ := (witness_spec m).1.expand_le (keep n) (keep_turn n)
  rw [(keep_ends n m).1, (keep_ends n m).2, Nat.min_eq_right h] at p
  exact Nat.le_trans ((witness_spec n).2 k p) le

/-- Turn just the bottom pancake and then preserve it while sorting the rest. -/
theorem witness_next (n : Nat) : witnessDistance (n+1) ≤ witnessDistance n + 3 := by
  let x := Int.ofNat (1+n)
  obtain ⟨k, le, step⟩ := place_block (negative n) [-x] [] [x]
    (blockKey_eq.mpr (.inr rfl))
  have p := step.trans ((witness_spec n).1.append [x])
  rw [List.append_nil, ← negative_last, ← sorted_last] at p
  have := (witness_spec (n+1)).2 _ p
  omega

theorem witness_add (n k : Nat) :
    witnessDistance (n+k) ≤ witnessDistance n + 3*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := witness_next (n+k)
    rw [← Nat.add_assoc]
    omega

private theorem witness_envelope
    (template : ∀ t : Nat, Path (negative (12*t + 3)) (sorted (12*t + 3)) (18*t + 6))
    (n : Nat) : 2 * witnessDistance n ≤ 3 * n + 21 := by
  have at_base (t : Nat) := (witness_spec _).2 _ (template t)
  let t := (n + 3) / 12
  by_cases h : n ≤ 12*t + 3
  · have := witness_mono h
    have := at_base t
    unfold t at *
    omega
  · have le := witness_add (12*t + 3) (n - (12*t + 3))
    rw [Nat.add_sub_of_le (by omega)] at le
    have := at_base t
    unfold t at *
    omega

theorem witness_bounds (n : Nat) :
    3 * n ≤ 2 * witnessDistance n + 3 ∧ 2 * witnessDistance n ≤ 3 * n + 21 :=
  ⟨lower n _ (witness_spec n).1, witness_envelope fortuitous n⟩

/-- The factor 3/2 is sharp for this family alone, with an explicit cutoff. -/
theorem witness_limit : TendsToThreeHalves witnessDistance := by
  intro k hk
  refine ⟨21 * k, by omega, ?_⟩
  intro n hn
  have lo := Nat.mul_le_mul_left k (witness_bounds n).1
  have hi := Nat.mul_le_mul_left k (witness_bounds n).2
  rw [Nat.mul_add] at lo hi
  omega

end BurntLimit
