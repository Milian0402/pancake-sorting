import Direct.Shortcuts
import Direct.Witness

/-!
The stack is a permutation of the numbers 0 through n−1. Every turn
reverses an initial segment, including the first element. The bound is
on the number of turns, independently of the cost of finding them.

The repeating strategy uses 359 prediction slots for 853 paths. The integer
rounding in the proof keeps an extra 5,775 units on the left of the
linear inequality. The sharper step function is available as `cap`.
-/
namespace Pancakes.Direct
open List

/-- 17327 / 10830 = 8/5 − 1/10830. -/
theorem cap_linear (n : Nat) (hn : 1 ≤ n) :
    10830 * cap n + 5775 ≤ 17327 * n := by
  have h := cap_slope n hn
  unfold Boost.span Boost.pathCount at h
  omega

theorem cap_below_eight_fifths (n : Nat) (hn : 1 ≤ n) : 5 * cap n < 8 * n := by
  have h := cap_linear n hn
  omega

/-- The comparison with the rounded-down 8/5 bound has a last tie.
This statement compares formulas, independently of any actual distances. -/
theorem cap_floor_strict (n : Nat) (hn : 2889 ≤ n) : cap n < (8*n)/5 := by
  have h := cap_improved n
  by_cases large : 2890 ≤ n
  · unfold Boost.improved Boost.rounds Boost.span Boost.pathCount at h
    omega
  · have cases : n=2889 := by omega
    rcases cases with rfl <;> decide +kernel

/-- Whole-bar charging preserves every saving of the earlier
pair-based estimate from the same local strategies. -/
theorem cap_pairs (n : Nat) :
    cap n ≤ (8*n - 4 - ((6*((n-1)/855)-5)/46))/5 := by
  have h := cap_improved n
  unfold Boost.improved Boost.rounds Boost.span Boost.pathCount at h
  have le : (6*((n-1)/855)-5)/46 ≤ (n-1712)/5130 := by omega
  omega

theorem last_floor_tie : cap 2888 = (8*2888)/5 := by decide +kernel
theorem last_experimental_tie : cap 58 = (21*58-10)/13 := by decide +kernel

/-- Main theorem in terms of actual prefix lengths and a left fold.
Natural subtraction also gives the correct bound for the empty stack. -/
theorem pancake_sorting_17327_10830 (n : Nat) (p : List Nat) (perm : p.Perm (range n)) :
    ∃ cs : List Nat, (∀ k ∈ cs, 2 ≤ k ∧ k ≤ n) ∧
      cs.foldl (fun u k => (u.take k).reverse ++ u.drop k) p = range n ∧
      cs.length ≤ cap n ∧ cs.length ≤ (17327*n - 5775)/10830 := by
  have len : p.length = n := by simpa using perm.length_eq
  subst n
  have legal := solve_correct p perm
  refine ⟨solve p perm, legal.2.1, legal.2.2, legal.1, ?_⟩
  have h := legal.1
  if hn : 1 ≤ p.length then
    have := cap_linear p.length hn
    omega
  else
    have := cap_uniform p.length
    omega

/-- A valid external word can only improve the guarantee. No external
solver or trust in a caller's certificate is required. -/
theorem answer_bound (p : Row) (valid : p.Perm (range p.length)) (words : List Row) :
    ∃ cs, answer p words = some cs ∧ Sorts p cs ∧ cs.length ≤ cap p.length ∧
      cs.length ≤ (17327*p.length - 5775)/10830 ∧
      ∀ alt ∈ words, Sorts p alt → cs.length ≤ alt.length := by
  obtain ⟨cs,ok,h,done,short⟩ := answer_correct p valid words
  refine ⟨cs,ok,done,h,?_,short⟩
  if hn : 1 ≤ p.length then
    have := cap_linear p.length hn
    omega
  else
    have := cap_uniform p.length
    omega


/-- For each size through 12 there is a specific stack attaining the cap,
and every stack has a legal solution at that cap or below. -/
theorem sharp_through_twelve (n : Nat) (hn : n ≤ 12) :
    (∀ p : Row, p.Perm (range n) →
      ∃ ks, Stride.Legal n ks ∧ play p ks = range n ∧ ks.length ≤ cap n) ∧
    (∃ p : Row, p.Perm (range n) ∧
      ∀ ks, Stride.Legal n ks → play p ks = range n → cap n ≤ ks.length) := by
  constructor
  · intro p pm
    obtain ⟨cs,ok,done,short,_⟩ := pancake_sorting_17327_10830 n p pm
    exact ⟨cs,ok,done,short⟩
  · apply Witness.witness
    match n with
    | 0 => exact Witness.sharp0
    | 1 => exact Witness.sharp1
    | 2 => exact Witness.sharp2
    | 3 => exact Witness.sharp3
    | 4 => exact Witness.sharp4
    | 5 => exact Witness.sharp5
    | 6 => exact Witness.sharp6
    | 7 => exact Witness.sharp7
    | 8 => exact Witness.sharp8
    | 9 => exact Witness.sharp9
    | 10 => exact Witness.sharp10
    | 11 => exact Witness.sharp11
    | 12 => exact Witness.sharp12
    | _+13 => omega

#print axioms sharp_through_twelve
#print axioms cap_linear
#print axioms cap_floor_strict
#print axioms pancake_sorting_17327_10830
#print axioms answer_bound
end Pancakes.Direct
