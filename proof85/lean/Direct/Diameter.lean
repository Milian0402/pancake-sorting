import Direct.Compare

/-!
The ordinary pancake number f(n) is the largest of the shortest sorting
lengths over all permutations of n distinct labels. A prefix reversal
counts once, independently of its length. We define f(n) by the equivalent
"least sufficient bound" formulation and prove that a permutation attains it.
No case tree appears in the definition.
-/

namespace Pancakes.Direct
open List

def Within (n : Nat) (p : List Nat) (b : Nat) : Prop :=
  ∃ cs : List Nat, (∀ k ∈ cs, 2 ≤ k ∧ k ≤ n) ∧
    cs.foldl (fun u k => (u.take k).reverse ++ u.drop k) p = range n ∧
    cs.length ≤ b

def Sufficient (n b : Nat) : Prop :=
  ∀ p : List Nat, p.Perm (range n) → Within n p b

private theorem least_of {P : Nat → Prop} (b : Nat) (hb : P b) :
    ∃ d : Nat, P d ∧ ∀ j, P j → d ≤ j := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : ∃ j, j < b ∧ P j
    · obtain ⟨j,lt,hj⟩ := h
      exact ih j lt hj
    · exact ⟨b,hb,fun j hj => Nat.le_of_not_gt fun lt => h ⟨j,lt,hj⟩⟩

theorem sufficient_cap (n : Nat) : Sufficient n (cap n) := by
  intro p h
  obtain ⟨cs,legal,done,bound,_⟩ := pancake_sorting_17327_10830 n p h
  exact ⟨cs,legal,done,bound⟩

/-- Minimum number of prefix reversals for this particular permutation. -/
noncomputable def distance (n : Nat) (p : List Nat) (h : p.Perm (range n)) :=
  Classical.choose (least_of (cap n) (sufficient_cap n p h))

/-- The pancake number, usually written f(n). -/
noncomputable def diameter (n : Nat) : Nat :=
  Classical.choose (least_of (cap n) (sufficient_cap n))

theorem distance_spec (n : Nat) (p : List Nat) (h : p.Perm (range n)) :
    Within n p (distance n p h) ∧ ∀ b, Within n p b → distance n p h ≤ b :=
  Classical.choose_spec (least_of (cap n) (sufficient_cap n p h))

theorem diameter_spec (n : Nat) :
    Sufficient n (diameter n) ∧ ∀ b, Sufficient n b → diameter n ≤ b :=
  Classical.choose_spec (least_of (cap n) (sufficient_cap n))

theorem worst_case (n : Nat) :
    (∀ p : List Nat, ∀ h : p.Perm (range n), distance n p h ≤ diameter n) ∧
    (∃ p : List Nat, ∃ h : p.Perm (range n), distance n p h = diameter n) := by
  have le : ∀ p : List Nat, ∀ h : p.Perm (range n), distance n p h ≤ diameter n :=
    fun p h => (distance_spec n p h).2 _ ((diameter_spec n).1 p h)
  refine ⟨le, ?_⟩
  by_cases z : diameter n = 0
  · have := le (range n) (Perm.refl _)
    exact ⟨range n,Perm.refl _,by omega⟩
  apply Classical.byContradiction
  intro bad
  have below : Sufficient n (diameter n - 1) := by
    intro p h
    obtain ⟨cs,legal,done,len⟩ := (distance_spec n p h).1
    have ne : distance n p h ≠ diameter n := fun e => bad ⟨p,h,e⟩
    have := le p h
    exact ⟨cs,legal,done,by omega⟩
  have := (diameter_spec n).2 _ below
  omega

theorem diameter_cap (n : Nat) : diameter n ≤ cap n :=
  (diameter_spec n).2 _ (sufficient_cap n)

/-- An all-size upper bound. Natural subtraction at n = 0 returns zero. -/
theorem pancake_number (n : Nat) :
    diameter n ≤ (17327*n - 5775) / 10830 := by
  have h := diameter_cap n
  cases n with
  | zero => have := cap_uniform 0; omega
  | succ n => have := cap_linear (n+1) (by omega); omega

theorem pancake_number_strict (n : Nat) (hn : 1 ≤ n) :
    10830 * diameter n + 5775 ≤ 17327 * n ∧
    5 * diameter n < 8 * n ∧ diameter n < 13*n/8 ∧
    diameter n < (13*n+6)/8 ∧ diameter n < (21*n+22)/13 := by
  have h := diameter_cap n
  exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 10830 h) 5775)
    (cap_linear n hn),Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 5 h)
    (cap_below_eight_fifths n hn), Nat.lt_of_le_of_lt h (cap_integer n hn),
    Nat.lt_of_le_of_lt h (cap_strict n hn), Nat.lt_of_le_of_lt h (cap_gain n)⟩

theorem pancake_number_exact (n : Nat) (hn : n ≤ 12) : diameter n = cap n := by
  obtain ⟨p,h,hard⟩ := (sharp_through_twelve n hn).2
  obtain ⟨cs,legal,done,len⟩ := (diameter_spec n).1 p h
  exact Nat.le_antisymm (diameter_cap n) (Nat.le_trans (hard cs legal done) len)

#print axioms worst_case
#print axioms pancake_number
#print axioms pancake_number_strict
#print axioms pancake_number_exact

end Pancakes.Direct
