import Direct.Bound

/-!
For positive sizes even the unshifted, rounded-down 13/8 estimate is
strictly improved. On individual permutations run the previous sorter and
pass its proposed word alongside any other candidates. The selector checks
the actual moves. A previous word that already sorts optimally can only tie.
-/

namespace Pancakes.Direct
open List

/-- Both comparisons, with explicit prefix-reversal semantics. The previous
program's correctness is not a premise of the size bound. The last conjunct
applies if it supplies a valid solution, whether or not its own cap holds. -/
theorem stronger_than_thirteen_eighths (n : Nat) (hn : 1 ≤ n)
    (p : List Nat) (perm : p.Perm (range n))
    (previous : List Nat) (others : List (List Nat)) :
    ∃ cs : List Nat, answer p (previous :: others) = some cs ∧
      (∀ k ∈ cs, 2 ≤ k ∧ k ≤ n) ∧
      cs.foldl (fun u k => (u.take k).reverse ++ u.drop k) p = range n ∧
      cs.length ≤ cap n ∧
      10830 * cs.length + 5775 ≤ 17327 * n ∧
      cs.length < (13*n)/8 ∧ cs.length < (13*n+6)/8 ∧
      cs.length < (21*n+22)/13 ∧
      ((∀ k ∈ previous, 2 ≤ k ∧ k ≤ n) →
       previous.foldl (fun u k => (u.take k).reverse ++ u.drop k) p = range n →
       cs.length ≤ previous.length) := by
  have len : p.length = n := by simpa using perm.length_eq
  subst n
  obtain ⟨cs,ok,bound,done,short⟩ := answer_correct p perm (previous :: others)
  have lin := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 10830 bound) 5775)
    (cap_linear p.length hn)
  refine ⟨cs, ok, done.1, done.2, bound, lin,
    Nat.lt_of_le_of_lt bound (cap_integer _ hn), Nat.lt_of_le_of_lt bound (cap_strict _ hn),
    Nat.lt_of_le_of_lt bound (cap_gain _), ?_⟩
  exact fun legal sorted => short previous (mem_cons_self ..) ⟨legal,sorted⟩

/-- Every solution exceeding the new cap is strictly improved. -/
theorem strict_above_cap (p : Row) (valid : p.Perm (range p.length))
    (previous : Row) (others : List Row) (long : cap p.length < previous.length) :
    ∃ cs, answer p (previous :: others) = some cs ∧ Sorts p cs ∧
      cs.length < previous.length := by
  obtain ⟨cs,ok,h,done,_⟩ := answer_correct p valid (previous :: others)
  exact ⟨cs,ok,done,Nat.lt_of_le_of_lt h long⟩

#print axioms stronger_than_thirteen_eighths
#print axioms strict_above_cap

end Pancakes.Direct
