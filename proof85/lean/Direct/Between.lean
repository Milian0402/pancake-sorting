import Direct.Diameter

/-!
Sorting to the identity and transforming an arbitrary stack into any
specified ordering have the same worst-case cost. Label the pancakes by
their positions in the target. Relabeling commutes with every prefix
reversal, so the very same list of prefix lengths works on the input.
-/

namespace Pancakes.Direct
open List
variable {α : Type u}

/-- Carry distinct position numbers back through a permutation of the labels.
The labels need no order or equality test, even when some coincide. -/
private theorem number_positions (f : Nat → α) {p q : List α} (perm : p.Perm q)
    {is : List Nat} (e : is.map f = q) :
    ∃ js : List Nat, js.Perm is ∧ js.map f = p := by
  induction perm generalizing is with
  | nil => exact ⟨is, .refl _, e⟩
  | cons x _ ih =>
    obtain ⟨i, rest, rfl, rfl, he⟩ := map_eq_cons_iff.mp e
    obtain ⟨js, h, hjs⟩ := ih he
    exact ⟨i :: js, .cons i h, by rw [map_cons, hjs]⟩
  | swap x y xs =>
    obtain ⟨i, rest, rfl, rfl, he⟩ := map_eq_cons_iff.mp e
    obtain ⟨j, tail, rfl, rfl, ht⟩ := map_eq_cons_iff.mp he
    exact ⟨j :: i :: tail, .swap i j tail, by rw [map_cons, map_cons, ht]⟩
  | trans _ _ left right =>
    obtain ⟨us, hu, eu⟩ := right e
    obtain ⟨vs, hv, ev⟩ := left eu
    exact ⟨vs, hv.trans hu, ev⟩

private theorem label_flips (f : Nat → α) (cs p : List Nat) :
    (cs.foldl (fun u k => (u.take k).reverse ++ u.drop k) p).map f =
      cs.foldl (fun u k => (u.take k).reverse ++ u.drop k) (p.map f) := by
  induction cs generalizing p with
  | nil => rfl
  | cons k ks ih =>
    rw [foldl_cons, foldl_cons, ih, map_append, map_reverse, map_take, map_drop]

/-- Every sufficient numerical sorting bound also works between arbitrary orders. -/
theorem between_of_sufficient {n b : Nat} (suff : Sufficient n b)
    (p q : List α) (h : p.Perm q) (size : q.length = n) :
    ∃ cs : List Nat, (∀ k ∈ cs, 2 ≤ k ∧ k ≤ n) ∧
      cs.foldl (fun u k => (u.take k).reverse ++ u.drop k) p = q ∧ cs.length ≤ b := by
  cases q with
  | nil =>
    have := h.symm.nil_eq
    exact ⟨[], by simp, this.symm, Nat.zero_le _⟩
  | cons a xs =>
    let q := a :: xs
    let label := fun i : Nat => q[i]?.getD a
    have numbered : (range n).map label = q := by
      apply List.ext_getElem (by rw [length_map, length_range]; exact size.symm)
      intro i _ hi
      rw [getElem_map, getElem_range]
      exact congrArg (fun z => z.getD a) (getElem?_eq_getElem hi)
    obtain ⟨indices, perm, eq⟩ := number_positions label h numbered
    obtain ⟨cs, legal, sorted, bound⟩ := suff indices perm
    refine ⟨cs, legal, ?_, bound⟩
    rw [← eq, ← label_flips, sorted, numbered]

/-- The diameter for pairs of permutations is exactly the pancake number. -/
theorem diameter_between_iff (n b : Nat) :
    diameter n ≤ b ↔
      ∀ p q : List Nat, p.Perm (range n) → q.Perm (range n) →
        ∃ cs : List Nat, (∀ k ∈ cs, 2 ≤ k ∧ k ≤ n) ∧
          cs.foldl (fun u k => (u.take k).reverse ++ u.drop k) p = q ∧ cs.length ≤ b := by
  constructor
  · intro hb p q hp hq
    have size : q.length = n := by simpa using hq.length_eq
    obtain ⟨cs, legal, done, len⟩ := between_of_sufficient (diameter_spec n).1 p q
      (hp.trans hq.symm) size
    exact ⟨cs, legal, done, Nat.le_trans len hb⟩
  · intro both
    exact (diameter_spec n).2 b fun p hp => both p (range n) hp (.refl _)

/-- The explicit universal upper bound with arbitrary input and target order. -/
theorem pancake_sorting_between (n : Nat) (p q : List α) (h : p.Perm q) (size : q.length = n) :
    ∃ cs : List Nat, (∀ k ∈ cs, 2 ≤ k ∧ k ≤ n) ∧
      cs.foldl (fun u k => (u.take k).reverse ++ u.drop k) p = q ∧
      cs.length ≤ cap n ∧ cs.length ≤ (17327*n - 5775)/10830 ∧
      (1 ≤ n → cs.length < (13*n)/8) := by
  obtain ⟨cs, legal, done, len⟩ := between_of_sufficient (diameter_spec n).1 p q h size
  have hc := Nat.le_trans len (diameter_cap n)
  exact ⟨cs, legal, done, hc, Nat.le_trans len (pancake_number n),
    fun hn => Nat.lt_of_le_of_lt hc (cap_integer n hn)⟩

#print axioms diameter_between_iff
#print axioms pancake_sorting_between

end Pancakes.Direct
