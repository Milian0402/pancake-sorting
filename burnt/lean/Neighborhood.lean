import Universal

/-!
Sharp leading term for stacks differing from the all-negative identity
by a sublinear number of signed pieces. Either stack can be the source,
since reversing any flip sequence gives a legal path back.
-/

namespace BurntLimit

/-- Two lists have a common partition into at most k words, allowing
permutation and signed reversal of the words. -/
def Shared (xs ys : List Int) (k : Nat) : Prop :=
  ∃ ps qs : List (List Int), ps.flatten = xs ∧ qs.flatten = ys ∧
    (ps.map blockKey).Perm (qs.map blockKey) ∧ qs.length ≤ k

theorem Shared.route {xs ys : List Int} {k : Nat} (h : Shared xs ys k) :
    ∃ m, Path xs ys m ∧ m ≤ 2 * k := by
  obtain ⟨ps, qs, rfl, rfl, perm, len⟩ := h
  obtain ⟨m, p, bound⟩ := two_per_block perm
  exact ⟨m, p, by omega⟩

theorem near_upper {n k : Nat} {xs : List Int} (h : Shared xs (negative n) k) :
    ∃ m, Path xs (sorted n) m ∧ 2 * m ≤ 3 * n + 21 + 4 * k := by
  obtain ⟨m, p, le⟩ := h.route
  exact ⟨m + witnessDistance n, p.trans (witness_spec n).1, by
    have := (witness_bounds n).2
    omega⟩

theorem near_lower {n k m : Nat} {xs : List Int} (h : Shared xs (negative n) k)
    (p : Path xs (sorted n) m) : 3 * n ≤ 2 * m + 3 + 4 * k := by
  obtain ⟨j, q, le⟩ := h.route
  have := lower n _ (q.reverse.trans p)
  omega

/-- The maximum over this class exists, even when k is zero. -/
def NearCovers (n k b : Nat) : Prop :=
  ∀ xs, Shared xs (negative n) k → ∃ m, m ≤ b ∧ Path xs (sorted n) m

private theorem near_exists (n k : Nat) :
    ∃ b, NearCovers n k b ∧ ∀ j, NearCovers n k j → b ≤ j := by
  apply minimum (NearCovers n k) (3 * n + 21 + 4 * k)
  intro xs h
  obtain ⟨m,p,le⟩ := near_upper h
  exact ⟨m, by omega, p⟩

noncomputable def nearDiameter (n k : Nat) := Classical.choose (near_exists n k)

theorem near_bounds (n k : Nat) (pos : 1 ≤ k) :
    3 * n ≤ 2 * nearDiameter n k + 3 ∧
    2 * nearDiameter n k ≤ 3 * n + 21 + 4 * k := by
  have spec := Classical.choose_spec (near_exists n k)
  have incl : Shared (negative n) (negative n) k :=
    ⟨[negative n], [negative n], by simp, by simp, .refl _, pos⟩
  obtain ⟨m, le, p⟩ := spec.1 _ incl
  have lo := lower n m p
  have hi := spec.2 ((3 * n + 21 + 4 * k) / 2) (by
    intro xs h
    obtain ⟨i, path, bound⟩ := near_upper h
    exact ⟨i, by omega, path⟩)
  unfold nearDiameter
  omega

/-- Asymptotic worst case over the whole family, for any sublinear
number of pieces. -/
theorem near_limit (k : Nat → Nat) (pos : ∀ n, 1 ≤ k n)
    (small : ∀ j : Nat, 1 ≤ j → ∃ N : Nat, ∀ n, N ≤ n → j * k n ≤ n) :
    TendsToThreeHalves (fun n => nearDiameter n (k n)) := by
  intro j hj
  obtain ⟨N, cutoff⟩ := small (8 * j) (by omega)
  refine ⟨max N (42 * j), by omega, ?_⟩
  intro n hn
  obtain ⟨lo, hi⟩ := near_bounds n (k n) (pos n)
  have a := Nat.mul_le_mul_left j lo
  have b := Nat.mul_le_mul_left j hi
  have c := cutoff n (by omega)
  rw [Nat.mul_add] at a
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm j 4] at b
  rw [Nat.mul_assoc] at c
  dsimp only
  omega

end BurntLimit
