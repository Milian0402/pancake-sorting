import mean.MeanBase

/-!
Clearing denominators in the exponential price of a block.
The base is (a+1)/a, and the ratio of the price to the exponent
has its minimum at a and a+1.
-/
namespace BurntMean

private theorem rising {a p i : Nat} (pi : p ≤ i) (ia : i ≤ a) :
    p*(a+1)^i*a^p ≤ i*(a+1)^p*a^i := by
  induction i with
  | zero => simp [show p = 0 by omega]
  | succ i ih =>
    by_cases same : p = i+1
    · subst p
      exact Nat.le_refl _
    have step := Nat.mul_le_mul_right (a+1) (ih (by omega) (by omega))
    have cmp : i*(a+1) ≤ (i+1)*a := by rw [Nat.mul_succ,Nat.succ_mul]; omega
    have bound := Nat.mul_le_mul_right ((a+1)^p*a^i) cmp
    rw [Nat.pow_succ (a+1) i,Nat.pow_succ a i]
    grind

private theorem falling {a p : Nat} (ap : a ≤ p) :
    p*(a+1)^a*a^p ≤ a*(a+1)^p*a^a := by
  induction p with
  | zero => simp
  | succ p ih =>
    by_cases same : a = p+1
    · subst a
      exact Nat.le_refl _
    have step := Nat.mul_le_mul_right (a+1) (ih (by omega))
    have cmp : (p+1)*a ≤ p*(a+1) := by rw [Nat.succ_mul,Nat.mul_succ]; omega
    have bound := Nat.mul_le_mul_right ((a+1)^a*a^p) cmp
    rw [Nat.pow_succ a p,Nat.pow_succ (a+1) p]
    grind

/-- Convert a linear count at the reference price to an exponential bound.
No division or positivity of x, y or the observed count p is required. -/
theorem geometric_price {a p h x y : Nat} (ha : 0 < a) (scale : a*x*h ≤ p*y) :
    x*h*(a+1)^a*a^p ≤ y*(a+1)^p*a^a := by
  have minimum : p*(a+1)^a*a^p ≤ a*(a+1)^p*a^a :=
    (Nat.le_total p a).elim (fun le => rising le (Nat.le_refl _)) falling
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = a*x*h * ((a+1)^a*a^p) := by ac_rfl
    _ ≤ p*y * ((a+1)^a*a^p) := Nat.mul_le_mul_right _ scale
    _ = y * (p*(a+1)^a*a^p) := by ac_rfl
    _ ≤ y * (a*(a+1)^p*a^a) := Nat.mul_le_mul_left _ minimum
    _ = _ := by ac_rfl


private theorem factor_four {a : Nat} (ha : 0 < a) :
    (a+1)^a ≤ 4*a^a := by
  let m := a/2
  let p := a-m
  have hp : 0 < p := by unfold p m; omega
  have sum : a = p+m := by unfold p m; omega
  have half : p*(a+1)^m ≤ a*a^m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (a+1)^p*a^p from
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos ha))
    have h := rising (show p ≤ a by omega) (Nat.le_refl _)
    rw [show (a+1)^a = (a+1)^p*(a+1)^m by rw [← Nat.pow_add,← sum],
      show a^a = a^p*a^m by rw [← Nat.pow_add,← sum]] at h
    apply Nat.le_trans _ (Nat.le_trans h _)
    · exact Nat.le_of_eq (by ac_rfl)
    · exact Nat.le_of_eq (by ac_rfl)
  have square := Nat.mul_le_mul half half
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hp)
  by_cases even : a = m+m
  · have same : a = 2*p := by omega
    rw [show (a+1)^a = (a+1)^m*(a+1)^m by rw [← Nat.pow_add,← even],
      show a^a = a^m*a^m by rw [← Nat.pow_add,← even]]
    calc
      _ = p*(a+1)^m * (p*(a+1)^m) := by ac_rfl
      _ ≤ a*a^m * (a*a^m) := square
      _ = _ := by grind
  · have odd : a = (m+m).succ := by unfold m at *; omega
    have same : a+1 = 2*p := by omega
    have cmp : a*a*(a+1) ≤ 4*(p*p)*a := by
      calc
        _ ≤ (a+1)*a*(a+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
        _ = _ := by rw [same]; grind
    rw [show (a+1)^a = (a+1)^m*(a+1)^m*(a+1) by
          rw [← Nat.pow_add,← Nat.pow_succ,← odd],
      show a^a = a^m*a^m*a by rw [← Nat.pow_add,← Nat.pow_succ,← odd]]
    calc
      _ = p*(a+1)^m * (p*(a+1)^m) * (a+1) := by ac_rfl
      _ ≤ a*a^m * (a*a^m) * (a+1) := Nat.mul_le_mul_right _ square
      _ = a*a*(a+1) * (a^m*a^m) := by ac_rfl
      _ ≤ 4*(p*p)*a * (a^m*a^m) := Nat.mul_le_mul_right _ cmp
      _ = _ := by ac_rfl

/-- Two bits per a units suffice even when e is not a multiple of a. -/
theorem price_power {a e b : Nat} (ha : 0 < a) (budget : 2*e ≤ a*b) :
    (a+1)^e ≤ 2^b*a^e := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt ha)).mp
  rw [← Nat.pow_mul, Nat.mul_comm e a, Nat.pow_mul, Nat.mul_pow (2^b)]
  apply Nat.le_trans (Nat.pow_le_pow_left (factor_four ha) e)
  rw [Nat.mul_pow, ← Nat.pow_mul a, ← Nat.pow_mul a, Nat.mul_comm e a]
  apply Nat.mul_le_mul_right
  rw [show 4 = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm b a]
  exact Nat.pow_le_pow_right (by decide) budget

end BurntMean

