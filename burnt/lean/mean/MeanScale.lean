import mean.MeanBase

/-!
Integer estimates for the lower tail of the signed mean distance.
Raising the counting inequality to a fixed power avoids logarithms of
the number of paths. All logarithms of the size are floored and binary.
-/

namespace BurntMean

private theorem square_exp {x : Nat} (hx : 4 ≤ x) : x*x ≤ 2^x := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases small : x = 3
    · subst x
      decide
    have old := ih (by omega)
    have aux := Nat.mul_le_mul_left x (by omega : 3 ≤ x)
    rw [Nat.pow_succ 2 x, Nat.succ_mul, Nat.mul_succ]
    omega

private theorem small_power {L : Nat} (big : 64 ≤ L) : 2*L^4 ≤ 2^L := by
  have log : 6 ≤ L.log2 := (Nat.le_log2 (by omega)).mpr big
  have len := Nat.log2_self_le (by omega : L ≠ 0)
  have hi := Nat.le_trans (square_exp (show 4 ≤ L.log2 by omega)) len
  have low := Nat.mul_le_mul_left L.log2 log
  calc
    _ ≤ 2 * (2^(L.log2+1))^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _)
    _ = 2^((L.log2+1)*4+1) := by rw [Nat.pow_succ 2 ((L.log2+1)*4), Nat.pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Up to A steps, increasing the branching factor by at most 1/(2A)
costs at most one bit. -/
private theorem one_bit {u v A : Nat} (hu : 0 < u) (room : 2*v*A ≤ u) :
    (u+v)^A ≤ 2*u^A := by
  have aux (i : Nat) (hi : i ≤ A) : (u+v)^i * (u-v*i) ≤ u^i * u := by
    induction i with
    | zero => simp
    | succ i ih =>
      have l := Nat.le_trans (Nat.mul_le_mul_left (2*v) hi) room
      rw [Nat.mul_succ, Nat.mul_assoc 2] at l
      have step : (u+v)*(u-v*(i+1)) ≤ (u-v*i)*u := by
        let w := u-v*(i+1)
        have rel : u-v*i = w+v := by unfold w; rw [Nat.mul_succ]; omega
        rw [rel, Nat.add_mul, Nat.add_mul, Nat.mul_comm u]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left v (Nat.sub_le ..)) _
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ step)
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (ih (by omega))
  rw [Nat.mul_assoc] at room
  apply Nat.le_of_mul_le_mul_right _ hu
  calc
    _ ≤ (u+v)^A * (2*(u-v*A)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*((u+v)^A * (u-v*A)) := by ac_rfl
    _ ≤ 2*(u^A * u) := Nat.mul_le_mul_left _ (aux A (Nat.le_refl _))
    _ = _ := by ac_rfl


private theorem exponent_count {u v n A q L J N d : Nat}
    (ha : 0 < A) (step : (u+v)^A ≤ 2*u^A)
    (base : u ≤ 2^J) (weight : q ≤ 2^L) (length : d ≤ N)
    (bits : L*A + N + J*((N-d)*A) ≤ n*A) :
    q * (u+v)^N ≤ u^d * 2^n := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt ha)).mp
  have part : ((u+v)^N)^A ≤ 2^N * (u^d)^A * u^((N-d)*A) := by
    rw [← Nat.pow_mul, Nat.mul_comm N A, Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left step N)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc (2^N),
      ← Nat.pow_add, ← Nat.add_mul, Nat.add_sub_of_le length, Nat.mul_comm N]
    exact Nat.le_refl _
  rw [Nat.mul_pow, Nat.mul_pow (u^d)]
  calc
    _ ≤ (2^L)^A * (2^N * (u^d)^A * (2^J)^((N-d)*A)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left weight A)
        (Nat.le_trans part (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)))
    _ = (u^d)^A * 2^(L*A + N + J*((N-d)*A)) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul 2 L, Nat.pow_mul 2 J]
      ac_rfl
    _ ≤ (u^d)^A * 2^(n*A) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bits)
    _ = _ := by rw [Nat.pow_mul 2]


/-- The excess x rounds (1 - 1/(2r)) n/L upward. The upper rounding
cost and the lost weight of the two short tails fit in 1/(2r). -/
private theorem expectation {n L r x q : Nat} (hr : 0 < r)
    (extra : (2*r-1)*n ≤ 2*r*L*x) (nx : x ≤ n) (hq : q = 8*r*L) :
    (r*L*n + (r-1)*n)*q + r*L*(n+x)*2 ≤ r*L*(n+x)*q := by
  have pay : (r*L*n + (r-1)*n)*2 + n ≤ r*L*(n+x)*2 := by
    have split : 2*r-1 = (r-1)*2+1 := by omega
    rw [split, Nat.add_mul, Nat.one_mul] at extra
    rw [Nat.mul_add]
    grind
  have weight : r*L*(n+x)*2*2 ≤ n*q := by
    calc
      _ ≤ r*L*(2*n)*2*2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      _ = n*q := by rw [hq]; grind
  have bound := Nat.mul_le_mul_right q pay
  rw [Nat.add_mul] at bound
  grind

private theorem bit_budget {n r L x j t A : Nat}
    (ha : A = 16*r) (small : A*L ≤ n) (width : A*(1+j) ≤ L)
    (extra : 2*r*L*x ≤ (2*r-1)*n + 2*r*L)
    (lx : L*x ≤ n) (nx : x ≤ n) (tn : t < n)
    (slack : A * (L+1+j) * (1+t) ≤ n) (hr : 0 < r) :
    L*A + (n+x) + (L+1+j)*((n+x-(n-1-t))*A) ≤ n*A := by
  have e : A*L*x + 8*n ≤ n*A + n := by
    have h := Nat.mul_le_mul_left 8 extra
    have eq : (2*r-1)*n + n = 2*r*n := by
      rw [← Nat.succ_mul, show (2*r-1).succ = 2*r by omega]
    rw [ha] at small ⊢
    grind
  have loss := Nat.le_trans (Nat.mul_le_mul_right x width) lx
  have count : (L+1+j)*((n+x-(n-1-t))*A) =
      A*L*x + A*(1+j)*x + A*(L+1+j)*(1+t) := by
    rw [show n+x-(n-1-t) = x+(1+t) by omega]
    grind
  rw [count,Nat.mul_comm L A]
  omega


/-- For every reciprocal precision, choose a constant branch weight k,
a contact cutoff t and a time cutoff N. The exceptional fraction is at
most 2/q, with q chosen here to be the same as t. -/
theorem scale (r : Nat) (hr : 0 < r) : ∃ M : Nat, ∀ n ≥ M, ∃ k t N q : Nat,
    0 < k ∧ 0 < n ∧ 0 < q ∧ q ≤ t ∧ t < n ∧
    q * (n*k + n + 1)^N ≤ (n*k)^(n-1-t) * 2^n ∧
    (r*n.log2*n + (r-1)*n)*q + r*n.log2*N*2 ≤ r*n.log2*N*q := by
  let A := 16*r
  let j := 4*A
  let k := 2^j
  have pa : 0 < A := by unfold A; omega
  have pk : 0 < k := Nat.pow_pos (by decide)
  refine ⟨2^(64+A*(1+j)),?_⟩
  intro n large
  let L := n.log2
  let t := 8*r*L
  let x := ((2*r-1)*n)/(2*r*L)+1
  have pn : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large
  have hl : 64 + A*(1+j) ≤ L := (Nat.le_log2 (Nat.ne_of_gt pn)).mpr large
  have pl : 0 < L := by omega
  have pt : 0 < t := Nat.mul_pos (by omega) pl
  have al : A ≤ L := Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+j)) (by omega)
  have jl : 1+j ≤ L := Nat.le_trans (Nat.le_mul_of_pos_left _ pa) (by omega)
  have al2 : A*L ≤ L*L := Nat.mul_le_mul_right L al
  have sl : 2^L ≤ n := Nat.log2_self_le (Nat.ne_of_gt pn)
  have ll := Nat.le_trans (square_exp (show 4 ≤ L by omega)) sl
  have eq : A*L = 2*t := by unfold A t; grind
  have slack : A*(L+1+j)*(1+t) ≤ n := by
    calc
      _ ≤ L*(2*L)*(L*L) := Nat.mul_le_mul (Nat.mul_le_mul al (by omega)) (by omega)
      _ = 2*L^4 := by
        rw [show L^4 = (L*L)*(L*L) by simp [Nat.pow_succ]; ac_rfl]
        ac_rfl
      _ ≤ 2^L := small_power (by omega)
      _ ≤ n := sl
  have extra : 2*r*L*x ≤ (2*r-1)*n + 2*r*L := by
    unfold x
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  have dl : 0 < 2*r*L := Nat.mul_pos (by omega) pl
  have dsmall := Nat.le_trans (Nat.mul_le_mul_right L (show 2*r ≤ A by unfold A; omega))
    (Nat.le_trans al2 ll)
  have lx : L*x ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*r by omega)
    rw [← Nat.mul_assoc]
    have split : (2*r-1)*n + n = 2*r*n := by
      rw [← Nat.succ_mul, show (2*r-1).succ = 2*r by omega]
    omega
  have nx := Nat.le_trans (Nat.le_mul_of_pos_left x pl) lx
  have step : (n*k + (n+1))^A ≤ 2*(n*k)^A := by
    apply one_bit (Nat.mul_pos pn pk)
    calc
      _ ≤ 2*(2*n)*A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = n*j := by unfold j; grind
      _ ≤ n*k := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
  have base : n*k ≤ 2^(L+1+j) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self)
  have wt : t ≤ 2^L := Nat.le_trans (by omega : t ≤ L*L) (square_exp (by omega))
  refine ⟨k,t,n+x,t,pk,pn,pt,Nat.le_refl _,by omega,?_,?_⟩
  · rw [Nat.add_assoc (n*k)]
    exact exponent_count (d := n-1-t) (N := n+x) pa step base wt
      (Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..) (Nat.le_add_right ..)))
      (bit_budget rfl (by omega) (by omega) extra lx nx (by omega) slack hr)
  · exact expectation hr (Nat.le_of_lt (Nat.lt_mul_div_succ _ dl)) nx rfl

end BurntMean

