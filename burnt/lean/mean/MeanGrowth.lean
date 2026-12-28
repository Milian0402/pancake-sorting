import mean.MeanSchedule

/-!
# Absorbing fixed powers of the bit length

If a block uses at most a fixed fraction of the available bits, the
unused fraction eventually pays for any fixed polynomial. We compare
the bit cost with the square of the bit length of L.
-/
namespace BurntMean

private theorem bits_square {q : Nat} (large : 4 ≤ q) : q^2 ≤ 2^q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases e : q = 3
    · subst q; decide
    rw [Nat.pow_succ 2 q,Nat.mul_comm (2^q)]
    exact Nat.le_trans (Tilts.half (show 0 < q by omega) (by omega))
      (Nat.mul_le_mul_left _ (ih (by omega)))

theorem poly_saving (C D R : Nat) (hr : 0 < R) :
    ∃ M : Nat, ∀ L l : Nat, M ≤ L → R*l ≤ (R-1)*L → C*L^D*2^l ≤ 2^L := by
  refine ⟨max C (2^(4+2*(R*(D+1)))),?_⟩
  intro L l large width
  obtain ⟨size,huge⟩ := Nat.max_le.mp large
  have pos : 0 < L := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) huge
  let q := L.log2
  have bits : 4 + 2*(R*(D+1)) ≤ q := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr huge
  have room : q^2 ≤ L := Nat.le_trans (bits_square (by omega)) (Nat.log2_self_le (Nat.ne_of_gt pos))
  have pay : R*((q+1)*(D+1)) ≤ L := by
    apply Nat.le_trans _ room
    rw [Nat.pow_two,Nat.mul_comm (q+1),←Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (show q+1 ≤ 2*q by omega))
    rw [←Nat.mul_assoc,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have save : (q+1)*(D+1) + l ≤ L := by
    have exactSub : (R-1)*L + L = R*L := by
      rw [←Nat.succ_mul,show (R-1).succ = R by omega]
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [Nat.mul_add]
    omega
  have cmp : C*L^D ≤ 2^((q+1)*(D+1)) := by
    rw [Nat.pow_mul,Nat.pow_succ,Nat.mul_comm C]
    have fit : L ≤ 2^(q+1) := Nat.le_of_lt Nat.lt_log2_self
    exact Nat.mul_le_mul (Nat.pow_le_pow_left fit _) (Nat.le_trans size fit)
  apply Nat.le_trans (Nat.mul_le_mul_right _ cmp)
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) save

end BurntMean
