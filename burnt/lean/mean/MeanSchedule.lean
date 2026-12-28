import mean.MeanTransfer

/-!
# Choice of a constant block length for the signed reverse experiment

Write L = floor(log₂ n). The starting size s is the first integer
above n/L⁴ congruent to n modulo the block length. An arbitrary signed
seed costs at most 3s flips, leaving room for one setup per block.
-/
namespace BurntMean

theorem plan_width {r L : Nat} (hr : 0 < r) (large : 8*r ≤ L) :
    let l := ((8*r-1)*L)/(8*r)
    0 < l ∧ l ≤ L ∧ 8*r*l ≤ (8*r-1)*L ∧ 8*r*L ≤ (8*r+3)*l ∧ 2*L ≤ 3*l := by
  let R := 8*r
  let l := ((R-1)*L)/R
  have pos : 0 < R := by unfold R; omega
  have lower : 8 ≤ R := by unfold R; omega
  have bits : R ≤ L := large
  have lo : (R-1)*L < R*(l+1) := Nat.lt_mul_div_succ _ pos
  have hi : R*l ≤ (R-1)*L := Nat.mul_div_le ..
  have exactSub : (R-1)*L + L = R*L := by
    rw [← Nat.succ_mul, show (R-1).succ = R by omega]
  rw [Nat.mul_succ] at lo
  have bound : 6*L ≤ R*L := Nat.mul_le_mul_right _ (by omega)
  have frac : 2*L ≤ 3*l := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm R, Nat.mul_left_comm R 3]
    omega
  change 0 < l ∧ l ≤ L ∧ R*l ≤ (R-1)*L ∧ R*L ≤ (R+3)*l ∧ 2*L ≤ 3*l
  rw [Nat.add_mul R]
  exact ⟨by omega,Nat.le_of_mul_le_mul_left (by omega) pos,hi,by omega,frac⟩


private theorem seed_room {r n L : Nat} (hr : 0 < r)
    (bits : 32*r ≤ L) (room : L^4 ≤ n) :
    16*r*L*(n/L^4 + 1 + L) ≤ n := by
  have high : L+1 ≤ L*L := by
    have := Nat.mul_le_mul_right L (show 2 ≤ L by omega)
    omega
  have factor : 32*r*L ≤ L*L := Nat.mul_le_mul_right _ bits
  have start : 32*r*L*(L+1) ≤ n := by
    apply Nat.le_trans (Nat.mul_le_mul factor high)
    rwa [show L*L*(L*L) = L^4 by simp [Nat.pow_succ]; ac_rfl]
  have lower : 32*r*L ≤ L^4 :=
    Nat.le_trans factor (by rw [← Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide))
  have finish : 32*r*L*(n/L^4) ≤ n :=
    Nat.le_trans (Nat.mul_le_mul_right _ lower) (Nat.mul_div_le ..)
  grind

theorem plan_partition {n L l r : Nat} (hr : 0 < r) (bits : 32*r ≤ L)
    (room : L^4 ≤ n) (pl : 0 < l) (ll : l ≤ L) :
    ∃ s j : Nat, n = s + j*l ∧ 0 < s ∧ n ≤ s * L^4 ∧ 16*r*L*s ≤ n ∧ s ≤ n/L^4+1+L := by
  let y := n/L^4+1
  let j := (n-y)/l
  let s := n-j*l
  have fit : 16*r*L*(y+L) ≤ n := seed_room hr bits room
  have small := Nat.le_trans (Nat.le_mul_of_pos_left _
    (show 0 < 16*r*L from Nat.mul_pos (by omega) (by omega))) fit
  have right : j*l ≤ n-y := Nat.div_mul_le_self ..
  have left : n-y < l*(j+1) := Nat.lt_mul_div_succ _ pl
  rw [Nat.mul_succ,Nat.mul_comm l j] at left
  have sy : y ≤ s := by unfold s; omega
  have py : 0 < y := Nat.succ_pos _
  refine ⟨s,j,by unfold s; omega,by omega,?_,?_,by change s ≤ y+L; unfold s; omega⟩
  · have pos := Nat.pow_pos (n := 4) (show 0 < L by omega)
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ _ pos)) (Nat.mul_le_mul_left _ sy)
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (show s ≤ y+L by unfold s; omega)) fit

theorem plan_cost {r n L l s j : Nat} (parts : n = s + j*l)
    (width : 8*r*L ≤ (8*r+3)*l) (seed : 16*r*L*s ≤ n) :
    2*r*L*(3*s+j*(l+1)) ≤ 2*r*L*n+(2*r+1)*n := by
  have setup : 8*r*L*j ≤ (8*r+3)*n := by
    apply Nat.le_trans (Nat.mul_le_mul_right j width)
    rw [Nat.mul_assoc,Nat.mul_comm l j]
    exact Nat.mul_le_mul_left _ (by omega)
  have pay : 2*r*L*(2*s+j) ≤ (2*r+1)*n := by grind
  rw [show 3*s+j*(l+1) = n+(2*s+j) by rw [Nat.mul_succ]; omega,Nat.mul_add]
  exact Nat.add_le_add_left pay _

end BurntMean
