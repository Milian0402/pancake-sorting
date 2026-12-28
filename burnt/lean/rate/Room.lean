import rate.Restarts

/-!
Verification of the uniform grid and density thresholds. The only
population hypothesis on a large group of k rows is n ≤ k h² L.
The logarithmic size bound for L enters additively in log₂ log₂ n.
-/
namespace BurntLimit.Rate
open Runs

def budgetBits (h L : Nat) := (8*h^5*L).log2+1

namespace Room

variable {x y i j r a n k h L : Nat}

private theorem stretch (p : x ≤ 2^i) (le : i ≤ j) : x ≤ 2^j :=
  Nat.le_trans p (Nat.pow_le_pow_right (by decide) le)

private theorem add (p : x ≤ 2^i) (q : y ≤ 2^j) : x+y ≤ 2^(i+j+1) := by
  have := stretch p (Nat.le_add_right i j)
  have := stretch q (Nat.le_add_left j i)
  rw [Nat.pow_succ]
  omega

private theorem mul (p : x ≤ 2^i) (q : y ≤ 2^j) : x*y ≤ 2^(i+j) := by
  rw [Nat.pow_add]; exact Nat.mul_le_mul p q

private theorem exp (p : x ≤ 2^i) (j : Nat) : x^j ≤ 2^(i*j) := by
  rw [Nat.pow_mul]; exact Nat.pow_le_pow_left p _

private theorem self (x : Nat) : x ≤ 2^x := Nat.le_of_lt Nat.lt_two_pow_self

private theorem bitsOf (p : x ≤ 2^i) : x.log2 + 1 ≤ i+1 := by
  have le : x.log2 ≤ i := by
    by_cases z : x = 0
    · simp [z]
    apply Nat.le_of_not_gt
    intro lt
    have := Nat.le_trans (Nat.log2_self_le z) p
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
    omega
  omega

private theorem two : 2 ≤ 2^1 := by decide
private theorem one : 1 ≤ 2^0 := by decide

private theorem rack_bound (hh : 4 ≤ h) (rh : r ≤ 2*h) : rack r ≤ 2^(12*h) := by
  unfold rack
  exact stretch (mul two (mul (self _) (exp (by decide : 3 ≤ 2^2) _))) (by omega)

private theorem bits_bound (hh : 4 ≤ h) (rh : r ≤ 2*h) (ar : a ≤ 2^(12*h))
    (qr : x ≤ 2^(12*h)) : bits r a x ≤ 2^(30*h) := by
  unfold bits Receipt.Table.bits
  exact stretch (mul (add (mul two (mul ar (self _))) two) (mul two qr)) (by omega)

private theorem coefficient_bound (hh : 4 ≤ h) (rh : r ≤ 2*h) (ar : a ≤ 2^(12*h)) :
    coefficient r a ≤ 2^(100*h) := by
  let s := 2*a^2
  have hs : s ≤ 2^(1+2*a) := by
    rw [Nat.mul_comm 2 a]
    exact mul two (exp (self a) 2)
  have hb := mul (mul (mul two (self r)) (exp hs a)) hs
  have c := mul (mul (exp hs (r-1)) (exp hb (r-1))) (self a)
  have q := mul (mul (Nat.le_refl (2^r)) (add c (mul (self r) (self r))))
    (exp (by decide : 4 ≤ 2^2) r)
  apply Nat.le_trans (bitsOf q)
  have small := add one (mul two ar)
  have part := add (add (add one (self r)) (mul small ar)) small
  have cap := add (add (mul small (self (r-1))) (mul part (self (r-1)))) ar
  exact stretch (add (add (add (self r) (add (add cap (add (self r) (self r))) one))
    (mul two (self r))) one) (by omega)

theorem budget_cap (h L : Nat) : budgetBits h L ≤ 5*h + L.log2 + 5 := by
  have cap := bitsOf (mul (mul (by decide : 8 ≤ 2^3) (exp (self h) 5))
    (Nat.le_of_lt (Nat.lt_log2_self (n := L))))
  unfold budgetBits
  omega

private theorem reserve_bound (hh : 4 ≤ h) (rh : r ≤ 2*h) :
    reserve (budgetBits h L) r (rack r) ≤ 2^(220*h+2*L.log2) := by
  have ar := rack_bound hh rh
  have sr := stretch (self r) (show r ≤ 12*h by omega)
  have g := self (budgetBits h L)
  have g' := budget_cap h L
  have bits1 := bits_bound hh rh ar ar
  have bits2 := bits_bound hh rh (stretch one (Nat.zero_le _)) sr
  have coeff := coefficient_bound hh rh ar
  have mid := add (add g one) (mul (self r) (add one (mul two coeff)))
  have tail := add (add g (self 3)) bits2
  exact stretch (add (add (add one bits1) mid) tail) (by omega)

private theorem repeated (hh : 4 ≤ h) (rh : r ≤ 2*h) :
    (2*amp h r)^(rounds h) ≤ 2^(300*h^3*(h.log2+1)) := by
  let l := h.log2+1
  have bits : h ≤ 2^l := Nat.le_of_lt Nat.lt_log2_self
  have small : period h ≤ 2^(3*l) :=
    stretch (mul bits (mul bits bits)) (by omega)
  have high : power r ≤ 65*h := by unfold power; omega
  have prod := Nat.mul_le_mul (by unfold l; omega : 1+3*l ≤ 4*l) high
  have carry : 1 ≤ l*h := Nat.mul_pos (by unfold l; omega) (by omega)
  have total : 1+(1+3*l)*power r ≤ 300*l*h := by
    rw [show 4*l*(65*h) = 260*(l*h) by rw [show 260 = 4*65 by decide];ac_rfl] at prod
    rw [Nat.mul_assoc 300]
    omega
  apply stretch (exp (mul two (exp (mul two small) (power r))) (rounds h))
  apply Nat.le_trans (Nat.mul_le_mul_right _ total)
  unfold rounds l
  exact Nat.le_of_eq (by rw [Nat.pow_succ,Nat.pow_two];ac_rfl)

private theorem grid_bound (hh : 4 ≤ h) (rh : r ≤ 2*h) :
    gridCap h r (rack r) (budgetBits h L) ≤
      2^(300*h^3*(h.log2+1)+400*h+2*L.log2) := by
  have over := mul (reserve_bound (L := L) hh rh) (repeated hh rh)
  have sub := mul (mul (self h) (mul (self h) (self h)))
    (mul (by decide : 16 ≤ 2^4) (add over one))
  have g := add (coefficient_bound hh rh (rack_bound hh rh)) sub
  exact stretch (add one (mul (self r) (add one (mul two g)))) (by omega)

private theorem lift_size (hh : 4 ≤ h) (hl : 1 ≤ L)
    (big : n ≤ k*h^2*L)
    (scale : 10000*h^3*(h.log2+1) + 10*L.log2 ≤ n.log2.log2)
    (limit : i ≤ 2^(300*h^3*(h.log2+1)+400*h+2*L.log2)) :
    2^i * period h ≤ k := by
  have high : h ≤ h^3*(h.log2+1) := Nat.le_trans
    (Nat.le_self_pow (by decide : 3 ≠ 0) h) (Nat.le_mul_of_pos_right _ (by omega))
  have ne : n.log2 ≠ 0 := by
    intro z
    rw [z] at scale
    rw [Nat.mul_assoc 10000] at scale
    simp at scale
    omega
  have cap := add (add (add limit (self (h+(h+h)))) (self (h*2))) (self (L.log2+1))
  have paid := mul (mul (mul (Nat.le_refl (2^i)) (mul (self h) (mul (self h) (self h))))
    (exp (self h) 2)) (Nat.le_of_lt (Nat.lt_log2_self (n := L)))
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0 < h) (n := 2))
  rw [Nat.mul_right_comm _ L, Nat.mul_right_comm k L]
  apply Nat.le_trans _ big
  apply Nat.le_trans _ (Nat.log2_self_le (by intro eq; simp [eq] at ne))
  apply stretch paid
  apply Nat.le_trans _ (Nat.log2_self_le ne)
  apply stretch cap
  rw [Nat.mul_assoc 10000] at scale
  rw [Nat.mul_assoc 300]
  omega

/-- All the size inequalities used in a restart follow from the
single double-log threshold and the lower cutoff on group size. -/
theorem of_threshold (hh : 4 ≤ h) (hr : 0 < r) (rh : r ≤ 2*h)
    (hl : 1 ≤ L) (big : n ≤ k*h^2*L)
    (scale : 10000*h^3*(h.log2+1) + 10*L.log2 ≤ n.log2.log2) :
    Room n k h r (rack r) (budgetBits h L) := by
  have two_a : 2 ≤ rack r := Nat.le_mul_of_pos_right _
    (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))
  refine ⟨by omega,hr,rh,two_a,Nat.le_refl _,?_,?_,
    lift_size hh hl big scale (grid_bound hh rh)⟩
  · have le : 8*h^5*L ≤ 2^(budgetBits h L) := Nat.le_of_lt Nat.lt_log2_self
    calc
      _ ≤ 8*(k*h^2*L)*period h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ big)
      _ = k*(8*h^5*L) := by unfold period rounds; simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ le
  · apply Nat.le_trans (Nat.mul_le_mul_right _ (mul two (rack_bound hh rh)))
    exact lift_size hh hl big scale (stretch (self _) (by omega))

end Room

namespace Exposure
open Room

/-- The same threshold makes refusals sparse enough for a restart.
The base 6 is the degree bound after adding temporary boundaries. -/
theorem room {h L n k r : Nat} (hh : 4 ≤ h) (rh : r ≤ 2*h)
    (hl : 1 ≤ L) (big : n ≤ k*h^2*L)
    (scale : 10000*h^3*(h.log2+1) + 10*L.log2 ≤ n.log2.log2) :
    16*6^(8*(h^2+1)*h^2*L+8*h+2)*n*2^(overhead h r (rack r) (budgetBits h L)+1) ≤ k*k := by
  let x := 8*(h^2+1)*h^2*L+8*h+2
  let E := overhead h r (rack r) (budgetBits h L)
  let i := 4+3*x+h*2+(L.log2+1)+(E+1)
  have cut : i ≤ 2^(300*h^3*(h.log2+1)+400*h+2*L.log2) := by
    let j := 300*h^3*(h.log2+1)+400*h+2*L.log2-1
    have px := mul (mul (mul (by decide : 8 ≤ 2^3)
      (add (exp (self h) 2) one)) (exp (self h) 2)) (Nat.le_of_lt (Nat.lt_log2_self (n := L)))
    have qx := add (add px (mul (by decide : 8 ≤ 2^3) (self h))) two
    have lo : 4+3*x+h*2+(L.log2+1) ≤ 2^j := by
      exact stretch (add (add (add (self 4) (mul (self 3) qx))
        (self (h*2))) (self (L.log2+1))) (by unfold j; omega)
    have hi : E+1 ≤ 2^j :=
      stretch (add (mul (reserve_bound (L := L) hh rh) (repeated hh rh)) one)
        (by unfold j; omega)
    have eq : 300*h^3*(h.log2+1)+400*h+2*L.log2 = j+1 := by unfold j; omega
    rw [eq,Nat.pow_succ]
    unfold i
    omega
  have enough := lift_size hh hl big scale cut
  have period_pos : 0 < period h :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have cap := Nat.le_trans (Nat.le_mul_of_pos_right _ period_pos) enough
  have small : 16*6^x*h^2*L*2^(E+1) ≤ k := by
    apply Nat.le_trans _ cap
    exact mul (mul (mul (mul (by decide : 16 ≤ 2^4) (exp (by decide : 6 ≤ 2^3) x))
      (exp (self h) 2)) (Nat.le_of_lt Nat.lt_log2_self)) (Nat.le_refl _)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ big))
  apply Nat.le_trans _ (Nat.mul_le_mul_left k small)
  exact Nat.le_of_eq (by unfold x E; ac_rfl)

end Exposure

end BurntLimit.Rate
