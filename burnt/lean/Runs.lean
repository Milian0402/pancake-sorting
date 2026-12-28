import Frequency

/-!
Cost of successive batches on one side of the signed schedule.
The tax for one copy after the last full batch is paid once per
remaining row, with at most one such tail per type. Both sides
can use the same upper bounds on arity and number of types.
-/
namespace BurntLimit.Runs

def rack (R : Nat) := 2*((R+1)*3^(2*R))
def span (h R : Nat) := 2*h*rack R
def cutoff (h R L : Nat) := 8*h*rack R*(L+1)

variable {n h R L rows packets k l a d q : Nat}

theorem rack_pos (R : Nat) : 0 < rack R :=
  Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))

theorem rack_le (small : k ≤ R) : rack k ≤ rack R :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_le_succ small)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ small)))

theorem span_pos (hp : 0 < h) (R : Nat) : 0 < span h R :=
  Nat.mul_pos (Nat.mul_pos (by decide) hp) (rack_pos _)

theorem cutoff_pos (hp : 0 < h) (R L : Nat) : 0 < cutoff h R L :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp) (rack_pos _)) (Nat.succ_pos _)

/-- Costs of the individual operations. A full batch takes span rows.
A tail has fewer than the threshold used by Stage.ValidAt. -/
inductive Bill (n h R L : Nat) : Nat → Nat → Nat → Prop
  | nil : Bill n h R L 0 0 0
  | full {r p t k x} (small : k ≤ R) (paid : x ≤ rack k) (rest : Bill n h R L r p t) :
      Bill n h R L (span h R+r) (x+p) t
  | tail {r p t k x d} (small : k ≤ R) (few : d < 2*(n/cutoff h R L+1))
      (paid : x ≤ d*rack k) (rest : Bill n h R L r p t) :
      Bill n h R L (d+r) (x+p) (t+1)

/-- L counts tails, including any empty ones, not full batches. -/
def Charges (n h R L rows packets : Nat) :=
  ∃ t, t ≤ L ∧ Bill n h R L rows packets t

private theorem Bill.pay {t : Nat} (b : Bill n h R L rows packets t)
    (hp : 0 < h) (big : cutoff h R L ≤ n) :
    2*h*packets ≤ rows + 8*h*rack R*t*(n/cutoff h R L) := by
  induction b with
  | nil => simp
  | @full r p t k x small paid _ ih =>
    have e : 2*h*x ≤ span h R := Nat.mul_le_mul_left _ (Nat.le_trans paid (rack_le small))
    rw [Nat.mul_add]
    omega
  | @tail r p t k x d small few paid _ ih =>
    have z := Nat.div_pos big (cutoff_pos hp _ _)
    have cap : 2*h*x ≤ 8*h*rack R*(n/cutoff h R L) := by
      calc
        _ ≤ 2*h*(d*rack k) := Nat.mul_le_mul_left _ paid
        _ ≤ 2*h*(4*(n/cutoff h R L)*rack R) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (rack_le small))
        _ = _ := by rw [show 8 = 2*4 from rfl]; ac_rfl
    rw [Nat.mul_add,Nat.mul_succ (8*h*rack R),Nat.add_mul]
    omega

theorem Charges.bound (p : Charges n h R L rows packets) (hp : 0 < h)
    (big : cutoff h R L ≤ n) (count : rows ≤ n) : packets ≤ n/h := by
  obtain ⟨t,ht,b⟩ := p
  have cap := Nat.le_trans (Nat.mul_le_mul_right (n/cutoff h R L)
    (Nat.mul_le_mul_left (8*h*rack R) (Nat.le_succ_of_le ht))) (Nat.mul_div_le _ _)
  have pay := b.pay hp big
  rw [Nat.mul_assoc 2 h packets,Nat.mul_comm h packets] at pay
  apply (Nat.le_div_iff_mul_le hp).mpr
  omega

end BurntLimit.Runs
