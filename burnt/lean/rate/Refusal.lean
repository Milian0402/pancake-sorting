import rate.Room

/-!
Expose a signed piece at a time. At each prefix at most D unused
pieces can lead to rejection. The resulting recurrence counts orders
with at least k refusals, allowing arbitrary adaptive decisions.
-/
namespace BurntLimit.Rate
open Boxes Completions Runs

inductive Exposure (D : Nat) : Nat → Nat → Nat → Prop
  | empty (j t : Nat) : Exposure D j t 0
  | all (j z : Nat) (le : z ≤ ordersCount j) : Exposure D j 0 z
  | step {j t : Nat} (good bad : List Nat)
      (ordinary : good.length ≤ 2*(j+1)) (few : bad.length ≤ 2*D)
      (g : ∀ x ∈ good, Exposure D j (t+1) x)
      (b : ∀ x ∈ bad, Exposure D j t x) :
      Exposure D (j+1) (t+1) (good.sum + bad.sum)

namespace Exposure

variable {n j k D z E t : Nat}

private theorem factorial_pos (m : Nat) : 0 < fac m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem central (j k : Nat) : fac (j+k) ≤ 2^(j+k)*fac j*fac k := by
  induction n : j+k generalizing j k with
  | zero => obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp n; exact Nat.le_refl _
  | succ i ih =>
    rw [fac,Nat.pow_succ]
    by_cases h : k ≤ j
    · cases j with
      | zero => omega
      | succ j =>
        have a := ih j k (by omega)
        rw [fac]
        apply Nat.le_trans (Nat.mul_le_mul (by omega : i+1 ≤ 2*(j+1)) a)
        exact Nat.le_of_eq (by ac_rfl)
    · cases k with
      | zero => omega
      | succ k =>
        have a := ih j k (by omega)
        rw [show fac (k+1) = (k+1)*fac k from rfl]
        apply Nat.le_trans (Nat.mul_le_mul (by omega : i+1 ≤ 2*(k+1)) a)
        exact Nat.le_of_eq (by ac_rfl)

theorem lower (t : Nat) : t^t ≤ 4^t*fac t := by
  have p := factorial_ratio (Nat.le_add_right t t)
  rw [Nat.add_sub_cancel] at p
  apply Nat.le_of_mul_le_mul_right _ (factorial_pos t)
  apply Nat.le_trans (Nat.le_trans p (central t t))
  rw [← Nat.two_mul,Nat.pow_mul]
  exact Nat.le_refl _

private theorem sum_cap (xs : List Nat) (f m : Nat) (bound : ∀ x ∈ xs, x*f ≤ m) :
    xs.sum*f ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,Nat.add_mul,List.length_cons,Nat.succ_mul,Nat.add_comm _ m]
    exact Nat.add_le_add (bound _ (.head _)) (ih (fun _ m => bound _ (.tail _ m)))

theorem impossible (e : Exposure D j t z) (many : j < t) : z = 0 := by
  induction e with
  | empty => rfl
  | all => omega
  | step good bad _ _ _ _ g b =>
    have zero (xs : List Nat) (h : ∀ x ∈ xs, x = 0) : xs.sum = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [List.sum_cons,h _ (.head _),ih (fun _ m => h _ (.tail _ m))]
    rw [zero good (fun _ m => g _ m (by omega)),zero bad (fun _ m => b _ m (by omega))]

private theorem tangent (j t : Nat) : j^(t+1) + (t+1)*j^t ≤ (j+1)^(t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = (j^(t+1)+(t+1)*j^t)*j + j^(t+1) := by
        rw [Nat.pow_succ j (t+1),Nat.add_mul (t+1) 1,Nat.one_mul,Nat.add_mul (j^(t+1)),
            Nat.mul_assoc (t+1), ← Nat.pow_succ j t,← Nat.add_assoc]
      _ ≤ (j+1)^(t+1)*j + (j+1)^(t+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [← Nat.mul_succ,Nat.pow_succ _ (t+1)]

private theorem next (j : Nat) : ordersCount (j+1) = 2*(j+1)*ordersCount j := by
  rw [ordersCount,Nat.pow_succ,fac,ordersCount]; ac_rfl

theorem count (e : Exposure D j t z) : z*fac t^2 ≤ ordersCount j*(D*j)^t := by
  by_cases small : j < t
  · rw [impossible e small,Nat.zero_mul]; exact Nat.zero_le _
  replace small := Nat.le_of_not_gt small
  induction e with
  | empty => rw [Nat.zero_mul]; exact Nat.zero_le _
  | all j z le => simpa [fac] using le
  | @step j t good bad normal few g _ ihg ihb =>
    have gg : good.sum*fac (t+1)^2 ≤ 2*(j+1)*(ordersCount j*(D*j)^(t+1)) := by
      by_cases h : j < t+1
      · have := sum_cap good (fac (t+1)^2) 0 (fun x mx => by simp [impossible (g _ mx) h])
        rw [Nat.mul_zero] at this
        exact Nat.le_trans this (Nat.zero_le _)
      · exact Nat.le_trans (sum_cap good _ _ (fun x mx => ihg x mx (by omega)))
          (Nat.mul_le_mul_right _ normal)
    have bb : bad.sum*fac t^2 ≤ 2*D*(ordersCount j*(D*j)^t) :=
      Nat.le_trans (sum_cap bad _ _ (fun x mx => ihb x mx (by omega)))
          (Nat.mul_le_mul_right _ few)
    have u : (t+1)^2 ≤ (j+1)*(t+1) := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ small
    rw [Nat.add_mul]
    calc
      _ = good.sum*fac (t+1)^2 + (bad.sum*fac t^2)*(t+1)^2 := by
        rw [show fac (t+1) = (t+1)*fac t from rfl, Nat.mul_pow]; ac_rfl
      _ ≤ 2*(j+1)*(ordersCount j*(D*j)^(t+1)) +
          2*D*(ordersCount j*(D*j)^t)*((j+1)*(t+1)) := Nat.add_le_add gg (Nat.mul_le_mul bb u)
      _ = ordersCount (j+1)*D^(t+1)*(j^(t+1)+(t+1)*j^t) := by
        rw [next,Nat.mul_pow D j,Nat.mul_pow D j,Nat.mul_add _ (j^(t+1)),Nat.pow_succ D t]
        ac_rfl
      _ ≤ ordersCount (j+1)*D^(t+1)*(j+1)^(t+1) := Nat.mul_le_mul_left _ (tangent j t)
      _ = _ := by rw [Nat.mul_pow D (j+1),Nat.mul_assoc]

theorem rare (e : Exposure D j k z) (pos : 0 < k) (size : j ≤ n)
    (room : 16*D*n*2^(E+1) ≤ k*k) : z*2^(k*E) < ordersCount j := by
  have fact : (D*j)^k * 2^(k*E) < fac k^2 := by
    have le := Nat.le_trans (Nat.mul_le_mul_right (2^(E+1))
      (Nat.mul_le_mul_left (16*D) size)) room
    have pk := Nat.mul_pos pos pos
    rw [Nat.pow_succ,← Nat.mul_assoc] at le
    have lt : 16*(D*j)*2^E < k*k := by rw [← Nat.mul_assoc 16];omega
    have power := Nat.pow_lt_pow_left lt (Nat.ne_of_gt pos)
    have ratio := Nat.pow_le_pow_left (lower k) 2
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul, Nat.mul_pow k k] at power
    rw [Nat.mul_pow,← Nat.pow_mul (4:Nat),Nat.mul_comm k 2,Nat.pow_mul,Nat.pow_two (k^k)] at ratio
    rw [Nat.mul_comm E k, Nat.mul_assoc] at power
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le power ratio)
  have p := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := j)) (factorial_pos j)
  apply Nat.lt_of_mul_lt_mul_right (a := fac k^2)
  rw [Nat.mul_right_comm]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ e.count)
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left fact p

end Exposure
end BurntLimit.Rate
