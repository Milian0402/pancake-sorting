import mean.MeanNamed

/-!
# Weight of the restricted histories

The seed starts with a single positive letter and uses only splits.
After each further block only names already present at its start
are eligible as setup pivots. The extra cost of all pivot restrictions
is bounded by a single squared ratio of final and initial cut counts.
-/
namespace BurntMean.Named

open Families

private theorem regular {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

def birthCount (s : Nat) : Nat → Nat
  | 0 => 1
  | l+1 => birthCount s l * (s+l)

theorem birthCount_pos {s : Nat} (hs : 0 < s) (l : Nat) : 0 < birthCount s l := by
  induction l with
  | zero => exact Nat.succ_pos 0
  | succ l ih => exact Nat.mul_pos ih (by omega)

private theorem degree_last (s l : Nat) : degree s (l+1) = degree s l * (s+l+1) := by
  induction l generalizing s with
  | zero => rfl
  | succ l ih =>
    rw [degree,ih,degree,Nat.mul_assoc,show s+1+l+1 = s+(l+1)+1 by omega]

theorem degree_eq (s l : Nat) : degree s l = birthCount s l * (s+l) := by
  induction l with
  | zero => simp [degree,birthCount]
  | succ l ih =>
    rw [degree_last,ih,birthCount,Nat.add_assoc]

theorem iterate_size (s : Nat) (zs : List State) (l : Nat) :
    (iterate s zs l).length = zs.length * birthCount s l := by
  induction l with
  | zero => simp [iterate,birthCount]
  | succ l ih =>
    rw [iterate,regular _ _ (s+l) (by simp [births]),ih,birthCount,Nat.mul_assoc]

theorem output_seed_length (a s l : Nat) :
    (output a s l 0).length = fac (s-1) := by
  have seed (m : Nat) : birthCount 1 m = fac m := by
    induction m with
    | zero => rfl
    | succ i ih => rw [birthCount,ih,fac,Nat.mul_comm,Nat.add_comm 1]
  rw [output,iterate_size,seed,List.length_singleton,Nat.one_mul]

theorem output_step_length (a s l j : Nat) :
    (output a s l (j+1)).length =
      (output a s l j).length * birthCount (s+j*l) l * (s+j*l-1) := by
  rw [output,regular _ _ (s+j*l-1) (by simp [setups,pivots]),iterate_size]

theorem output_pos {s : Nat} (hs : 2 ≤ s) (a l j : Nat) :
    0 < (output a s l j).length := by
  induction j with
  | zero =>
    rw [output_seed_length]
    exact fac_pos _
  | succ j ih =>
    rw [output_step_length]
    exact Nat.mul_pos (Nat.mul_pos ih (birthCount_pos (by omega) _)) (by omega)


private theorem square_ratio {m l : Nat} (hm : 2 ≤ m) (hl : 1 ≤ l) :
    (m-1)^2 * (m+l) ≤ (m-1)*(m+l-1)^2 := by
  let t := m-1
  have le : t*(t+l+1) ≤ (t+l)*(t+l) := by
    have := Nat.le_mul_of_pos_right t hl
    rw [Nat.mul_succ, Nat.add_mul t l, Nat.mul_add l, Nat.mul_comm l t]
    omega
  rw [Nat.pow_two,Nat.pow_two,Nat.mul_assoc,
    show m+l = t+l+1 by unfold t; omega,
    show t+l+1-1 = t+l by omega]
  exact Nat.mul_le_mul_left _ le

/-- The history count is unrestricted except for the initial seed
and a telescoping product of the per-block losses. -/
theorem ratio {s l : Nat} (hs : 2 ≤ s) (hl : 1 ≤ l) (a j : Nat) :
    (history a s l j).length * (s-1)^2 ≤
      (output a s l j).length * (2^s*s) * (s+j*l-1)^2 := by
  induction j with
  | zero =>
    have eq : fac s = s * fac (s-1) := by
      cases s with
      | zero => omega
      | succ s => rw [fac,Nat.succ_sub_one]
    rw [history,List.length_map,sample_length,eq,output_seed_length,Nat.zero_mul,Nat.add_zero]
    exact Nat.le_of_eq (by ac_rfl)
  | succ j ih =>
    let t := s+j*l
    let C := (output a s l j).length * (2^s*s)
    let h := (history a s l j).length
    let b := birthCount t l
    have shrink := square_ratio (show 2 ≤ t by unfold t; omega) hl
    rw [history_length,degree_eq,output_step_length,Nat.succ_mul j,← Nat.add_assoc s]
    calc
      _ = h*(s-1)^2 * (b*(t+l)) := by unfold h b t; ac_rfl
      _ ≤ C*(t-1)^2 * (b*(t+l)) := Nat.mul_le_mul_right _ ih
      _ = C*b*((t-1)^2 * (t+l)) := by ac_rfl
      _ ≤ C*b*((t-1)*(t+l-1)^2) := Nat.mul_le_mul_left _ shrink
      _ = _ := by unfold C b t; ac_rfl


/-- The loss in history count is at most s bits for signs plus
a logarithmic allowance for the seed and pivot restrictions. -/
theorem fraction {s l : Nat} (hs : 2 ≤ s) (hl : 1 ≤ l) (a j : Nat) :
    (history a s l j).length ≤
      (output a s l j).length * 2^(s+5*((s+j*l).log2+1)) := by
  let n := s+j*l
  let D := (output a s l j).length
  let L := n.log2+1
  have up : n ≤ 2^L := Nat.le_of_lt Nat.lt_log2_self
  have small : s*(n-1)^2 ≤ 2^(5*L) := by
    have sn : s ≤ n := Nat.le_add_right _ _
    calc
      _ ≤ 2^L*(2^L)^2 :=
        Nat.mul_le_mul (Nat.le_trans sn up) (Nat.pow_le_pow_left (Nat.le_trans (Nat.sub_le ..) up) _)
      _ = 2^(L+L*2) := by rw [Nat.pow_add 2 L (L*2),Nat.pow_mul 2 L 2]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (history a s l j).length * (s-1)^2 :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    _ ≤ D * (2^s*s) * (n-1)^2 := ratio hs hl a j
    _ = D * (2^s * (s*(n-1)^2)) := by ac_rfl
    _ ≤ D * (2^s * 2^(5*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
    _ = _ := by rw [← Nat.pow_add]

end BurntMean.Named

