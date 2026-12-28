import mean.MeanCredit
import mean.MeanGrowCells
import mean.MeanSetup
import mean.MeanAmortize

/-! Induct over whole blocks. Mixing in the first three births
pays for the other births, the restricted setup and the new price. -/
namespace BurntMean.Named
open Coins

variable {a s l j n P d u : Nat}

theorem credit_all (hs : 2 ≤ s) (hl : 3 ≤ l) (room : l ≤ s)
    (log : 1 ≤ n.log2) (ha : 0 < a) (pp : 0 < P) (seed : n ≤ s*n.log2^4)
    (reserve : 1000*a*P*2^(l+1)*(l+1)^2 ≤ s)
    (small : 8*a*(4096*(l+1)^2*d)*n.log2^36 ≤ s)
    (ds : d ≤ s) (ud : 20*u ≤ d) (speed : n^3 ≤ P*u^3) (size : s+j*l ≤ n) :
    ∃ parts, Partition (ws (l+1) (output a s l j)) parts ∧ credit a P s l j parts := by
  induction j with
  | zero => exact credit_start hs _ _ _
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at size
    let t := s+j*l
    have st : s ≤ t := Nat.le_add_right _ _
    obtain ⟨parts,old,inv⟩ := ih (by omega)
    have valid := valid_output (s := s) (by omega) a l j
    have pay : arity t ≤ P*u^3 := by
      apply Nat.le_trans _ speed
      rw [Nat.pow_succ,Nat.pow_two]
      unfold arity t
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    obtain ⟨ys,yg,mix⟩ := grow_cells valid hl pay (Nat.le_trans ds st) ud old
    have total := cells_le (valid_iterate valid l) (Nat.succ_pos _) yg
    obtain ⟨zs,zg,step⟩ := setup_transport (valid_iterate valid l) (by omega)
      (Nat.succ_pos _) yg a
    rw [iterate_size] at total step
    have bud := blocked_sum (s := s) (l := l) (j := j) hs (by omega) (by omega)
      seed ha small log (fun _ hz => covered_output (by omega) (Nat.le_refl _) hz)
    have res := Nat.le_trans reserve st
    have next := scaled_step rfl (by omega) (by omega) res total step mix bud
    refine ⟨zs,zg,?_⟩
    have val := valid_output (s := s) (by omega) a l (j+1)
    rw [Nat.succ_mul, ← Nat.add_assoc] at val
    have fee := cost_sum val (fun _ hz => noShort_output (by omega) hz) zg a
    rw [output_step_length, Nat.mul_assoc (output a s l j).length] at fee
    have result := amortize (B := s+(j+1)*l) (by omega) pp res inv fee next
      (price_step a s l j) (by rw [Nat.succ_mul]; omega)
    unfold credit
    dsimp only
    rw [output_step_length,Nat.mul_assoc (output a s l j).length,Nat.succ_mul j (a+3),
      ← Nat.add_assoc (a*P*2^(l+1))]
    exact result

end BurntMean.Named
