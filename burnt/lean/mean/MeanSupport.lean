import mean.MeanRun
import mean.MeanInclusion
import mean.MeanRestrict

/-! Transfer the price estimate for named histories to a lower
bound for the number of distinct cheaply sortable signed stacks. -/
namespace BurntMean.Named

theorem many_cheap {s l j a b P : Nat} {parts : List Coins.Cell}
    (hs : 2 ≤ s) (hl : 1 ≤ l) (ha : 0 < a)
    (pay : 2*(3*j+a*P*2^(l+1)) ≤ a*b) (h : credit a P s l j parts) :
    ∃ us : List Stack, us.Nodup ∧ us ⊆ sample (s+j*l) ∧
      (∀ x ∈ us, distance x ≤ 3*s+j*(l+1)) ∧
      (sample (s+j*l)).length ≤ us.length * 2^(b+(s+5*((s+j*l).log2+1))) := by
  let V := (output a s l j).map trace
  have len : V.length = (output a s l j).length := List.length_map _
  apply restricted_outputs (a := a) (by omega) ha V (by rw [len]; exact output_pos hs _ _ _)
    pay (inclusion hs _ _ _) (by rw [len]; exact fraction hs hl _ _)
  rw [len]
  unfold V
  rw [mass_map]
  change mass (output a s l j) State.price ≤ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(s+j*l) by omega)
  rw [← Nat.mul_assoc,show a*j+(3*j+a*P*2^(l+1)) = a*P*2^(l+1)+j*(a+3) by grind]
  exact Nat.le_trans (Nat.le_add_right _ _) h

end BurntMean.Named
