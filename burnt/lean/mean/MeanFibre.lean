import mean.MeanCharge
import mean.MeanNormalize

/-!
# Counting distinct outputs of the signed splitting experiment

We use a truncated exponential weight instead of a real logarithm.
For each endpoint, bound the weight of all histories giving it.
Then sum over endpoints and apply the tangent inequality to compare
this with the number of histories.
-/
namespace BurntMean

private theorem old_weight {W : List Trace} {S : List Stack}
    {B M : Nat} {g : Nat → Nat}
    (nd : S.Nodup) (sub : ∀ t ∈ W, t.1 ∈ S)
    (h : ∀ x, B * fibre W g x ≤ M) (f : Stack → Nat) :
    B * mass W (fun t => f t.1 * g t.2) ≤ mass S f * M := by
  rw [disintegrate nd sub, ← mass_mul, Nat.mul_comm (mass S f), ← mass_mul]
  apply mass_le
  intro x _
  rw [Nat.mul_left_comm, Nat.mul_comm M]
  exact Nat.mul_le_mul_left _ (h x)

private theorem initial (s a cap : Nat) (x : Stack) :
    fibre ((sample s).map (fun y => (y,0))) (ticket a cap) x ≤ (a+1)^cap := by
  unfold fibre
  rw [mass_map]
  change mass _ (fun y => if y = x then ticket a cap 0 else 0) ≤ _
  rw [mass_count,(sample_nodup s).count]
  split <;> simp [ticket]

private theorem pos_sample (s : Nat) : 0 < (sample s).length := by
  rw [sample_length]
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (fac_pos s)

theorem fibre_bound {seed a : Nat} (hs : 0 < seed) (ha : 0 < a)
    (l j cap : Nat) (y : Stack) :
    let W := history a seed l j
    (sample (seed+j*l)).length * (a+1)^(a*j) * fibre W (ticket a cap) y ≤
      W.length * (a+1)^cap * a^(a*j) := by
  induction j generalizing cap y with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,Nat.mul_zero,Nat.pow_zero,Nat.mul_one,history,
      List.length_map]
    exact Nat.mul_le_mul_left _ (initial seed a cap y)
  | succ j ih =>
    let s := seed+j*l
    let W := history a seed l j
    let p := charge a s l
    let V := update W (block l) p
    have pos : 0 < s := by unfold s; omega
    dsimp only
    rw [Nat.succ_mul,← Nat.add_assoc seed (j*l) l, history_length]
    change (sample (s+l)).length * (a+1)^(a*(j+1)) *
      fibre V (ticket a cap) y ≤ (W.length * degree s l) * _ * _
    by_cases pc : p y ≤ cap
    · let Y := mass W fun t => (block l t.1).count y * ticket a (cap-p y) t.2
      refine normalize (Y := Y) ha pos (pos_sample s) pc (degree_ratio s l)
        (charge_spec pos y) ?_ ?_
      · unfold V Y
        rw [fibre_update, ← mass_mul]
        apply mass_le
        intro t _
        rw [Nat.mul_left_comm (a^p y)]
        exact Nat.mul_le_mul_left _ (ticket_shift a cap (p y) t.2)
      · have old := old_weight (W := W) (S := sample s) (sample_nodup s)
          (fun _ h => history_sample h) (ih (cap - p y)) (fun x => (block l x).count y)
        rw [count_branches] at old
        exact old
    · unfold V
      rw [fibre_update]
      have z : (fun t : Trace => (block l t.1).count y * ticket a cap (t.2 + p y)) =
          fun _ => 0 := by
        funext t
        simp [ticket, show ¬ t.2 + p y ≤ cap by omega]
      rw [z,mass_const,Nat.mul_zero,Nat.mul_zero]
      exact Nat.zero_le _

end BurntMean
