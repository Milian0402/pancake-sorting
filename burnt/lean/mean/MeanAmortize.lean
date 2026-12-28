import mean.MeanStats

/-!
# Amortizing the setup and mixing estimates

The setup has t−1 choices. Replacing the t+l possible ranks by this
factor incurs an error covered by the reserve along with the new and
discarded windows. The remaining weighted cell count is carried as a
potential, paid once across all blocks.
-/
namespace BurntMean.Named
variable {k l t a P Q y z N K c B M A F R X : Nat}

private theorem setup_error (hk : k = l+1) (size : 2 ≤ t) (room : l ≤ t)
    (total : y ≤ 2*(t+l)*(N*K))
    (step : z ≤ (t+l)*y + 20*(k+l+1)^2*(N*K)*(t+l)) :
    z ≤ (t-1)*y + (K*(t-1))*(350*k^2*N) := by
  have ranks : t+l = (t-1)+k := by omega
  have ratio : t+l ≤ 4*(t-1) := by omega
  have square : 4*(2*k+20*(k+l+1)^2) ≤ 350*k^2 := by subst k; grind
  apply Nat.le_trans step
  calc
    _ = (t-1)*y + (k*y + 20*(k+l+1)^2*(N*K)*(t+l)) := by
      rw [ranks,Nat.add_mul,Nat.add_assoc]
    _ ≤ (t-1)*y + (k*(2*(t+l)*(N*K)) + 20*(k+l+1)^2*(N*K)*(t+l)) :=
      Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ total) _) _
    _ = (t-1)*y + (t+l)*((2*k+20*(k+l+1)^2)*(N*K)) := by grind
    _ ≤ (t-1)*y + 4*(t-1)*((2*k+20*(k+l+1)^2)*(N*K)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ ratio) _
    _ = (t-1)*y + (K*(t-1))*(4*(2*k+20*(k+l+1)^2)*N) := by ac_rfl
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ square)) _

theorem scaled_step (hk : k = l+1) (size : 2 ≤ t) (room : l ≤ t)
    (reserve : 1000*a*P*Q*k^2 ≤ t)
    (total : y ≤ 2*(t+l)*(N*K))
    (step : z ≤ (t+l)*y + 20*(k+l+1)^2*(N*K)*(t+l))
    (mixed : Q*P*y ≤ K*((P-1)*Q*c+B+Q*P*(2*k*l)*N))
    (budget : a*B ≤ (2*t*a+t)*N) :
    a*Q*P*z ≤ (K*(t-1))*(a*(P-1)*Q*c+(2*t*a+2*t)*N) := by
  have err := setup_error hk size room total step
  have small : a*Q*P*((2*k*l)+350*k^2) ≤ t := by
    apply Nat.le_trans _ reserve
    subst k
    grind
  have pay := Nat.mul_le_mul_right N small
  have cover : a*((P-1)*Q*c+B+Q*P*(2*k*l)*N) + a*Q*P*(350*k^2*N) ≤
      a*(P-1)*Q*c+(2*t*a+2*t)*N := by grind
  calc
    _ ≤ a*Q*P*((t-1)*y + (K*(t-1))*(350*k^2*N)) := Nat.mul_le_mul_left _ err
    _ = a*(t-1)*(Q*P*y) + (K*(t-1))*(a*Q*P*(350*k^2*N)) := by grind
    _ ≤ a*(t-1)*(K*((P-1)*Q*c+B+Q*P*(2*k*l)*N)) +
        (K*(t-1))*(a*Q*P*(350*k^2*N)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ mixed) _
    _ = K*(t-1)*(a*((P-1)*Q*c+B+Q*P*(2*k*l)*N) + a*Q*P*(350*k^2*N)) := by grind
    _ ≤ _ := Nat.mul_le_mul_left _ cover

theorem amortize (size : 2 ≤ t) (pos : 0 < P) (reserve : 1000*a*P*Q*k^2 ≤ t)
    (inv : 2*t*M+a*(P-1)*Q*c ≤ 2*t*N*A)
    (price : 2*t*F ≤ a*Q*(z+N*R*k)+2*t*(N*R))
    (next : a*Q*P*z ≤ R*(a*(P-1)*Q*c+(2*t*a+2*t)*N))
    (sum : X = M*R+F) (le : t ≤ B) :
    2*B*X+a*(P-1)*Q*z ≤ 2*B*(N*R)*(A+(a+3)) := by
  have small : a*Q*k ≤ t := by
    apply Nat.le_trans _ reserve
    have sq : k ≤ k^2 := by cases k <;> grind
    have h : 1 ≤ 1000*P := by omega
    calc
      _ ≤ a*Q*k^2 := Nat.mul_le_mul_left _ sq
      _ ≤ (a*Q*k^2)*(1000*P) := Nat.le_mul_of_pos_right _ h
      _ = _ := by ac_rfl
  have pay := Nat.mul_le_mul_right (N*R) small
  have old := Nat.mul_le_mul_left R inv
  have pred : P = (P-1)+1 := by omega
  have shift : a*Q*P*z = a*Q*z + a*(P-1)*Q*z := by
    conv => lhs; rw [pred]
    grind
  rw [shift] at next
  have now : 2*t*X+a*(P-1)*Q*z ≤ 2*t*(N*R)*(A+(a+3)) := by
    rw [sum]
    grind
  have bound : X ≤ N*R*(A+(a+3)) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
    rw [← Nat.mul_assoc]
    omega
  have extra := Nat.mul_le_mul_left (2*(B-t)) bound
  have split : B = t+(B-t) := by omega
  rw [split]
  grind

end BurntMean.Named

