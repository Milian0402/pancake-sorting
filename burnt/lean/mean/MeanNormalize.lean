import mean.MeanTicket

/-!
A backward block has d choices and grows the sample size from S to T.
We charge the number h of possible explanations at the output. The
normalized upper bound thus composes across consecutive blocks.
-/

namespace BurntMean

theorem normalize {S T s H l j a cap p d h Z Y : Nat}
    (ha : 0 < a) (hs : 0 < s) (hS : 0 < S) (pc : p ≤ cap)
    (ratio : d*S*2^l = T*s)
    (cost : a*2^l*h ≤ p*s)
    (extension : Z ≤ a^p*Y)
    (prev : S*(a+1)^(a*j)*Y ≤ h*(H*(a+1)^(cap-p)*a^(a*j))) :
    T*(a+1)^(a*(j+1))*Z ≤ (H*d)*(a+1)^cap*a^(a*(j+1)) := by
  have price := geometric_price ha cost
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hs hS)
  rw [Nat.mul_succ, Nat.pow_add (a+1), Nat.pow_add a, ← Nat.mul_assoc _ s S,
    ← Nat.mul_assoc _ s S]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ T*((a+1)^(a*j)*(a+1)^a)*(a^p*Y)*s :=
      Nat.mul_le_mul_right s (Nat.mul_le_mul_left _ extension)
    _ = (T*s)*(a+1)^(a*j)*Y*((a+1)^a*a^p) := by ac_rfl
    _ = S*(a+1)^(a*j)*Y * (d*2^l*(a+1)^a*a^p) := by rw [← ratio]; ac_rfl
    _ ≤ h*(H*(a+1)^(cap-p)*a^(a*j)) * (d*2^l*(a+1)^a*a^p) :=
      Nat.mul_le_mul_right _ prev
    _ = (2^l*h*(a+1)^a*a^p) * (H*d*(a+1)^(cap-p)*a^(a*j)) := by ac_rfl
    _ ≤ (s*(a+1)^p*a^a) * (H*d*(a+1)^(cap-p)*a^(a*j)) :=
      Nat.mul_le_mul_right _ price
    _ = _ := by
      rw [show (a+1)^cap = (a+1)^p*(a+1)^(cap-p) by
        rw [← Nat.pow_add, Nat.add_sub_of_le pc]]
      ac_rfl

end BurntMean

