import Frequency

/-!
Expose specified rows in the current order. The width here depends on
the actual piece count, which can be much smaller than the initial
problem size after a restart.
-/
namespace BurntLimit.Rate
open Boxes Completions

def C (r a : Nat) := (2*a^2)^(r-1) * (2*r*(2*a^2)^a*(2*a^2))^(r-1) * a

theorem scarcity {j r u m τ B S Y : Nat} {pool : List Nat} {slot : Nat → Tuple}
    {states : List (List Nat)}
    (_hr : 0 < r) (round : m = pool.length) (uBound : 2*u ≤ m)
    (heavy : u + (2*(B^2))^r*τ ≤ pool.length)
    (bins : B^2 ≤ j) (bp : 0 < B)
    (nd : states.Nodup) (orders : ∀ s ∈ states, s.Perm (List.range j))
    (distinct : pool.Nodup) (d : (ranks r slot pool).Nodup)
    (range : ranks r slot pool ⊆ List.range j)
    (small : ∀ s ∈ states, (active (B^2) r τ pool slot (rankBin j (B^2)) s).length ≤ S)
    (cost : S * 4^r * Y ≤ (B^2)^r) :
    states.length * Y^u ≤ 2^m * 2^((B^2)^r) * fac j := by
  let W := binWidth j (B^2)
  have length := Tiles.Branches.length_le d range
  rw [ranks_length,List.length_range,← round] at length
  have fit := Nat.le_trans (Nat.mul_le_mul_right r uBound) length
  rw [Nat.mul_assoc] at fit
  have width : W * B^2 ≤ 4*(j-u*r) := by
    have := bin_width bins
    unfold W
    omega
  have one : S*W^r * Y ≤ (j-u*r)^r := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<(B^2)^r from Nat.pow_pos (Nat.pow_pos bp))
    calc
      _ = S*Y*(W*B^2)^r := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ S*Y*(4*(j-u*r))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width _)
      _ = S*4^r*Y*(j-u*r)^r := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ (B^2)^r*(j-u*r)^r := Nat.mul_le_mul_right _ cost
      _ = _ := Nat.mul_comm ..
  have bound := sparse_count nd orders distinct d range (bin_fit (Nat.pow_pos bp) (Nat.le_refl j))
    (fun i _ => bin_cap _ _ i) heavy small
  rw [← round] at bound
  calc
    _ ≤ (2^m * (2^((B^2)^r) * ((S*W^r)^u * fac (j-u*r)))) * Y^u :=
      Nat.mul_le_mul_right _ bound
    _ = 2^m * 2^((B^2)^r) * ((S*W^r * Y)^u * fac (j-u*r)) := by rw [Nat.mul_pow (S*W^r)]; ac_rfl
    _ ≤ 2^m * 2^((B^2)^r) * (((j-u*r)^r)^u * fac (j-u*r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left one _))
    _ ≤ _ := by
      rw [← Nat.pow_mul (j-u*r),Nat.mul_comm r u]
      exact Nat.mul_le_mul_left _ (factorial_ratio (by omega))

end BurntLimit.Rate
