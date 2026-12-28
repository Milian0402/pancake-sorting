import mean.MeanSpread

/-! Candidate windows are chosen without using the ranks. The cost of
ineligible marks can therefore be summed under the uniform rank law.
The same vector may occur more than once in a candidate list. -/

namespace BurntMean.Named
open Names Families Gaps

def gapCost (m d : Nat) (xs : List Nat) := 2^(2*ineligible m d xs) - 1

def chargeNames (m d k : Nat) (u xs : Order) :=
  if xs ∈ draws m k then gapCost m d (positions u xs) else 0

def cost (m d k : Nat) (b : Board) (u : Order) :=
  mass (b.ordinary k) (chargeNames m d k u)

variable {m d k s l j n : Nat}

private theorem single {xs : Order} (room : 4096*k^2*d ≤ m) :
    m * mass (orders m) (fun u => chargeNames m d k u xs) ≤
      4096*k^2*d * (orders m).length := by
  by_cases e : xs ∈ draws m k
  · have bound := Names.ineligible_moment e room
    have exactGap : (fun u => 2^(2*ineligible m d (positions u xs))) =
        fun u => chargeNames m d k u xs + 1 := by
      funext u
      simp only [chargeNames,if_pos e,gapCost]
      exact (Nat.sub_add_cancel (Nat.pow_pos (by decide))).symm
    rw [exactGap,mass_add,mass_const,Nat.mul_one,Nat.mul_add,Nat.add_mul] at bound
    rw [Nat.add_comm (m * (orders m).length)] at bound
    exact Nat.le_of_add_le_add_right bound
  · simp [chargeNames,e,mass_const]

private theorem one_board (b : Board) (room : 4096*k^2*d ≤ m) :
    m * mass (orders m) (cost m d k b) ≤
      (4096*k^2*d * (orders m).length) * (b.ordinary k).length := by
  change m * mass (orders m) (fun u => mass (b.ordinary k) (chargeNames m d k u)) ≤ _
  rw [mass_swap, ← mass_mul,Nat.mul_comm _ (b.ordinary k).length]
  exact mass_upper fun _ _ => single room

theorem board_budget {zs : List State} {bs : List Board} {B t : Nat}
    (unif : Spread t zs bs) (room : 4096*k^2*d ≤ t-1)
    (budget : ordinary bs k ≤ B * bs.length) :
    (t-1) * mass zs (fun z => cost (t-1) d k z.board z.order) ≤
      4096*k^2*d * B * zs.length := by
  rw [unif (cost (t-1) d k), ← mass_mul, unif.len]
  let C := 4096*k^2*d * (orders (t-1)).length
  calc
    _ ≤ mass bs (fun b => C * (b.ordinary k).length) :=
        mass_le fun b _ => one_board b room
    _ = C * ordinary bs k := mass_mul _ _ _
    _ ≤ C * (B * bs.length) := Nat.mul_le_mul_left _ budget
    _ = _ := by unfold C; ac_rfl

/-- The unconditional bound is over the actual named histories, at
any insertion time in any block, including immediately before a setup. -/
theorem history_budget (hs : 2 ≤ s) (hl : 1 ≤ l) (le : k ≤ l)
    (size : s+j*l ≤ n) (seedSize : n ≤ s*n.log2^4) (a u : Nat)
    (room : 4096*(k+1)^2*d ≤ s+j*l+u-1) :
    let zs := iterate (s+j*l) (output a s l j) u
    let m := s+j*l+u-1
    m * mass zs (fun z => cost m d (k+1) z.board z.order) ≤
      4096*(k+1)^2*d * ((s+j*l+2*u)*(2*n.log2^36)) * zs.length := by
  have unif := (spread_output (show 0 < s by omega) a l j).iterate (by omega) u
  apply board_budget unif room
  rw [ordinary,mass_map,List.length_map,Nat.mul_assoc (s+j*l+2*u)]
  exact within_block hs hl le size seedSize

end BurntMean.Named
