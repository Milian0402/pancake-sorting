import mean.MeanStats
import mean.MeanCoverage

/-! The accumulated price is unchanged at a birth and increases
by precisely the current charge at the last move of a block. -/
namespace BurntMean.Named
open Coins Families

private theorem birth_price (t : Nat) (zs : List State) (l : Nat) :
    mass (iterate t zs l) State.price = mass zs State.price * birthCount t l := by
  induction l with
  | zero => simp [iterate,birthCount]
  | succ l ih =>
    rw [iterate,mass_flat]
    simp only [births,mass_map,birth,mass_const,List.length_range,mass_mul,ih,birthCount]
    ac_rfl

theorem price_step (a s l j : Nat) :
    let t := s+j*l
    let xs := output a s l j
    let ys := output a s l (j+1)
    mass ys State.price =
      mass xs State.price * (birthCount t l * (t-1)) +
        mass ys (fun z => charge a t l z.word) := by
  intro t xs ys
  change mass ((iterate t xs l).flatMap (setups a t l)) State.price =
    _ + mass ((iterate t xs l).flatMap (setups a t l)) _
  rw [mass_flat,mass_flat]
  simp only [setups,mass_map,prepare,mass_add,mass_const,pivots,List.length_range',mass_mul,
    birth_price]
  congr 1
  ac_rfl

def credit (a P s l j : Nat) (parts : List Cell) : Prop :=
  let t := s+j*l
  let xs := output a s l j
  2*t*mass xs State.price + a*(P-1)*2^(l+1)*parts.length ≤
    2*t*xs.length*(a*P*2^(l+1)+j*(a+3))

theorem credit_start {s : Nat} (hs : 2 ≤ s) (a P l : Nat) :
    ∃ parts, Partition (ws (l+1) (output a s l 0)) parts ∧ credit a P s l 0 parts := by
  let c := ws (l+1) (output a s l 0)
  have h : ∀ u ∈ c, (u.map Prod.fst).Nodup := by
    intro u hu
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hu
    exact (mem_windows.mp hz).fresh
  have part := initial h
  refine ⟨_,part,?_⟩
  have bound := cells_le (valid_output (s := s) (by omega) a l 0) (Nat.succ_pos _) part
  have zero : mass (output a s l 0) State.price = 0 := by
    rw [output,birth_price]
    simp [start]
  simp only [credit,zero,Nat.mul_zero,Nat.zero_add,Nat.zero_mul,Nat.add_zero] at *
  rw [Nat.mul_comm (2*s*_) _]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) bound

end BurntMean.Named
