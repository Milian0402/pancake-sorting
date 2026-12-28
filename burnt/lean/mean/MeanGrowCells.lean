import mean.MeanTransport
import mean.MeanFraction

/-!
# Cost of the cell partition after a block of insertions

Use the first three insertions to mix the surviving windows. Subsequent
insertions transport the old cells. Each new window contributes one
singleton cell, paid for at the insertion that creates it.
-/
namespace BurntMean.Named
open Coins

variable {zs : List State} {parts : List Cell} {t l k P b d : Nat}

private theorem add_extras {old extra : Cell} (part : Partition old parts)
    (pm : (ws k zs).Perm (old ++ extra)) :
    ∃ ys, Partition (ws k zs) ys ∧ ys.length = parts.length + extra.length := by
  have nd (u) (hu : u ∈ extra) : (u.map Prod.fst).Nodup := by
    have m := pm.symm.subset (List.mem_append.mpr (.inr hu))
    obtain ⟨_,_,hw⟩ := List.mem_flatMap.mp m
    exact (mem_windows.mp hw).fresh
  have both := part.append (initial nd)
  exact ⟨_,⟨pm.trans both.1,both.2⟩,by rw [List.length_append,List.length_map]⟩

private theorem single_cells (h : ∀ z ∈ zs, Valid t z) (part : Partition (ws k zs) parts) :
    ∃ ys, Partition (ws k (zs.flatMap (births t))) ys ∧
      ys.length ≤ t*parts.length + 2*k*(zs.flatMap (births t)).length := by
  obtain ⟨extra,pm,count⟩ := single_transport h k
  let fs := (List.range t).map fun i => step (i+1)
  have motion : ∀ f ∈ fs, Motion f := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact step_motion _
  obtain ⟨ps,old,size⟩ := transport part fs motion
  unfold fs at old size
  rw [List.flatMap_map] at old
  rw [List.length_map,List.length_range] at size
  obtain ⟨ys,good,len⟩ := add_extras old pm
  exact ⟨ys,good,by rw [len,size]; exact Nat.add_le_add_left count _⟩

private theorem triple_cells (h : ∀ z ∈ zs, Valid t z)
    (price : arity t ≤ P*b^3) (dt : d ≤ t) (small : 20*b ≤ d)
    (part : Partition (ws k zs) parts) :
    ∃ ys, Partition (ws k (iterate t zs 3)) ys ∧
      2^k*P*ys.length ≤ birthCount t 3 *
        ((P-1)*2^k*parts.length + mass (ws k zs) (blocked t d) + 2^k*P*(2*k*3)*zs.length) := by
  obtain ⟨extra,pm,count⟩ := triple_transport h k
  have size (u) (hu : u ∈ ws k zs) : u.length = k := by
    obtain ⟨_,_,hw⟩ := List.mem_flatMap.mp hu
    exact (mem_windows.mp hw).length
  have bounds (u) (hu : u ∈ ws k zs) (m) (hm : m ∈ u) : m.1 ≤ t := by
    obtain ⟨z,hz,hw⟩ := List.mem_flatMap.mp hu
    rw [← (h _ hz).len]
    exact Nat.le_of_lt ((mem_windows.mp hw).bounds m hm).2
  obtain ⟨ps,old,le⟩ := mix price dt small part size bounds
  obtain ⟨ys,good,len⟩ := add_extras old pm
  refine ⟨ys,good,?_⟩
  rw [len,Nat.mul_add,Nat.mul_add (birthCount t 3) _ (2^k*P*(2*k*3)*zs.length)]
  have eq : birthCount t 3 = arity t := by simp [birthCount,arity]
  apply Nat.add_le_add (by rw [eq]; exact le)
  apply Nat.le_trans (Nat.mul_le_mul_left _ count)
  rw [iterate_size,show 6*k = 2*k*3 by omega]
  exact Nat.le_of_eq (by ac_rfl)


private theorem step_bound {A B F K L N S T X : Nat}
    (part : N ≤ T*X + K*(S*(B*T))) (ih : A*X ≤ B*(F + A*(K*L)*S)) :
    A*N ≤ B*T*(F + A*(K*(L+1))*S) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ part)
  rw [Nat.mul_add,Nat.mul_left_comm A T X, Nat.mul_succ K L,
    Nat.mul_add A (K*L) K,Nat.add_mul (A*(K*L)),← Nat.add_assoc,
    Nat.mul_add (B*T)]
  apply Nat.add_le_add
  · rw [Nat.mul_comm B T,Nat.mul_assoc T B]
    exact Nat.mul_le_mul_left _ ih
  · exact Nat.le_of_eq (by ac_rfl)

/-- The mixing gain is charged once. New windows cost at most 2k
cells per insertion per completed history. -/
theorem grow_cells (h : ∀ z ∈ zs, Valid t z) (width : 3 ≤ l)
    (price : arity t ≤ P*b^3) (dt : d ≤ t) (small : 20*b ≤ d)
    (part : Partition (ws k zs) parts) :
    ∃ ys, Partition (ws k (iterate t zs l)) ys ∧
      2^k*P*ys.length ≤ birthCount t l *
        ((P-1)*2^k*parts.length + mass (ws k zs) (blocked t d) + 2^k*P*(2*k*l)*zs.length) := by
  induction width with
  | refl => exact triple_cells h price dt small part
  | @step l _ ih =>
    obtain ⟨ps,good,le⟩ := ih
    obtain ⟨ys,ok,count⟩ := single_cells (valid_iterate h l) good
    have len := iterate_size t zs (l+1)
    rw [iterate,birthCount] at len
    rw [len] at count
    refine ⟨ys,ok,?_⟩
    rw [birthCount]
    exact step_bound count le

end BurntMean.Named

