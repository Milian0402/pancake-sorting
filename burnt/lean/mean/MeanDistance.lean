import mean.MeanMass
import mean.MeanWorld

/-! Minimum legal prefix-flip count and its uniform signed mean. -/

namespace BurntMean

open BurntLimit

def valid (x : List Int) : Prop :=
  (x.map Int.natAbs).Perm (List.range' 1 x.length)

private theorem exists_shortest (x : List Int) (v : valid x) :
    ∃ d, Path x (sorted x.length) d ∧ ∀ k, Path x (sorted x.length) k → d ≤ k := by
  let P := fun b => ∃ m, m ≤ b ∧ Path x (sorted x.length) m
  obtain ⟨d,⟨j,_,p⟩,best⟩ := minimum P _ (sufficient_three x.length x v)
  exact ⟨j, p, fun k h => by have := best k ⟨k,Nat.le_refl _,h⟩; omega⟩

open Classical in
noncomputable def distance (x : List Int) :=
  if h : valid x then Classical.choose (exists_shortest x h) else 0

theorem distance_spec {x : List Int} {n : Nat} (h : x ∈ sample n) :
    Path x (sorted n) (distance x) ∧ ∀ k, Path x (sorted n) k → distance x ≤ k := by
  have p := mem_sample.mp h
  have len : x.length = n := by simpa using p.length_eq
  have v : valid x := by unfold valid; rw [len]; exact p
  rw [← len, distance, dif_pos v]
  exact Classical.choose_spec (exists_shortest x v)

/-- The mean distance is total n divided by 2^n n!. -/
noncomputable def total (n : Nat) := mass (sample n) distance

theorem total_le_diameter (n : Nat) : total n ≤ 2^n * fac n * diameter n := by
  rw [← sample_length]
  apply mass_upper
  intro x hx
  obtain ⟨k,le,path⟩ := (diameter_spec n).1 x (mem_sample.mp hx)
  exact Nat.le_trans ((distance_spec hx).2 k path) le

end BurntMean
