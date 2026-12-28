import mean.MeanTrace
import mean.MeanBlock

/-!
# Charging the explanations of each generated stack

At a block end, the price of a stack is the number of explanations
divided by its uniform mean s/2^l, scaled by a and rounded upward.
The update retains all histories, including those with the same output.
-/
namespace BurntMean

def charge (a s l : Nat) (y : Stack) : Nat :=
  a*2^l*ways s l y / s + 1

theorem charge_spec {a s l : Nat} (hs : 0 < s) (y : Stack) :
    a*2^l*ways s l y ≤ charge a s l y * s := by
  rw [Nat.mul_comm (charge _ _ _ _)]
  exact Nat.le_of_lt (Nat.lt_mul_div_succ _ hs)

def history (a seed l : Nat) : Nat → List Trace
  | 0 => (sample seed).map (fun x => (x,0))
  | j+1 => update (history a seed l j) (block l) (charge a (seed+j*l) l)

variable {a seed l j : Nat} {t : Trace}

theorem history_sample (h : t ∈ history a seed l j) : t.1 ∈ sample (seed+j*l) := by
  induction j generalizing t with
  | zero =>
    rw [history,List.mem_map] at h
    obtain ⟨x,m,rfl⟩ := h
    simpa using m
  | succ j ih =>
    rw [history,update,List.mem_flatMap] at h
    obtain ⟨u,hu,ht⟩ := h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    rw [Nat.succ_mul j, ← Nat.add_assoc]
    exact block_sample (ih hu) hy

theorem history_distance (h : t ∈ history a seed l j) :
    distance t.1 ≤ 3*seed+j*(l+1) := by
  induction j generalizing t with
  | zero =>
    rw [history,List.mem_map] at h
    obtain ⟨x,m,rfl⟩ := h
    obtain ⟨k,le,path⟩ := BurntLimit.sufficient_three seed x (mem_sample.mp m)
    rw [Nat.zero_mul,Nat.add_zero]
    exact Nat.le_trans ((distance_spec m).2 k path) le
  | succ j ih =>
    rw [history,update,List.mem_flatMap] at h
    obtain ⟨u,hu,ht⟩ := h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    rw [Nat.succ_mul j, ← Nat.add_assoc]
    exact Nat.le_trans (block_distance (history_sample hu) hy) (Nat.add_le_add_right (ih hu) _)

theorem history_length (a seed l j : Nat) :
    (history a seed l (j+1)).length = (history a seed l j).length * degree (seed+j*l) l := by
  rw [history]
  exact update_length (fun _ m => block_length (history_sample m)) _

end BurntMean
