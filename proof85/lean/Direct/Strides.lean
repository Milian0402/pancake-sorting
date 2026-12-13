import Direct.StrideBound
import Direct.StridePaths
namespace Pancakes.Direct.Stride
open List
variable {n h i x t k b : Nat} {ks cs p q : Row}

theorem size_down (t : Nat) : (down t).length = 2*t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [down,length_cons,length_cons,ih];omega

theorem size_short (t : Nat) : (short t).length = 2*t+1 := by
  have eq := congrArg List.length (padded t)
  rw [length_append,size_down,length_singleton] at eq
  omega

theorem size_up (b t : Nat) : (up b t).length = 2*t := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih => rw [up,length_cons,length_cons,ih];omega

theorem legal_down (hi : 4*t+3 ≤ n) : Legal n (down t) := by
  induction t with
  | zero => simp [down,Legal]
  | succ t ih =>
    have prev := ih (by omega)
    simp only [down,Legal,mem_cons] at *
    intro j h
    rcases h with rfl|rfl|m <;> first | exact prev j m | omega

theorem legal_short (hi : 4*t+7 ≤ n) : Legal n (short t) := by
  have r : Legal n (down (t+1)) := legal_down (by omega)
  rw [← padded] at r
  exact fun _ m => r _ (mem_append_left _ m)

theorem legal_up (lo : 2 ≤ b) (hi : b+2*t ≤ n) : Legal n (up b t) := by
  induction t generalizing b with
  | zero => simp [up,Legal]
  | succ t ih =>
    have prev := ih (b:=b+2) (by omega) (by omega)
    simp only [up,Legal,mem_cons] at *
    intro j h
    rcases h with rfl|rfl|m <;> first | exact prev j m | omega

theorem size_plus (t : Nat) : (plusCuts t).length = 2*half t+1 := by
  simp [plusCuts,highIn,highOut,size_down,size_up,half];omega

theorem size_minus (t : Nat) : (minusCuts t).length = 2*half t+1 := by
  simp [minusCuts,lowIn,lowOut,size_short,size_up,half];omega

theorem legal_plus (t : Nat) : Legal (2*half t) (plusCuts t) := by
  have bounds : half t = 2*t+4 := rfl
  have d : Legal (2*half t) (down (t+1)) := legal_down (by omega)
  have r : Legal (2*half t) (up (half t+2) (t+1)) := legal_up (by omega) (by omega)
  intro k hk
  simp only [plusCuts,highIn,highOut,mem_append,mem_reverse,mem_cons,not_mem_nil,or_false] at hk
  rcases hk with ((e|m)|e)|(e|e|e)|m <;> first | exact d k m | exact r k m | omega

theorem legal_minus (t : Nat) : Legal (2*half t) (minusCuts t) := by
  have bounds : half t = 2*t+4 := rfl
  have d : Legal (2*half t) (short t) := legal_short (by omega)
  have r : Legal (2*half t) (up (half t-1) t) := legal_up (by omega) (by omega)
  intro k hk
  simp only [minusCuts,lowIn,lowOut,mem_append,mem_reverse,mem_cons,not_mem_nil,or_false] at hk
  rcases hk with (((e|e|e|e)|m)|(e|e|e))|e|m <;> first | exact d k m | exact r k m | omega

theorem parity_term (i h t : Nat) :
    (i*h+t)%(2*h) = (i%2*h+t)%(2*h) := by
  have e : i*h+t = (i%2*h+t)+(2*h)*(i/2) := by
    calc
      _ = (i%2+2*(i/2))*h+t := congrArg (fun x => x*h+t) (Nat.mod_add_div i 2).symm
      _ = _ := by
        rw [Nat.add_mul,Nat.mul_assoc 2 (i/2),Nat.mul_comm (i/2) h,← Nat.mul_assoc 2 h]
        omega
  rw [e,Nat.add_mul_mod_self_left]

theorem high_index (lt : i < 2*h) :
    (i*(h+1))%(2*h) = high h i := by
  rw [Nat.mul_add,Nat.mul_one,parity_term,high]
  split
  · rename_i e; rw [e,Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt lt]
  · rename_i e; rw [show i%2=1 by omega,Nat.one_mul]
    split
    · rw [Nat.mod_eq_of_lt (by omega)];omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega

theorem low_index (he : h%2 = 0) (lt : i < 2*h) :
    (i*(h-1))%(2*h) = low h i := by
  have eq : i*(h-1)+2*h = i*h+(2*h-i) := by
    have e : i*(h-1)+i=i*h := by rw [← Nat.mul_succ, show (h-1).succ=h by omega]
    omega
  rw [← Nat.add_mod_right (i*(h-1)) (2*h),eq,parity_term,low]
  split
  · rename_i e; rw [e,Nat.zero_mul,Nat.zero_add]
    split
    · subst i;simp
    · rw [Nat.mod_eq_of_lt (by omega)]
  · rename_i e; rw [show i%2=1 by omega,Nat.one_mul]
    split
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
    · have ne : i ≠ h := by omega
      rw [Nat.mod_eq_of_lt (by omega)];omega

def stride (n d : Nat) : Row := (range n).map fun i => (i*d)%n

theorem stride_plus (t : Nat) :
    stride (2*half t) (half t+1) = (range (2*half t)).map (high (half t)) := by
  apply map_congr_left
  intro i hi
  exact high_index (mem_range.mp hi)

theorem stride_minus (t : Nat) :
    stride (2*half t) (half t-1) = (range (2*half t)).map (low (half t)) := by
  apply map_congr_left
  intro i hi
  exact low_index (by unfold half;omega) (mem_range.mp hi)

def Optimal (p ks : Row) (n : Nat) : Prop :=
  p.Perm (range n) ∧ Legal n ks ∧ play p ks = range n ∧ ks.length = n+1 ∧
  ∀ cs, Legal n cs → play p cs = range n → ks.length ≤ cs.length

set_option maxHeartbeats 2000000

theorem plus_optimal (t : Nat) :
    Optimal (stride (2*half t) (half t+1)) (plusCuts t) (2*half t) := by
  rw [stride_plus]
  have ok := legal_plus t
  have act := reaches (high (half t)) ok (plus_at t)
  have pm := (playPerm ((range (2*half t)).map (high (half t))) (plusCuts t)).symm
  rw [act] at pm
  refine ⟨pm,ok,act,size_plus t,?_⟩
  intro cs good sorted
  rw [size_plus]
  refine tight _ (by omega) (by unfold half;omega) ?_ ?_ ?_ good sorted
  · intro j lt
    unfold high half;repeat' split
    all_goals omega
  · intro j lt
    unfold half at *
    simp only [edge,high]
    repeat' split
    all_goals omega
  · unfold high half edge;repeat' split
    all_goals omega

theorem minus_optimal (t : Nat) :
    Optimal (stride (2*half t) (half t-1)) (minusCuts t) (2*half t) := by
  rw [stride_minus]
  have ok := legal_minus t
  have act := reaches (low (half t)) ok (minus_at t)
  have pm := (playPerm ((range (2*half t)).map (low (half t))) (minusCuts t)).symm
  rw [act] at pm
  refine ⟨pm,ok,act,size_minus t,?_⟩
  intro cs good sorted
  rw [size_minus]
  refine tight _ (by omega) (by unfold half;omega) ?_ ?_ ?_ good sorted
  · intro j lt
    unfold half at *
    unfold low;repeat' split
    all_goals omega
  · intro j lt
    unfold half at *
    simp only [edge,low]
    repeat' split
    all_goals omega
  · unfold low half edge;repeat' split
    all_goals omega

example : Optimal (stride 200 99) (minusCuts 48) 200 := minus_optimal 48
example : Optimal (stride 200 101) (plusCuts 48) 200 := plus_optimal 48
#print axioms plus_optimal
#print axioms minus_optimal

end Pancakes.Direct.Stride
