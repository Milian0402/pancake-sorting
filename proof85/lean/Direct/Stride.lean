import Direct.Script

/-! Explicit optimal sorts for the two permutations with strides n/2 ± 1,
for n a multiple of four at least eight. Track positions through each cut. -/
namespace Pancakes.Direct.Stride
open List
variable {n h i x t k b : Nat} {ks cs p q : Row}

def turnAt (k x : Nat) := if x < k then k-1-x else x

def follow : Row → Nat → Nat
 | [], i => i
 | k::ks, i => follow ks (turnAt k i)

@[simp] theorem turnAt_twice (k x : Nat) : turnAt k (turnAt k x) = x := by
  unfold turnAt
  repeat' split
  all_goals omega

theorem follow_append (p q : Row) (i : Nat) :
    follow (p++q) i = follow q (follow p i) := by
  induction p generalizing i <;> simp_all [follow]

@[simp] theorem there_back (ks : Row) (i : Nat) : follow ks.reverse (follow ks i) = i := by
  induction ks generalizing i <;> simp_all [follow_append,follow]

def down : Nat → Row
  | 0 => []
  | t+1 => (4*t+7)::(4*t+5)::down t

def short : Nat → Row
  | 0 => [7]
  | t+1 => (4*t+11)::(4*t+9)::short t

theorem padded (t : Nat) : short t ++ [5] = down (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [short,cons_append,cons_append,ih]
    conv => rhs; rw [down]
    simp [Nat.mul_add,Nat.add_assoc]

def up : Nat → Nat → Row
  | _, 0 => []
  | b, t+1 => (b+2)::b::up (b+2) t

def desc (t i : Nat) :=
  if i < 2*t then 4*t+2-4*(i/2)-i%2
  else if i ≤ 2*t+4 then i-2*t
  else i-2*((4*t+4-i)/2)

def rise (b t i : Nat) :=
  if i < 2*t then b+3-2*t+4*(i/2)-i%2
  else if i < b then i-2*t
  else if i < b+2*t then i-2*t+2*((i-b)/2)
  else i

set_option maxHeartbeats 2000000

theorem down_at (t i : Nat) : follow (down t) i = desc t i := by
  induction t generalizing i with
  | zero => simp [down,follow,desc];omega
  | succ t ih =>
    rw [down,follow,follow,ih]
    simp only [desc,turnAt]
    repeat' split
    all_goals omega

theorem short_at (t i : Nat) : follow (short t) i = turnAt 5 (desc (t+1) i) := by
  rw [← down_at,← padded,follow_append,follow,follow,turnAt_twice]

theorem up_at (b t i : Nat) (h : 2*t ≤ b) : follow (up b t) i = rise b t i := by
  induction t generalizing b i with
  | zero => simp [up,follow,rise];omega
  | succ t ih =>
    rw [up,follow,follow,ih _ _ (by omega)]
    simp only [rise,turnAt]
    repeat' split
    all_goals omega

end Pancakes.Direct.Stride
