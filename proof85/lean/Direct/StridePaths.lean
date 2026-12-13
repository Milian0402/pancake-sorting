import Direct.Stride

namespace Pancakes.Direct.Stride
open List
variable {n h i x t k b : Nat} {ks cs p q : Row}

/-- The two strides are h + 1 and h - 1 on 2h pancakes, h = 2t + 4. -/
def half (t : Nat) := 2*t+4

def high (h i : Nat) :=
  if i%2 = 0 then i else if i < h then i+h else i-h

def low (h i : Nat) :=
  if i%2 = 0 then (if i=0 then 0 else 2*h-i)
  else if i < h then h-i else 3*h-i

def highIn (t : Nat) := [half t+1] ++ down (t+1) ++ [2]
def highOut (t : Nat) := [2,half t+2,half t-1] ++ up (half t+2) (t+1)
def lowIn (t : Nat) := [half t-1,2*half t-1,half t-1,2*half t-2] ++
    up (half t-1) t ++ [2*half t-3,2*half t,2]
def lowOut (t : Nat) := [half t-1] ++ short t

def plusCuts (t : Nat) := highIn t ++ (highOut t).reverse
def minusCuts (t : Nat) := lowIn t ++ (lowOut t).reverse

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem turn_cases (k i : Nat) :
    (i < k ∧ turnAt k i + i + 1 = k) ∨ (k ≤ i ∧ turnAt k i = i) := by
  unfold turnAt;split <;> omega

theorem down_cases (t i : Nat) :
    (i < 2*t ∧ desc t i + 4*(i/2)+i%2 = 4*t+2) ∨
    (2*t ≤ i ∧ i ≤ 2*t+4 ∧ desc t i + 2*t = i) ∨
    (2*t+4 < i ∧ desc t i + 2*((4*t+4-i)/2) = i) := by
  unfold desc;repeat' split
  all_goals omega

theorem up_cases (b t i : Nat) (h : 2*t ≤ b) :
    (i < 2*t ∧ rise b t i + 2*t+i%2 = b+3+4*(i/2)) ∨
    (2*t ≤ i ∧ i < b ∧ rise b t i + 2*t = i) ∨
    (b ≤ i ∧ i < b+2*t ∧ rise b t i + 2*t = i+2*((i-b)/2)) ∨
    (b+2*t ≤ i ∧ rise b t i = i) := by
  unfold rise; repeat' split
  all_goals omega

theorem high_meet (t i : Nat) (lt : i < 2 * half t) :
    follow (highIn t) i = follow (highOut t) (high (half t) i) := by
  simp only [highIn,highOut,follow_append,follow,down_at]
  rw [up_at _ _ _ (by unfold half;omega)]
  unfold half at *
  have hl : (i%2=0 ∧ high (2*t+4) i = i) ∨
      (i%2=1 ∧ i < 2*t+4 ∧ high (2*t+4) i = i+2*t+4) ∨
      (i%2=1 ∧ 2*t+4 ≤ i ∧ high (2*t+4) i + 2*t+4 = i) := by
    unfold high;repeat' split
    all_goals omega
  have a := turn_cases (2*t+4+1) i
  have b := down_cases (t+1) (turnAt (2*t+4+1) i)
  have c := turn_cases 2 (desc (t+1) (turnAt (2*t+4+1) i))
  have d := turn_cases 2 (high (2*t+4) i)
  have e := turn_cases (2*t+4+2) (turnAt 2 (high (2*t+4) i))
  have f := turn_cases (2*t+4-1) (turnAt (2*t+4+2) (turnAt 2 (high (2*t+4) i)))
  have g := up_cases (2*t+4+2) (t+1)
    (turnAt (2*t+4-1) (turnAt (2*t+4+2) (turnAt 2 (high (2*t+4) i)))) (by omega)
  omega

theorem plus_at (t i : Nat) (lt : i < 2 * half t) :
    follow (plusCuts t) i = high (half t) i := by
  rw [plusCuts,follow_append,high_meet t i lt,there_back]

theorem low_cases (h i : Nat) :
    (i%2=0 ∧ i=0 ∧ low h i = 0) ∨ (i%2=0 ∧ 0 < i ∧ low h i = 2*h-i) ∨
    (i%2=1 ∧ i<h ∧ low h i + i = h) ∨ (i%2=1 ∧ h ≤ i ∧ low h i = 3*h-i) := by
  unfold low
  repeat' split
  all_goals omega

set_option maxHeartbeats 13000000 in
theorem low_meet (t i : Nat) (lt : i < 2 * half t) :
    follow (lowIn t) i = follow (lowOut t) (low (half t) i) := by
  simp only [lowIn,lowOut,follow_append,follow,short_at]
  rw [up_at _ _ _ (by unfold half;omega)]
  have he : half t = 2*t+4 := rfl
  let h := half t
  let x := turnAt (h-1) i
  let y := turnAt (2*h-1) x
  let z := turnAt (h-1) y
  let v := turnAt (2*h-2) z
  let u := rise (h-1) t v
  let m := turnAt (2*h-3) u
  let j := turnAt (2*h) m
  let r := turnAt (h-1) (low h i)
  have a := turn_cases (h-1) i
  have b := turn_cases (2*h-1) x
  have c := turn_cases (h-1) y
  have d := turn_cases (2*h-2) z
  have e := up_cases (h-1) t v (by unfold h half;omega)
  have f := turn_cases (2*h-3) u
  have g := turn_cases (2*h) m
  have l := turn_cases 2 j
  have s := low_cases h i
  have u' := turn_cases (h-1) (low h i)
  have w := down_cases (t+1) r
  have q := turn_cases 5 (desc (t+1) r)
  dsimp only [r,j,m,u,v,z,y,x,h] at *
  omega

theorem minus_at (t i : Nat) (lt : i < 2 * half t) :
    follow (minusCuts t) i = low (half t) i := by
  rw [minusCuts,follow_append,low_meet t i lt,there_back]

end Pancakes.Direct.Stride
