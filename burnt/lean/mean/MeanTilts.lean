import Std

/-!
A finite concentration argument with integer weights. At each choice
we couple equal-index continuations in different branches. Summing
both ordered cross products cancels the first-order error.
-/
namespace BurntMean.Tilts

variable {α β : Type} {k d x y z n : Nat}

def mass (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem mono {xs : List α} {f g : α → Nat} (h : ∀ i ∈ xs, f i ≤ g i) :
    mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    exact Nat.add_le_add (h i (.head _)) (ih fun j m => h j (.tail _ m))

theorem const (xs : List α) (a : Nat) : mass xs (fun _ => a) = xs.length * a := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih =>
    change a + mass xs (fun _ => a) = _
    rw [ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem mul (xs : List α) (a : Nat) (f : α → Nat) :
    mass xs (fun i => a*f i) = a*mass xs f := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih =>
    change a*f i + mass xs (fun i => a*f i) = a*(f i+mass xs f)
    rw [ih,Nat.mul_add]

theorem mul' (xs : List α) (a : Nat) (f : α → Nat) :
    mass xs (fun i => f i*a) = mass xs f*a := by
  simpa only [Nat.mul_comm a] using mul xs a f

theorem add (xs : List α) (f g : α → Nat) :
    mass xs (fun i => f i + g i) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change f i + g i + mass xs (fun i => f i + g i) = (f i+mass xs f)+(g i+mass xs g)
    rw [ih]
    ac_rfl

theorem branches (xs : List α) (f : α → List β) (g : β → Nat) :
    mass (xs.flatMap f) g = mass xs (fun i => mass (f i) g) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [mass,List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,
      List.sum_cons,Nat.add_right_inj] at *
    exact ih

theorem rising (hk : 0 < k) (d : Nat) : k * (k+1)^d ≤ (k+2^d) * k^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have b := Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) d
    rw [Nat.mul_pow] at b
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
    have h := Nat.mul_le_mul_right k (Nat.add_le_add ih b)
    grind

def weight (k d x : Nat) := (k+1)^x * k^(d-x)
def back (k d x : Nat) := weight k d (d-x)
def unit (k d : Nat) := ((k+1)*k)^d

theorem base (hk : 0 < k) (d : Nat) : 0 < unit k d :=
  Nat.pow_pos (Nat.mul_pos (Nat.succ_pos _) hk)

theorem product (h : x ≤ d) (k : Nat) :
    weight k d x * back k d x = unit k d := by
  unfold back weight unit
  rw [Nat.sub_sub_self h,Nat.mul_pow,show (k+1)^d = (k+1)^x * (k+1)^(d-x) by
    rw [← Nat.pow_add,Nat.add_sub_of_le h],show k^d = k^x * k^(d-x) by
    rw [← Nat.pow_add,Nat.add_sub_of_le h]]
  ac_rfl

theorem compare (hk : 0 < k) (hx : x ≤ d) (hy : y ≤ d) (e : x ≤ y+z) :
    k * weight k d x ≤ (k+2^z) * weight k d y := by
  by_cases h : x ≤ y
  · have eq : d-x = (y-x)+(d-y) := by omega
    unfold weight
    have le := Nat.pow_le_pow_left (Nat.le_succ k) (y-x)
    rw [eq,Nat.pow_add,show (k+1)^y = (k+1)^x*(k+1)^(y-x) by
      rw [← Nat.pow_add,Nat.add_sub_of_le h]]
    exact Nat.mul_le_mul (Nat.le_add_right _ _)
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le))
  · have le := Nat.le_trans (rising hk (x-y))
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show x-y ≤ z by omega)) _))
    have mult := Nat.mul_le_mul_left ((k+1)^y * k^(d-x)) le
    unfold weight
    rw [show (k+1)^x = (k+1)^y * (k+1)^(x-y) by rw [← Nat.pow_add]; congr 1; omega,
      show d-y = x-y+(d-x) by omega,Nat.pow_add]
    grind


private theorem cross_one {a b c e r : Nat} (h : c ≤ a)
    (u : k*a ≤ (k+r)*c) (v : k*e ≤ (k+r)*b) :
    k^2*(a*e+c*b) ≤ (k^2+r^2)*(a*b+c*e) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  by_cases t : b ≤ e
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [Nat.mul_add,Nat.add_mul] at u v
    have := Nat.mul_le_mul (Nat.le_of_add_le_add_left u) (Nat.le_of_add_le_add_left v)
    grind
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge t)
    grind

theorem cross {a b c e r : Nat} (u : k*a ≤ (k+r)*c) (v : k*e ≤ (k+r)*b)
    (u' : k*c ≤ (k+r)*a) (v' : k*b ≤ (k+r)*e) :
    k^2*(a*e+c*b) ≤ (k^2+r^2)*(a*b+c*e) := by
  rcases Nat.le_total c a with h|h
  · exact cross_one h u v
  · rw [Nat.add_comm (a*e),Nat.add_comm (a*b)]
    exact cross_one h u' v'

theorem average {r : Nat} (xs : List α) (f g : α → Nat)
    (F : ∀ i ∈ xs, ∀ j ∈ xs, k*f i ≤ (k+r)*f j)
    (G : ∀ i ∈ xs, ∀ j ∈ xs, k*g i ≤ (k+r)*g j) :
    k^2 * (mass xs f * mass xs g) ≤
      (k^2+r^2) * (xs.length * mass xs (fun i => f i*g i)) := by
  have pair (i) (mi : i ∈ xs) :
      k^2 * (f i * mass xs g + mass xs f * g i) ≤
        (k^2+r^2) * (xs.length * (f i*g i) + mass xs (fun j => f j*g j)) := by
    have h := mono fun j mj => cross (F i mi j mj) (G j mj i mi) (F j mj i mi) (G i mi j mj)
    rw [mul,add,mul,mul',mul,add,const] at h
    exact h
  have h := mono pair
  rw [mul,add,mul',mul,mul,add,mul,const,Nat.mul_add,Nat.mul_add (k^2+r^2)] at h
  omega


/-- Multiplication of the two exponential moments over a branching
experiment with equal child sizes. -/
theorem merge {r M K U : Nat} (xs : List α) (f g : α → Nat)
    (F : ∀ i ∈ xs, ∀ j ∈ xs, k*f i ≤ (k+r)*f j)
    (G : ∀ i ∈ xs, ∀ j ∈ xs, k*g i ≤ (k+r)*g j)
    (children : ∀ i ∈ xs, K*(f i*g i) ≤ U*M^2) :
    (K*k^2)*(mass xs f * mass xs g) ≤ (U*(k^2+r^2))*(xs.length*M)^2 := by
  have bound := mono (g := fun _ => U*M^2) children
  rw [mul,const] at bound
  calc
    _ = K*(k^2*(mass xs f * mass xs g)) := Nat.mul_assoc ..
    _ ≤ K*((k^2+r^2)*(xs.length*mass xs (fun i => f i*g i))) :=
      Nat.mul_le_mul_left _ (average xs f g F G)
    _ = ((k^2+r^2)*xs.length)*(K*mass xs (fun i => f i*g i)) := by ac_rfl
    _ ≤ ((k^2+r^2)*xs.length)*(xs.length*(U*M^2)) := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [Nat.mul_pow,Nat.pow_two xs.length]; ac_rfl



end BurntMean.Tilts
