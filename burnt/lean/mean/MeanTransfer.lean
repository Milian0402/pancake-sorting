import mean.MeanConcentration

/-!
From a subset of cheaply sortable signed permutations to the uniform mean.
All probabilities are expressed as counts with the denominators cleared.
-/
namespace BurntMean.Tilts

variable {b c a n r m k x y d t : Nat}

private theorem geometric (b c m : Nat) :
    b*(b+c)^m ≤ b*b^m + m*c*(b+c)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step := Nat.mul_le_mul_right b ih
    rw [Nat.pow_succ (b+c),Nat.pow_succ b]
    grind

theorem half (hb : 0 < b) (h : 2*m*c ≤ b) : (b+c)^m ≤ 2*b^m := by
  have g := Nat.mul_le_mul_left 2 (geometric b c m)
  have f := Nat.mul_le_mul_right ((b+c)^m) h
  apply Nat.le_of_mul_le_mul_left _ hb
  grind

theorem groups (hb : 0 < b) (h : 2*m*c ≤ b) (hn : n ≤ m*r) :
    (b+c)^n ≤ 2^r * b^n := by
  have p := Nat.pow_le_pow_left (half hb h) r
  rw [← Nat.pow_mul,Nat.mul_pow,← Nat.pow_mul] at p
  obtain ⟨e,eq⟩ := Nat.exists_eq_add_of_le hn
  rw [eq,Nat.pow_add,Nat.pow_add] at p
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := e) hb)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right b c) e)) p

theorem linear (k a : Nat) : (k+a)*k^a ≤ k*(k+1)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have := Nat.mul_le_mul_right (k+1) ih
    rw [Nat.pow_succ k,Nat.pow_succ (k+1)]
    grind

theorem twice (hk : 0 < k) : 2*k^k ≤ (k+1)^k := by
  apply Nat.le_of_mul_le_mul_left _ hk
  have := linear k k
  grind

private theorem excess (hk : 0 < k) (p : k*m+a ≤ x) :
    2^m*a*k^x ≤ k*(k+1)^x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le p
  have grow := Nat.pow_le_pow_left (twice hk) m
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at grow
  have lin := Nat.le_trans (Nat.mul_le_mul_right (k^a) (Nat.le_add_left a k)) (linear k a)
  have := Nat.mul_le_mul (Nat.mul_le_mul grow lin) (Nat.pow_le_pow_left (Nat.le_succ k) i)
  simp only [Nat.pow_add]
  grind

theorem point (hk : 0 < k) (hx : x ≤ d) (hy : y ≤ t) (m : Nat) :
    2^m * unit k d * (x-(t+k*m)) ≤ k * (weight k d x * back k d y) := by
  by_cases e : t+k*m < x
  · have eq : k^(x-y) * (weight k d x * back k d y) = (k+1)^(x-y) * unit k d := by
      rw [← product (show y ≤ d by omega)]
      unfold weight
      rw [show (k+1)^x = (k+1)^(x-y)*(k+1)^y by rw [← Nat.pow_add]; congr 1; omega,
        show d-y = x-y+(d-x) by omega,Nat.pow_add k]
      ac_rfl
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := x-y) hk)
    have h := Nat.mul_le_mul_right (unit k d)
      (excess (a := x-(t+k*m)) (m := m) (x := x-y) hk (by omega))
    rw [← Nat.mul_assoc (k^(x-y)) k,Nat.mul_comm (k^(x-y)) k,Nat.mul_assoc k,eq]
    grind
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt e)]

variable {ws us : List Word} {f : Word → Nat}

theorem lower (hk : 0 < k) (mx : ∀ x ∈ ws, f x ≤ d)
    (nd : us.Nodup) (sub : us ⊆ ws) (price : ∀ u ∈ us, f u ≤ t) (m : Nat) :
    us.length * (2^m * unit k d * mass ws (fun u => f u - (t+k*m))) ≤
      k * moment k d ws f := by
  have one (u) (mu : u ∈ us) :
      2^m * unit k d * mass ws (fun w => f w - (t+k*m)) ≤
        k * (mass ws (fun w => weight k d (f w)) * back k d (f u)) := by
    have h := mono fun w mw => point hk (mx w mw) (price u mu) m
    rw [mul,mul,mul'] at h
    exact h
  have all := mono one
  rw [const,mul,mul] at all
  exact Nat.le_trans all (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (BurntMean.mass_subset nd sub _)))

private theorem size (n : Nat) : ∀ x ∈ sample n, distance x ≤ 3*n := by
  intro x hx
  obtain ⟨m,le,path⟩ := BurntLimit.sufficient_three n x (mem_sample.mp hx)
  exact Nat.le_trans ((distance_spec hx).2 m path) le

theorem upper (hk : 0 < k) (hm : 2*m*fee ≤ k^2) (hn : n ≤ m*r) :
    moment k (3*n) (sample n) distance ≤
      unit k (3*n) * 2^r * (sample n).length^2 := by
  have p := physical_moment n hk
  have q := groups (Nat.pow_pos hk) hm hn
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := n) (Nat.pow_pos (n := 2) hk))
  apply Nat.le_trans p
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ q))
  exact Nat.le_of_eq (by ac_rfl)

/-- A family with at least 2^n n! / 2^b distinct cheap outputs suffices.
The final two terms, k*b and k*(r+1), pay respectively for the size
of the family and the concentration estimate. -/
theorem transfer (hk : 0 < k) (hm : 2*m*fee ≤ k^2) (hn : n ≤ m*r)
    (nd : us.Nodup) (sub : us ⊆ sample n) (price : ∀ u ∈ us, distance u ≤ t)
    (many : (sample n).length ≤ us.length * 2^b) :
    mass (sample n) distance ≤ (sample n).length * (t+k*(b+r+1)) := by
  let ws := sample n
  let excess := fun u => distance u - (t+k*(b+r))
  let C := ws.length * (unit k (3*n) * 2^r)
  have pay : mass ws excess ≤ ws.length*k := by
    have pos : 0 < C := Nat.mul_pos (show 0 < ws.length by
      rw [show ws = sample n from rfl, sample_length]
      exact Nat.mul_pos (Nat.pow_pos (by decide)) (fac_pos n))
      (Nat.mul_pos (base hk _) (Nat.pow_pos (by decide)))
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ us.length * (2^(b+r) * unit k (3*n) * mass ws excess) := by
        unfold C
        rw [Nat.pow_add]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ many))
          (Nat.le_of_eq (by ac_rfl))
      _ ≤ k * moment k (3*n) ws distance :=
        lower hk (size n) nd sub price (b+r)
      _ ≤ k * (unit k (3*n) * 2^r * ws.length^2) :=
        Nat.mul_le_mul_left _ (upper hk hm hn)
      _ = C*(ws.length*k) := by unfold C; rw [Nat.pow_two]; ac_rfl
  have bd := mono (xs := ws) (f := distance) (g := fun w => (t+k*(b+r)) + excess w)
    (by intro w _; dsimp only [excess]; omega)
  rw [add,const] at bd
  rw [Nat.mul_succ k,← Nat.add_assoc t,Nat.mul_add (sample n).length]
  exact Nat.le_trans bd (Nat.add_le_add_left pay _)

variable {w : Nat}

/-- Choose the exponential parameter k proportional to w. -/
theorem finite (hw : 0 < w) (nd : us.Nodup) (sub : us ⊆ sample n)
    (price : ∀ u ∈ us, distance u ≤ t)
    (many : (sample n).length ≤ us.length * 2^b) :
    let k := 2*fee*w
    total n ≤ (sample n).length * (t + k*(b+(n/(k*w)+1)+1)) := by
  let k := 2*fee*w
  have hk : 0 < k := Nat.mul_pos (by decide : 0 < 2*fee) hw
  have hm : 2*(k*w)*fee ≤ k^2 := by
    rw [Nat.pow_two]
    unfold k
    exact Nat.le_of_eq (by ac_rfl)
  have len : n ≤ k*w*(n/(k*w)+1) := Nat.le_of_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos hk hw))
  exact transfer hk hm len nd sub price many

/-- The fixed coefficient multiplying r² log² n in the deficit test. -/
def penalty := 32*fee

private theorem pay {l q : Nat} (high : (4*r*l)*k*(b+2) ≤ n) (low : k*(4*r*l)*q ≤ n) :
    2*r*l * (k*(b+(q+1)+1)) ≤ n := by grind

private theorem slack
    (loss : penalty*r^2*n.log2^2*(b+2) ≤ n) :
    let w := 4*r*n.log2
    let k := 2*fee*w
    2*r*n.log2 * (k*(b+(n/(k*w)+1)+1)) ≤ n := by
  let w := 4*r*n.log2
  let k := 2*fee*w
  have high : w*k*(b+2) ≤ n := by
    apply Nat.le_trans _ loss
    unfold k w penalty
    exact Nat.le_of_eq (by simp only [Nat.pow_two]; grind)
  have low := Nat.mul_div_le n (k*w)
  exact pay high low

private theorem close {l e : Nat}
    (price : 2*r*l*t ≤ 2*r*l*n+(2*r+1)*n) (s : 2*r*l*e ≤ n) :
    r*l*(t+e) ≤ r*l*n+(r+1)*n := by grind

theorem estimate (hr : 0 < r) (hn : 2 ≤ n)
    (nd : us.Nodup) (sub : us ⊆ sample n) (cost : ∀ u ∈ us, distance u ≤ t)
    (many : (sample n).length ≤ us.length * 2^b)
    (price : 2*r*n.log2*t ≤ 2*r*n.log2*n+(2*r+1)*n)
    (loss : penalty*r^2*n.log2^2*(b+2) ≤ n) :
    r*n.log2*total n ≤ 2^n * fac n * (r*n.log2*n + (r+1)*n) := by
  have ln : 0 < n.log2 := (Nat.le_log2 (by omega)).mpr hn
  have hw : 0 < 4*r*n.log2 := Nat.mul_pos (by omega) ln
  have p := finite hw nd sub cost many
  apply Nat.le_trans (Nat.mul_le_mul_left _ p)
  rw [Nat.mul_left_comm, sample_length]
  apply Nat.mul_le_mul_left
  exact close price (slack loss)

/-- A support bound for directly sortable signed stacks. No particular
reverse experiment is built into this condition. -/
def Coverage : Prop :=
  ∀ r : Nat, 0 < r → ∃ N : Nat, ∀ n ≥ N, ∃ (us : List (List Int)) (b t : Nat),
    us.Nodup ∧ us ⊆ sample n ∧ (∀ x ∈ us, distance x ≤ t) ∧
    (sample n).length ≤ us.length * 2^b ∧
    2*r*n.log2*t ≤ 2*r*n.log2*n+(2*r+1)*n ∧
    penalty*r^2*n.log2^2*(b+2) ≤ n

/-- Conditional upper bound with every reciprocal slack at the n/log₂ n scale. -/
theorem upper_of_coverage (cover : Coverage) :
    ∀ r : Nat, 0 < r → ∃ N : Nat, ∀ n ≥ N,
      r*n.log2*total n ≤ 2^n * fac n * (r*n.log2*n+(r+1)*n) := by
  intro r hr
  obtain ⟨N,h⟩ := cover r hr
  refine ⟨max 2 N,?_⟩
  intro n hn
  obtain ⟨two,large⟩ := Nat.max_le.mp hn
  obtain ⟨us,b,t,nd,sub,cost,many,price,loss⟩ := h n large
  exact estimate hr two nd sub cost many price loss

end BurntMean.Tilts

