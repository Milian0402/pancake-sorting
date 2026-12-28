import Std

/-!
Finite averaging for the two clocks in the signed construction.

The sample space is a nonempty list of equally weighted outcomes. Repeated
entries allow rational probabilities. A cell is a list of signed functions,
one per incidence. Both coordinates are included as separate cells.

We count the pairs of contributions with nonzero covariance. We do not
assume that every pair is independent or that discrepancy is small on
every trial. Locality and the sum of absolute biases must be established
by the particular construction.
-/

namespace BurntLimit
variable {α : Type}

def total (xs : List α) (f : α → Int) : Int := (xs.map f).sum

def signal (cell : List (α → Int)) (x : α) : Int :=
  total cell fun f => f x

def delta (cells : List (List (α → Int))) (x : α) : Nat :=
  (cells.map fun c => (signal c x).natAbs).sum

def bias (xs : List α) (cells : List (List (α → Int))) : Nat :=
  (cells.map fun c => (total xs (signal c)).natAbs).sum

/-- Covariance multiplied by the square of the sample size. -/
def cov (xs : List α) (f g : α → Int) : Int :=
  (xs.length : Int) * total xs (fun x => f x * g x) - total xs f * total xs g

/-- Each contribution is signed or zero. At most D partners per
contribution, including itself, can have nonzero covariance with it. -/
def LocalCell (xs : List α) (D : Nat) (cell : List (α → Int)) : Prop :=
  (∀ f ∈ cell, ∀ x ∈ xs, (f x).natAbs ≤ 1) ∧
  (∀ f ∈ cell, cell.countP (fun g => decide (cov xs f g ≠ 0)) ≤ D)

theorem total_cons (x : α) (xs : List α) (f : α → Int) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem total_const (xs : List α) (b : Int) :
    total xs (fun _ => b) = (xs.length : Int) * b := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total_cons, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

theorem total_add (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons, ih, total_cons, total_cons]; omega

theorem total_sub (xs : List α) (f g : α → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons, ih, total_cons, total_cons]; omega

theorem total_scale (xs : List α) (k : Int) (f : α → Int) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons, ih, total_cons, Int.mul_add]

theorem total_mono (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [total_cons, total_cons]
    exact Int.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem unit_total (xs : List α) (f : α → Int)
    (h : ∀ x ∈ xs, (f x).natAbs ≤ 1) : (total xs f).natAbs ≤ xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    rw [total_cons, List.length_cons]
    omega

private theorem cov_le (xs : List α) (f g : α → Int)
    (hf : ∀ x ∈ xs, (f x).natAbs ≤ 1) (hg : ∀ x ∈ xs, (g x).natAbs ≤ 1) :
    cov xs f g ≤ ((2 * xs.length * xs.length : Nat) : Int) := by
  have prod : ∀ x ∈ xs, (f x * g x).natAbs ≤ 1 := by
    intro x hx
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hf x hx) (hg x hx)
  have h₁ := unit_total xs (fun x => f x * g x) prod
  have h₂ : (total xs f * total xs g).natAbs ≤ xs.length * xs.length := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (unit_total xs f hf) (unit_total xs g hg)
  have h₃ : ((xs.length : Int) * total xs (fun x => f x * g x)).natAbs ≤
      xs.length * xs.length := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ h₁
  unfold cov
  rw [Nat.mul_assoc]
  omega

private theorem signal_cons (f : α → Int) (fs : List (α → Int)) :
    signal (f :: fs) = fun x => f x + signal fs x := by
  funext x
  exact total_cons _ _ _

private theorem cov_add (xs : List α) (f g h : α → Int) :
    cov xs (fun x => f x + g x) h = cov xs f h + cov xs g h := by
  unfold cov
  simp only [Int.add_mul, total_add, Int.mul_add]
  omega

private theorem cov_comm (xs : List α) (f g : α → Int) :
    cov xs f g = cov xs g f := by
  unfold cov
  rw [Int.mul_comm (total xs f)]
  simp only [Int.mul_comm (f _) (g _)]

private theorem cov_nil (xs : List α) (f : α → Int) :
    cov xs (signal []) f = 0 := by
  have empty : signal ([] : List (α → Int)) = fun _ => 0 := by
    funext x
    simp [signal, total]
  rw [empty, cov]
  simp [total_const]

private theorem column_bound (xs : List α) (f : α → Int) (gs : List (α → Int))
    (hf : ∀ x ∈ xs, (f x).natAbs ≤ 1) (hg : ∀ g ∈ gs, ∀ x ∈ xs, (g x).natAbs ≤ 1) :
    cov xs f (signal gs) ≤
      ((2 * xs.length * xs.length * gs.countP (fun g => decide (cov xs f g ≠ 0)) : Nat) : Int) := by
  induction gs with
  | nil => rw [cov_comm, cov_nil]; simp
  | cons g gs ih =>
    have tail := ih (fun z hz => hg z (by simp [hz]))
    have head := cov_le xs f g hf (hg g (by simp))
    rw [signal_cons, cov_comm, cov_add, cov_comm xs g, cov_comm xs (signal gs),
      List.countP_cons, Nat.mul_add]
    by_cases hz : cov xs f g = 0
    · simp [hz] at tail ⊢
      exact tail
    · rw [if_pos (decide_eq_true hz), Nat.mul_one]
      omega

private theorem rows_bound (xs : List α) (fs : List (α → Int)) (g : α → Int)
    (bound : Nat) (h : ∀ f ∈ fs, cov xs f g ≤ (bound : Int)) :
    cov xs (signal fs) g ≤ ((bound * fs.length : Nat) : Int) := by
  induction fs with
  | nil => simp [cov_nil]
  | cons f fs ih =>
    have head := h f (by simp)
    have tail := ih (fun z hz => h z (by simp [hz]))
    rw [signal_cons, cov_add, List.length_cons, Nat.mul_succ]
    omega

/-- Only the ordered pairs counted by LocalCell contribute to the variance. -/
theorem variance_bound (xs : List α) (D : Nat) (cell : List (α → Int))
    (hl : LocalCell xs D cell) :
    cov xs (signal cell) (signal cell) ≤
      ((xs.length * xs.length * (2 * D * cell.length) : Nat) : Int) := by
  have h : ∀ f ∈ cell, cov xs f (signal cell) ≤ ((2 * xs.length * xs.length * D : Nat) : Int) := by
    intro f hf
    have hc := column_bound xs f cell (hl.1 f hf) hl.1
    have count := Nat.mul_le_mul_left (2 * xs.length * xs.length) (hl.2 f hf)
    omega
  have rr := rows_bound xs cell (signal cell) (2 * xs.length * xs.length * D) h
  rw [show xs.length * xs.length * (2 * D * cell.length) =
      2 * xs.length * xs.length * D * cell.length by ac_rfl]
  exact rr

private def centered (xs : List α) (f : α → Int) (x : α) : Int :=
  (xs.length : Int) * f x - total xs f

private def mag (x : Int) : Int := (x.natAbs : Int)

private theorem mag_sq (x : Int) : mag x * mag x = x * x := by
  rw [mag, ← Int.natCast_mul, Int.natAbs_mul_self]

private theorem centered_sq (xs : List α) (f : α → Int) :
    total xs (fun x => centered xs f x * centered xs f x) =
      (xs.length : Int) * cov xs f f := by
  let n : Int := xs.length
  let u := total xs f
  have split : (fun x => centered xs f x * centered xs f x) =
      fun x => (n*n)*(f x*f x) - (2*n*u)*f x + u*u := by
    funext x
    unfold centered
    change (n * f x - u) * (n * f x - u) = _
    grind
  rw [split, total_add, total_sub, total_scale, total_scale, total_const, cov]
  unfold n u
  grind

/-- Finite Cauchy inequality, using the sum of centered squares. -/
private theorem total_sq (xs : List α) (f : α → Int) (pos : xs ≠ []) :
    total xs f * total xs f ≤ (xs.length : Int) * total xs (fun x => f x * f x) := by
  have all := total_mono xs (fun _ => 0)
    (fun x => centered xs f x * centered xs f x) (by
      intro x _
      change 0 ≤ centered xs f x * centered xs f x
      rw [← mag_sq]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  rw [total_const, centered_sq] at all
  have positive : 0 < (xs.length : Int) := by
    have := List.length_pos_iff.mpr pos
    omega
  have v := Int.le_of_mul_le_mul_left all positive
  unfold cov at v
  omega

private theorem unsquare (a b : Int) (h : a * a ≤ b * b) (hb : 0 ≤ b) : a ≤ b := by
  by_cases small : a ≤ b
  · exact small
  have pos : 0 < a := by omega
  have step := Int.mul_lt_mul_of_pos_left (show b < a by omega) pos
  have weak := Int.mul_le_mul_of_nonneg_left (show b ≤ a by omega) hb
  rw [Int.mul_comm a b] at step
  omega

private theorem cell_mean (xs : List α) (f : α → Int) (pos : xs ≠ []) (R : Nat)
    (bound : cov xs f f ≤ ((xs.length * xs.length * (R * R) : Nat) : Int)) :
    total xs (fun x => mag (f x)) ≤ mag (total xs f) + (xs.length : Int) * R := by
  let n : Int := xs.length
  have hn : 0 < n := by
    have := List.length_pos_iff.mpr pos
    unfold n
    omega
  have cauchy := total_sq xs (fun x => mag (centered xs f x)) pos
  simp only [mag_sq, centered_sq] at cauchy
  have bound' : cov xs f f ≤ n * n * (R * (R : Int)) := by
    simp only [Int.natCast_mul] at bound
    exact bound
  have spread : total xs (fun x => mag (centered xs f x)) ≤ n * (n * R) := by
    apply unsquare
    · refine Int.le_trans cauchy ?_
      calc
        n * (n * cov xs f f) ≤ n * (n * (n * n * (R * (R : Int)))) :=
          Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left bound' (by omega)) (by omega)
        _ = n * (n * R) * (n * (n * R)) := by ac_rfl
    · exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have triangle (x : α) : n * mag (f x) ≤ mag (centered xs f x) + mag (total xs f) := by
    have scale : n * mag (f x) = mag (n * f x) := by
      unfold mag n
      rw [Int.natAbs_mul, Int.natCast_mul]
      simp
    rw [scale]
    unfold centered mag n
    omega
  have all := total_mono xs (fun x => n * mag (f x))
    (fun x => mag (centered xs f x) + mag (total xs f)) (fun x _ => triangle x)
  rw [total_scale, total_add, total_const] at all
  apply Int.le_of_mul_le_mul_left _ hn
  rw [Int.mul_add]
  unfold n at *
  omega

/-- Sum of absolute discrepancies over trials is controlled by the absolute
bias and one square-root error R per cell. -/
theorem delta_total (xs : List α) (cells : List (List (α → Int))) (D R : Nat)
    (pos : xs ≠ []) (locality : ∀ c ∈ cells, LocalCell xs D c)
    (size : ∀ c ∈ cells, 2 * D * c.length ≤ R * R) :
    total xs (fun x => (delta cells x : Int)) ≤
      (bias xs cells : Int) + xs.length * ((R : Int) * cells.length) := by
  induction cells with
  | nil => simp [delta, bias, total_const]
  | cons c cells ih =>
    have here := locality c (by simp)
    have hvar := variance_bound xs D c here
    have scale := Nat.mul_le_mul_left (xs.length * xs.length) (size c (by simp))
    have head := cell_mean xs (signal c) pos R (by omega)
    have tail := ih (fun z hz => locality z (by simp [hz])) (fun z hz => size z (by simp [hz]))
    have ds : (fun x => (delta (c :: cells) x : Int)) =
        fun x => mag (signal c x) + (delta cells x : Int) := by
      funext x
      simp [mag, delta]
    have bs : (bias xs (c :: cells) : Int) = mag (total xs (signal c)) + (bias xs cells : Int) := by
      simp [bias, mag]
    rw [ds, total_add, bs, List.length_cons, Int.natCast_succ, Int.mul_add (R : Int),
      Int.mul_one, Int.mul_add]
    omega

theorem exists_le_of_total (xs : List α) (f : α → Int) (T : Int) (pos : xs ≠ [])
    (avg : total xs f ≤ (xs.length : Int) * T) :
    ∃ x ∈ xs, f x ≤ T := by
  apply Classical.byContradiction
  intro bad
  have above := total_mono xs (fun _ => T + 1) f (by
    intro x hx
    change T + 1 ≤ f x
    have no : ¬ f x ≤ T := fun h => bad ⟨x,hx,h⟩
    omega)
  rw [total_const, Int.mul_add, Int.mul_one] at above
  have := List.length_pos_iff.mpr pos
  omega

/-- A common outcome pays both the signed cost and the weighted discrepancy.
The cost may depend on all choices, including the omissions. -/
theorem low_cost_weighted (xs : List α) (cost : α → Int) (cells : List (List (α → Int)))
    (C : Int) (A D R W : Nat) (pos : xs ≠ [])
    (avg : total xs cost ≤ (xs.length : Int) * C)
    (mean : bias xs cells ≤ xs.length * A)
    (locality : ∀ c ∈ cells, LocalCell xs D c)
    (size : ∀ c ∈ cells, 2 * D * c.length ≤ R * R) :
    ∃ x ∈ xs, cost x + (W : Int) * (delta cells x : Int) ≤
      C + (W : Int) * ((A + R * cells.length : Nat) : Int) := by
  have bound := delta_total xs cells D R pos locality size
  have mean' : (bias xs cells : Int) ≤ (xs.length : Int) * A := by
    rw [← Int.natCast_mul]
    omega
  have dis : total xs (fun x => (delta cells x : Int)) ≤
      (xs.length : Int) * ((A + R * cells.length : Nat) : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.mul_add]
    omega
  apply exists_le_of_total xs (fun x => cost x + (W : Int) * (delta cells x : Int)) _ pos
  rw [total_add, total_scale, Int.mul_add (xs.length : Int), Int.mul_left_comm (xs.length : Int) (W : Int)]
  exact Int.add_le_add avg (Int.mul_le_mul_of_nonneg_left dis (Int.natCast_nonneg _))

theorem low_cost (xs : List α) (cost : α → Int) (cells : List (List (α → Int)))
    (C : Int) (A D R : Nat) (pos : xs ≠ [])
    (avg : total xs cost ≤ (xs.length : Int) * C)
    (mean : bias xs cells ≤ xs.length * A)
    (locality : ∀ c ∈ cells, LocalCell xs D c)
    (size : ∀ c ∈ cells, 2 * D * c.length ≤ R * R) :
    ∃ x ∈ xs, cost x + (delta cells x : Int) ≤ C + ((A + R * cells.length : Nat) : Int) := by
  simpa only [Int.natCast_one, Int.one_mul] using
    low_cost_weighted xs cost cells C A D R 1 pos avg mean locality size

/-- Two independent draws from the same finite table, with multiplicity. -/
def trialPairs (xs : List α) : List (α × α) :=
  xs.flatMap fun x => xs.map fun y => (x,y)

/-- A disjoint dependence certificate. On the product table, swapping the
coordinates used by g between two draws should preserve the table and
leave f unchanged on the first draw. The certificate only needs these
consequences, so any measure-preserving recombination suffices. -/
def Swap (xs : List α) (f g : α → Int) : Prop :=
  ∃ σ : α × α → α × α, ((trialPairs xs).map σ).Perm (trialPairs xs) ∧
    ∀ x ∈ xs, ∀ y ∈ xs, f (σ (x,y)).1 = f x ∧ g (σ (x,y)).1 = g y

private theorem total_perm {xs ys : List α} (f : α → Int) (p : xs.Perm ys) :
    total xs f = total ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [total_cons, total_cons, ih]
  | swap _ _ _ => simp only [total_cons]; omega
  | trans _ _ a b => exact a.trans b

private theorem product_total (xs ys : List α) (f : α × α → Int) :
    total (xs.flatMap fun x => ys.map fun y => (x,y)) f =
      total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.flatMap_cons, total_cons, ← ih]
    simp [total, List.map_append, List.sum_append, List.map_map, Function.comp_def]

/-- Disjoint trial coordinates imply zero covariance, without a division. -/
theorem cov_of_swap (xs : List α) (f g : α → Int) (s : Swap xs f g) : cov xs f g = 0 := by
  obtain ⟨σ,perm,mix⟩ := s
  have invariant := total_perm (fun z => f z.1 * g z.1) perm
  have lhs : total ((trialPairs xs).map σ) (fun z => f z.1 * g z.1) =
      total (trialPairs xs) (fun z => f z.1 * g z.2) := by
    unfold total
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
    obtain ⟨hf,hg⟩ := mix x hx y hy
    simp only [Function.comp_apply, hf, hg]
  rw [lhs] at invariant
  unfold trialPairs at invariant
  rw [product_total, product_total] at invariant
  simp only [total_const, total_scale] at invariant
  have product : (fun x => f x * total xs g) = fun x => total xs g * f x := by
    funext x
    exact Int.mul_comm _ _
  rw [product, total_scale, Int.mul_comm (total xs g)] at invariant
  rw [cov, invariant, Int.sub_self]

/-- Only marked overlaps can contribute to the variance. -/
theorem localCell_of_swap (xs : List α) (D : Nat) (cell : List (α → Int))
    (overlap : (α → Int) → (α → Int) → Bool)
    (unit : ∀ f ∈ cell, ∀ x ∈ xs, (f x).natAbs ≤ 1)
    (count : ∀ f ∈ cell, cell.countP (overlap f) ≤ D)
    (swap : ∀ f ∈ cell, ∀ g ∈ cell, overlap f g = false → Swap xs f g) :
    LocalCell xs D cell := by
  refine ⟨unit, ?_⟩
  intro f hf
  apply Nat.le_trans _ (count f hf)
  apply List.countP_mono_left
  intro g hg h
  by_cases pair : overlap f g = false
  · have zero := cov_of_swap xs f g (swap f hf g hg pair)
    simp [zero] at h
  · cases he : overlap f g <;> simp_all

/-- The threshold depends on the accuracy h, the number of cells M and
the dependency bound D. It is independent of the number of trials. -/
def fluctuationThreshold (h M D : Nat) : Nat :=
  (8 * D + 2) * (h * (M+1)) * (h * (M+1))

/-- Each cell has at most two contributions per letter. At a fixed h,
the total fluctuation allowance is at most n/h for all large enough n. -/
theorem chooseRadius (cells : List (List (α → Int))) (n h M D : Nat)
    (pos : 1 ≤ h) (enough : fluctuationThreshold h M D ≤ n)
    (width : cells.length ≤ M) (lengths : ∀ c ∈ cells, c.length ≤ 2*n) :
    ∃ R : Nat, (∀ c ∈ cells, 2 * D * c.length ≤ R * R) ∧ h * (R * cells.length) ≤ n := by
  let k := h * (M+1)
  let R := n / k
  have hk : 0 < k := Nat.mul_pos pos (by omega)
  have lower : (8 * D + 2) * k ≤ R := (Nat.le_div_iff_mul_le hk).mpr enough
  have far : 8 * D * k ≤ R := Nat.le_trans (Nat.mul_le_mul_right k (by omega)) lower
  have hr : 1 ≤ R := Nat.le_trans (Nat.mul_pos (by omega) hk) lower
  have le : n ≤ 2 * k * R := by
    have rem := Nat.mod_lt n hk
    have quo : k * R + n % k = n := Nat.div_add_mod _ _
    have room := Nat.mul_le_mul_left k hr
    rw [Nat.mul_one] at room
    rw [Nat.mul_assoc]
    omega
  refine ⟨R, ?_, ?_⟩
  · intro c hc
    calc
      2 * D * c.length ≤ 2 * D * (2 * n) := Nat.mul_le_mul_left _ (lengths c hc)
      _ ≤ 2 * D * (2 * (2 * k * R)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
      _ = 8 * D * k * R := by
        rw [show (8 : Nat) = 2 * 2 * 2 by decide]
        ac_rfl
      _ ≤ R * R := Nat.mul_le_mul_right R far
  · calc
      h * (R * cells.length) ≤ h * (R * (M+1)) :=
        Nat.mul_le_mul_left h (Nat.mul_le_mul_left R (by omega))
      _ = k * R := by unfold k; ac_rfl
      _ ≤ n := Nat.mul_div_le n k

end BurntLimit
