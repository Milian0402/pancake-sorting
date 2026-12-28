import Boxes

/-!
Numerical comparison for the sparse alternative of the signed batch
count. The cost includes 2^n row choices and all 2^(κ^k) possible
supports. The reciprocal density and the number of bins are explicit
polynomials in E for fixed c,k,a. No distributional assertion about
the ranks is needed here.
-/
namespace BurntLimit.Boxes

/-- Reciprocal density in the unsigned bin tuples, before orientation
classes are separated. -/
def sparseD (c E k : Nat) := (4*E)^c * (2*c)^k

/-- Number of bins. The signed density argument loses a factor 2^k. -/
def sparseK (c E k a : Nat) :=
  (4 * (2^k * sparseD c E k) * (k*a+1)) ^ ((k*a+2)^k)

/-- The first term absorbs the cost of choosing the support. The last
term allows a positive integer heavy threshold after rounding down. -/
def sparseN (c E k a : Nat) :=
  let κ := sparseK c E k a
  max (κ^k) (max κ (c * (2*κ)^k))

variable {n c E k a j u κ S B D : Nat}

theorem sparseD_pos (hc : 0 < c) (he : 2 ≤ E) (k : Nat) :
    0 < sparseD c E k :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))

theorem sparseK_pos (hc : 0 < c) (he : 2 ≤ E) (k a : Nat) :
    0 < sparseK c E k a :=
  Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (sparseD_pos hc he k))) (by omega))

theorem sparseK_threshold (hc : 0 < c) (he : 2 ≤ E) (k a : Nat) :
    threshold (k*a) k (2^k*sparseD c E k) ≤ sparseK c E k a :=
  threshold_bound _ _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) (sparseD_pos hc he _))

/-- The arithmetic of exposing one row. R is a lower bound on
the available ranks throughout exposure of all u rows. -/
theorem one_row {R : Nat} (hc : 0 < c) (largeD : sparseD c E k ≤ D)
    (sparse : S*D < κ^k) (width : B*κ ≤ 2*n) (room : n ≤ c*R) :
    (4*E)^c * (S*B^k) ≤ R^k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < 2*c by omega) (n := k))
  calc
    (2*c)^k * ((4*E)^c * (S*B^k)) = B^k * (S*sparseD c E k) := by
      unfold sparseD
      ac_rfl
    _ ≤ B^k * (S*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ largeD)
    _ ≤ B^k * κ^k := Nat.mul_le_mul_left _ (Nat.le_of_lt sparse)
    _ = (B*κ)^k := (Nat.mul_pow _ _ _).symm
    _ ≤ (2*(c*R))^k :=
      Nat.pow_le_pow_left (Nat.le_trans width (Nat.mul_le_mul_left 2 room)) _
    _ = (2*c)^k * R^k := by rw [← Nat.mul_assoc,Nat.mul_pow]

/-- At fixed c,k,a and any E ≥ 2, the sparse alternative pays for
the two subset choices as well as a factor E^n. -/
theorem sparse_cost (hc : 0 < c) (he : 2 ≤ E)
    (largeD : sparseD c E k ≤ D) (large : κ^k ≤ n)
    (sparse : S*D < κ^k) (width : B*κ ≤ 2*n)
    (room : n ≤ c*(j-u*k)) (enough : n ≤ c*u) :
    (2^n * 2^(κ^k)) * (S*B^k)^u * E^n ≤ ((j-u*k)^k)^u := by
  have p := one_row hc largeD sparse width room
  calc
    (2^n*2^(κ^k)) * (S*B^k)^u * E^n =
        (2^n*2^(κ^k)*E^n) * (S*B^k)^u := by ac_rfl
    _ ≤ (2^n*2^n*E^n) * (S*B^k)^u := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) large)))
    _ = (4*E)^n * (S*B^k)^u := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
    _ ≤ (4*E)^(c*u) * (S*B^k)^u :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) enough)
    _ = ((4*E)^c * (S*B^k))^u := by rw [Nat.pow_mul, Nat.mul_pow _ (S*B^k)]
    _ ≤ ((j-u*k)^k)^u := Nat.pow_le_pow_left p u

/-- Explicit choices, with no free threshold or reciprocal-density
parameter. For dimension zero the same implication is valid. -/
theorem sparse_parameters (hc : 0 < c) (he : 2 ≤ E) (k a : Nat) :
    let D := sparseD c E k
    let κ := sparseK c E k a
    0 < D ∧ 0 < κ ∧ threshold (k*a) k (2^k*D) ≤ κ ∧
    ∀ n ≥ sparseN c E k a, κ ≤ n ∧ κ^k ≤ n ∧
      ∀ S B j u : Nat, S*D < κ^k → B*κ ≤ 2*n → n ≤ c*(j-u*k) → n ≤ c*u →
        (2^n * 2^(κ^k)) * (S*B^k)^u * E^n ≤ ((j-u*k)^k)^u := by
  refine ⟨sparseD_pos hc he _,sparseK_pos hc he _ _,sparseK_threshold hc he _ _,?_⟩
  intro n big
  change max _ (max _ _) ≤ _ at big
  obtain ⟨cap,rest⟩ := Nat.max_le.mp big
  exact ⟨(Nat.max_le.mp rest).1,cap,fun _ _ _ _ =>
    sparse_cost hc he (Nat.le_refl _) cap⟩

private theorem floor_slack {m x : Nat} (hm : 0 < m) (large : m ≤ n) (le : n/m ≤ x) :
    n ≤ 2*m*x := by
  have pos := Nat.div_pos large hm
  have h := Nat.lt_mul_div_succ n hm
  rw [Nat.mul_succ] at h
  have a := Nat.mul_le_mul_left m le
  have b := Nat.le_mul_of_pos_right m pos
  rw [Nat.mul_assoc]
  omega

/-- If the lower bounds on u and on the remaining ranks are stated
with natural division, use 2c instead of c for the sparse parameters. -/
theorem sparse_cost_floor (hc : 0 < c) (he : 2 ≤ E) (big : c ≤ n)
    (largeD : sparseD (2*c) E k ≤ D) (large : κ^k ≤ n)
    (sparse : S*D < κ^k) (width : B*κ ≤ 2*n)
    (room : n/c ≤ j-u*k) (enough : n/c ≤ u) :
    (2^n * 2^(κ^k)) * (S*B^k)^u * E^n ≤ ((j-u*k)^k)^u :=
  sparse_cost (by omega) he largeD large sparse width (floor_slack hc big room)
    (floor_slack hc big enough)

def degreeD (c k : Nat) := 3*c + (2*c)*k
def degreeK (c k a : Nat) := (2 + (k + degreeD c k) + (k*a+1)) * (k*a+2)^k

private theorem constant_le (he : 2 ≤ E) (b : Nat) : b ≤ E^b :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left he b)

theorem sparseD_polynomial (he : 2 ≤ E) (c k : Nat) :
    sparseD c E k ≤ E^(degreeD c k) := by
  have h : 4*E ≤ E^3 := by
    have e : 4 ≤ E^2 := Nat.pow_le_pow_left he 2
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ e
  rw [sparseD,degreeD,Nat.pow_add,Nat.pow_mul,Nat.pow_mul E (2*c)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left (constant_le he _) _)

theorem sparseK_polynomial (he : 2 ≤ E) (c k a : Nat) :
    sparseK c E k a ≤ E^(degreeK c k a) := by
  rw [sparseK,degreeK,Nat.pow_mul]
  apply Nat.pow_le_pow_left
  rw [Nat.pow_add,Nat.pow_add E 2,Nat.pow_add E k]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left he 2)
    (Nat.mul_le_mul (Nat.pow_le_pow_left he _) (sparseD_polynomial he _ _)))
    (constant_le he _)

/-- Threshold used by support, before multiplying by 2^k. -/
def sparseT (c κ k n : Nat) := n / (c * (2*κ)^k)

theorem sparseT_light (_hc : 0 < c) (κ k n : Nat) :
    (2*κ)^k * sparseT c κ k n ≤ n/c := by
  rw [sparseT,← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _

def degreeBatches (c k a : Nat) := (1 + (c + (1+degreeK c k a)*k))*a

/-- Rounding down the threshold costs only a polynomial factor in E.
Thus the dense alternative produces at least n^a / E^degreeBatches
ordered batches. The same choice makes the light rows negligible
at the prescribed scale n/c. -/
theorem sparseT_count (hc : 0 < c) (he : 2 ≤ E) (big : sparseN c E k a ≤ n) :
    let κ := sparseK c E k a
    let τ := sparseT c κ k n
    0 < τ ∧ (2*κ)^k*τ ≤ n/c ∧ n^a ≤ E^(degreeBatches c k a)*τ^a := by
  let κ := sparseK c E k a
  let den := c*(2*κ)^k
  let d := c+(1+degreeK c k a)*k
  have pd : 0 < den := Nat.mul_pos hc (Nat.pow_pos
    (Nat.mul_pos (by decide) (sparseK_pos hc he _ _)))
  have cap : den ≤ n := (Nat.max_le.mp (Nat.max_le.mp big).2).2
  have denBound : den ≤ E^d := by
    have h : 2*κ ≤ E^(1+degreeK c k a) := by
      rw [Nat.pow_add,Nat.pow_one]
      exact Nat.mul_le_mul he (sparseK_polynomial he _ _ _)
    unfold d
    rw [Nat.pow_add,Nat.pow_mul]
    exact Nat.mul_le_mul (constant_le he _) (Nat.pow_le_pow_left h _)
  have f := floor_slack pd cap (Nat.le_refl _)
  have cost : 2*den ≤ E^(1+d) := by
    rw [Nat.pow_add,Nat.pow_one]
    exact Nat.mul_le_mul he denBound
  have step := Nat.le_trans f (Nat.mul_le_mul_right _ cost)
  refine ⟨Nat.div_pos cap pd,sparseT_light hc _ _ _,?_⟩
  change n^a ≤ E^((1+d)*a) * (n/den)^a
  rw [Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left step _

/-- Consecutive bins of a common width, with unused ranks at the far
end. The same bins apply to every rank permutation at size j. -/
def binWidth (n κ : Nat) := n/κ+1
def rankBin (n κ i : Nat) := i/binWidth n κ
def binLists (n κ : Nat) : Bins := fun z => List.range' (z*binWidth n κ) (binWidth n κ)

theorem bin_width (large : κ ≤ n) : binWidth n κ * κ ≤ 2*n := by
  have e := Nat.div_mul_le_self n κ
  unfold binWidth
  rw [Nat.succ_mul]
  omega

theorem bin_cap (n κ : Nat) (i : Nat) : (binLists n κ i).length ≤ binWidth n κ :=
  Nat.le_of_eq List.length_range'

theorem bin_fit (pos : 0 < κ) (size : j ≤ n) (i : Nat) (hi : i < j) :
    rankBin n κ i < κ ∧ i ∈ binLists n κ (rankBin n κ i) := by
  have p : 0 < binWidth n κ := Nat.succ_pos _
  constructor
  · exact (Nat.div_lt_iff_lt_mul p).mpr (Nat.lt_trans (Nat.lt_of_lt_of_le hi size)
      (Nat.lt_mul_div_succ n pos))
  · apply List.mem_range'.mpr
    exact ⟨i%binWidth n κ,Nat.mod_lt _ p,by rw [rankBin,Nat.one_mul,Nat.mul_comm,Nat.div_add_mod]⟩

theorem bin_ordered (n κ i l : Nat) (lt : rankBin n κ i < rankBin n κ l) : i < l :=
  Nat.lt_of_not_ge (fun e => Nat.not_le_of_lt lt (Nat.div_le_div_right e))

theorem bin_partition (pos : 0 < κ) (large : κ ≤ n) (size : j ≤ n) :
    ∃ (B : Nat) (bin : Nat → Nat) (bins : Bins),
      B*κ ≤ 2*n ∧ (∀ i < κ, (bins i).length ≤ B) ∧
      (∀ i < j, bin i < κ ∧ i ∈ bins (bin i)) ∧
      (∀ i l, bin i < bin l → i < l) :=
  ⟨binWidth n κ,rankBin n κ,binLists n κ,bin_width large,fun i _ => bin_cap _ _ i,
    bin_fit pos size,bin_ordered n κ⟩

end BurntLimit.Boxes
