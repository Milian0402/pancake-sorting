import rate.Application

/-!
Derive both the rate and the limit from the remaining uniform
construction. The available sizes are measured on the contracted
orders, while the two schedules run on the expanded words.
-/
namespace BurntLimit.Rate
open Incidences FinalSteps

variable {m h M D g n N C : Nat}

theorem thresholds (small : h ≤ m) (cells : M ≤ 2^m) (degree : D ≤ 2^m) (radius : g ≤ m)
    (room : 5*m+6 ≤ N.log2) :
    16*5^g*M*h ≤ N ∧ fluctuationThreshold h M D ≤ N := by
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  have ne : N ≠ 0 := by intro e; rw [e] at room; simp at room
  have fit (k : Nat) (p : k ≤ 5*m+6) : 2^k ≤ N :=
    (Nat.le_log2 ne).mp (Nat.le_trans p room)
  have he := Nat.le_trans small (Nat.le_of_lt Nat.lt_two_pow_self)
  constructor
  · have power : 5^g ≤ 2^(3*m) := by
      rw [Nat.pow_mul]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) radius)
        (Nat.pow_le_pow_left (by decide) m)
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (by decide : 16 ≤ 2^4) power) cells) he)
    rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
    exact fit _ (by omega)
  · have base : 8*D+2 ≤ 2^(m+4) := by rw [Nat.pow_add]; omega
    have tall : M+1 ≤ 2^(m+1) := by rw [Nat.pow_succ]; omega
    have both := Nat.mul_le_mul he tall
    unfold fluctuationThreshold
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul base both) both)
    simp only [← Nat.pow_add]
    exact fit _ (by omega)

/-- A ball containing an entire trimmed component has exponential
radius. Its degree contribution may therefore be doubly exponential.
A spare four bits in the double logarithm absorb this cost. -/
theorem wide_thresholds (small : h ≤ m) (cells : M ≤ 2^m) (degree : D ≤ 2^(2^m))
    (radius : g ≤ m) (room : m+4 ≤ N.log2.log2) :
    16*5^g*M*h ≤ N ∧ fluctuationThreshold h M D ≤ N := by
  have fit : m ≤ 2^m := Nat.le_of_lt Nat.lt_two_pow_self
  have pos : 0 < 2^m := Nat.pow_pos (by decide)
  have ne : N.log2 ≠ 0 := by intro e; rw [e] at room; simp at room
  have size := (Nat.le_log2 ne).mp room
  rw [Nat.pow_add] at size
  exact thresholds (Nat.le_trans small fit)
    (Nat.le_trans cells (Nat.pow_le_pow_right (by decide) fit))
    degree (Nat.le_trans radius fit) (by omega)

theorem ratio (pos : 0 < h) (le : h ≤ N) (cap : n ≤ 4*N) :
    n/h ≤ 8*(N/h) := by
  have := Nat.mod_lt N pos
  have := Nat.div_add_mod N h
  have := Nat.le_mul_of_pos_right h (Nat.div_pos le pos)
  have fit := Nat.mul_div_le n h
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm h 8]
  omega

/-- The quantitative construction. One set of clocks for
each h, with bounded degree and number of columns. The batch condition
in Rate.Present is required only for the surviving separated blocks. -/
def Construction : Prop :=
  ∃ (A W C : Nat) (budget : factor A ≤ W), 28 ≤ C ∧
    ∀ h : Nat, 4 ≤ h → ∃ q : Parameters h,
      let m := C*h^3*(h.log2+1)
      q.cells ≤ 2^m ∧ q.degree ≤ 2^(2^m) ∧
      ∀ n : Nat, ∀ xs : List Int, (xs.map Int.natAbs).Perm (List.range' 1 n) →
      let N := n - commonCount xs (sorted n)
      n ≤ 4*N → m ≤ N.log2.log2 →
        ∀ le : h ≤ xs.length, Connect xs (sorted n) q A budget le

private theorem fits (hc : 28 ≤ C) (hh : 4 ≤ h) :
    Rate.radius h ≤ C*h^3*(h.log2+1) := by
  apply Nat.le_trans (radius_le (by omega))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hc
    (Nat.pow_le_pow_right (by omega) (by decide)))

theorem contracted (plans : Construction) : Contracted := by
  obtain ⟨A,W,C,budget,hc,supply⟩ := plans
  let D := 11*C + 8*allowance (16+W)
  refine ⟨D,by unfold D; omega,?_⟩
  intro n h hh xs perm
  let N := n - commonCount xs (sorted n)
  change n ≤ 4*N → D*h^3*(h.log2+1) ≤ N.log2.log2 → _
  intro cap room
  let m := C*h^3*(h.log2+1)
  have he : h ≤ m := precision_le (by omega : 0 < C) (Nat.le_refl _)
  have enough : 11*m ≤ N.log2.log2 := by
    refine Nat.le_trans ?_ room
    unfold m
    rw [← Nat.mul_assoc 11,← Nat.mul_assoc 11]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have large := Nat.le_trans enough (Nat.log2_le_self N.log2)
  have size := Nat.le_trans large (Nat.log2_le_self N)
  have small : N ≤ n := Nat.sub_le _ _
  have len : xs.length = n := by simpa using perm.length_eq
  have lab : ((sorted n).map Int.natAbs).Perm (List.range' 1 n) := by
    simp [sorted,List.map_map,Function.comp_def]
  have v := valid_of_labels perm
  have u := valid_of_labels lab
  have labels := perm.trans lab.symm
  have ne : sorted n ≠ [] := by
    have length : (sorted n).length = n := by simp [sorted]
    intro e
    rw [e,List.length_nil] at length
    omega
  have neX : xs ≠ [] := by intro e; rw [e,List.length_nil] at len; omega
  have actual : Incidences.size xs (sorted n) = N := by
    have := residual_count neX (sorted n)
    rw [physical_size v u labels] at this
    unfold Incidences.size N
    omega
  obtain ⟨q,cells,degree,work⟩ := supply h hh
  obtain ⟨big,fluct⟩ := wide_thresholds he cells degree (fits hc hh) (N := N) (by omega)
  obtain ⟨cost,path,paid⟩ := path_of_clock v u ne labels hh (by omega) (by omega)
    (work n xs perm cap (by change m ≤ N.log2.log2; omega) (by omega))
  rw [actual,len] at paid
  have changeSize := Nat.mul_le_mul_left (allowance (16+W))
    (ratio (by omega : 0 < h) (by omega : h ≤ N) cap)
  have reach := Nat.mul_le_mul_right (N/h)
    (Nat.le_add_left (8*allowance (16+W)) (11*C))
  rw [Nat.mul_left_comm,← Nat.mul_assoc] at changeSize
  change ∃ m, Path xs (sorted n) m ∧ 2*m ≤ 3*N + D*(N/h)
  exact ⟨cost,path,Nat.le_trans paid (Nat.add_le_add_left (Nat.le_trans changeSize reach) _)⟩

theorem rate_of_plans (plans : Construction) : Cubic :=
  cubic_of_contracted (contracted plans)

theorem limit_of_plans (plans : Construction) : TendsToThreeHalves diameter :=
  limit_of_cubic (rate_of_plans plans)

end BurntLimit.Rate
