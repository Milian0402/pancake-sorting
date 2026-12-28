import Costs

/-!
Quantitative inversion of the batching threshold.
All logarithms here are binary and rounded down. The cubic estimate
uses the absolute error of twice the diameter, so no rounding of the
main term or extraction of real roots is needed.
-/
namespace BurntLimit.Rate

def Threshold : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ n h : Nat, 4 ≤ h →
    C*h^3*(Nat.log2 h + 1) ≤ Nat.log2 (Nat.log2 n) →
    h*(2*diameter n) ≤ h*(3*n)+C*n

noncomputable def error (n : Nat) :=
  (2*diameter n - 3*n) + (3*n - 2*diameter n)

/-- An integer big-O bound for the two-sided error. -/
def Cubic : Prop :=
  ∃ K N : Nat, ∀ n ≥ N, (error n)^3 * n.log2.log2 ≤ K*n^3*n.log2.log2.log2

private theorem log_mono {x y : Nat} (xy : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (Nat.le_log2 (by omega : y ≠ 0)).2 (Nat.le_trans (Nat.log2_self_le hx) xy)

private theorem grows {n m : Nat} (big : 2^(2^m) ≤ n) : m ≤ n.log2.log2 := by
  have b := log_mono (log_mono big)
  rwa [Nat.log2_two_pow,Nat.log2_two_pow] at b

theorem precision_le {C h x : Nat} (pos : 0 < C)
    (room : C*h^3*(h.log2 + 1) ≤ x) : h ≤ x :=
  Nat.le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) h)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ pos)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) room))

/-- The first failing precision furnishes the integer substitute for
taking a cube root. The preceding precision is feasible and within
a fixed factor of the desired scale after cubing. -/
theorem choose_precision {C x : Nat} (pos : 0 < C)
    (large : C*4^3*(Nat.log2 4 + 1) ≤ x) :
    ∃ h : Nat, 4 ≤ h ∧ C*h^3*(h.log2+1) ≤ x ∧
      x ≤ 16*C*h^3*x.log2 := by
  let fail (j : Nat) := 4 ≤ j ∧ x < C*j^3*(j.log2+1)
  have xl := precision_le pos large
  have bad : fail (x+1) := by
    refine ⟨by omega, Nat.lt_of_not_ge ?_⟩
    intro ok
    have := precision_le pos ok
    omega
  obtain ⟨j,⟨hj,over⟩,minimal⟩ := minimum fail _ bad
  have gt : 4 < j := by
    by_cases e : j = 4
    · subst j
      omega
    · omega
  let h := j-1
  have hh : 4 ≤ h := by unfold h; omega
  have fit : C*h^3*(h.log2+1) ≤ x := by
    apply Nat.le_of_not_gt
    intro tooBig
    have := minimal h ⟨hh,tooBig⟩
    unfold h at this
    omega
  have hx := precision_le pos fit
  have hjh : j ≤ 2*h := by unfold h; omega
  have logx : 2 ≤ x.log2 := (Nat.le_log2 (by omega)).2 xl
  have jl : j.log2+1 ≤ 2*x.log2 := by
    have bound := log_mono (Nat.le_trans hjh (Nat.mul_le_mul_left 2 hx))
    rw [Nat.log2_two_mul (by omega)] at bound
    omega
  refine ⟨h,hh,fit,?_⟩
  calc
    x ≤ C*j^3*(j.log2+1) := Nat.le_of_lt over
    _ ≤ C*(2*h)^3*(2*x.log2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hjh _)) jl
    _ = 16*C*h^3*x.log2 := by grind

private theorem error_le {n h C : Nat} (hn : h ≤ n)
    (bound : h*(2*diameter n) ≤ h*(3*n)+C*n) :
    h * error n ≤ (C+3)*n := by
  have lower := Nat.mul_le_mul_left h (diameter_bounds n).1
  rw [Nat.mul_add] at lower
  rw [error,Nat.mul_add,Nat.mul_sub,Nat.mul_sub,Nat.add_mul]
  omega

/-- The uniform estimate at all feasible precisions implies a
two-sided cubic rate with an explicit constant and starting size. -/
theorem cubic_bound {C n : Nat} (pos : 0 < C)
    (build : ∀ h : Nat, 4 ≤ h → C*h^3*(h.log2 + 1) ≤ n.log2.log2 →
      h*(2*diameter n) ≤ h*(3*n)+C*n)
    (big : 2^(2^(C*4^3*(Nat.log2 4+1))) ≤ n) :
    (error n)^3 * n.log2.log2 ≤ (16*C*(C+3)^3)*n^3*n.log2.log2.log2 := by
  obtain ⟨h,hh,fit,scale⟩ := choose_precision pos (grows big)
  have hn := Nat.le_trans (precision_le pos fit)
    (Nat.le_trans (Nat.log2_le_self _) (Nat.log2_le_self n))
  have cube := Nat.pow_le_pow_left (error_le hn (build h hh fit)) 3
  calc
    (error n)^3 * n.log2.log2
      ≤ (error n)^3 * (16*C*h^3*n.log2.log2.log2) := Nat.mul_le_mul_left _ scale
    _ = 16*C*(h * error n)^3*n.log2.log2.log2 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ 16*C*((C+3)*n)^3*n.log2.log2.log2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cube)
    _ = (16*C*(C+3)^3)*n^3*n.log2.log2.log2 := by rw [Nat.mul_pow]; ac_rfl

theorem cubic_of_threshold (t : Threshold) : Cubic := by
  obtain ⟨C,pos,bound⟩ := t
  exact ⟨16*C*(C+3)^3,_,fun n hn => cubic_bound pos (bound n) hn⟩

private theorem sq_pow (j : Nat) (hj : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 3
    · subst j
      decide
    have old := ih (by omega)
    have aux := Nat.mul_le_mul_left j (by omega : 3 ≤ j)
    rw [Nat.pow_succ 2 j]
    grind

theorem limit_of_cubic (rate : Cubic) : TendsToThreeHalves diameter := by
  obtain ⟨K,N,bound⟩ := rate
  intro k _
  let M := K*k^3 + 4
  have start : 0 < 2^(2^(2^M)) := Nat.pow_pos (by decide)
  refine ⟨max N (2^(2^(2^M))),by omega,?_⟩
  intro n hn
  obtain ⟨hn',big⟩ := Nat.max_le.mp hn
  have x := grows big
  have xp : 0 < n.log2.log2 := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) x
  have y := (Nat.le_log2 (Nat.ne_of_gt xp)).2 x
  have pay : (K*k^3)*n.log2.log2.log2 ≤ n.log2.log2 := by
    unfold M at y
    calc
      _ ≤ n.log2.log2.log2 * n.log2.log2.log2 := Nat.mul_le_mul_right _ (by omega)
      _ = n.log2.log2.log2 ^ 2 := (Nat.pow_two _).symm
      _ ≤ 2^n.log2.log2.log2 := sq_pow _ (by omega)
      _ ≤ n.log2.log2 := Nat.log2_self_le (Nat.ne_of_gt xp)
  have b : k * error n ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ xp
    calc
      _ = k^3 * ((error n)^3 * n.log2.log2) := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ k^3 * (K*n^3*n.log2.log2.log2) := Nat.mul_le_mul_left _ (bound n hn')
      _ = n^3 * ((K*k^3)*n.log2.log2.log2) := by ac_rfl
      _ ≤ n^3 * n.log2.log2 := Nat.mul_le_mul_left _ pay
  rw [error,Nat.mul_add,Nat.mul_sub,Nat.mul_sub] at b
  omega

theorem limit_of_threshold (t : Threshold) : TendsToThreeHalves diameter :=
  limit_of_cubic (cubic_of_threshold t)

/-- Shrinking the input by a factor of at most four costs at most
two units in the iterated logarithm in the relevant range. -/
theorem contracted_room {C n N h : Nat} (pos : 0 < C) (hh : 4 ≤ h) (le : n ≤ 4*N)
    (room : (2*C)*h^3*(h.log2 + 1) ≤ n.log2.log2) :
    C*h^3*(h.log2 + 1) ≤ N.log2.log2 := by
  have large := precision_le (by omega : 0 < 2*C) room
  have log := Nat.le_trans large (Nat.log2_le_self n.log2)
  have size := (Nat.le_log2 (by have := Nat.log2_le_self n; omega : n ≠ 0)).mp log
  have size' := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hh) size
  have lN : 1 ≤ N.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  have shift (x : Nat) (p : 0 < x) : (4*x).log2 = x.log2 + 2 := by
    rw [show 4*x = 2*(2*x) by omega,Nat.log2_two_mul (by omega),Nat.log2_two_mul (by omega)]
  have step := log_mono le
  rw [shift N (by omega)] at step
  have diff := log_mono (by omega : n.log2 ≤ 4*N.log2)
  rw [shift _ lN] at diff
  rw [Nat.mul_assoc 2, Nat.mul_assoc 2] at room
  omega

/-- Only the large contracted cases need the quantitative construction.
N counts the common pieces including the last one. The bound concerns a
path on the original words, after expanding any common contractions. -/
def Contracted : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ n h : Nat, 4 ≤ h →
    ∀ xs : List Int, (xs.map Int.natAbs).Perm (List.range' 1 n) →
      let N := n - commonCount xs (sorted n)
      n ≤ 4*N → C*h^3*(h.log2 + 1) ≤ N.log2.log2 →
        ∃ m, Path xs (sorted n) m ∧ 2*m ≤ 3*N + C*(N/h)

theorem threshold_of_contracted (construction : Contracted) : Threshold := by
  obtain ⟨C,pos,build⟩ := construction
  refine ⟨2*C,by omega,?_⟩
  intro n h hh room
  rw [← Nat.mul_assoc]
  apply diameter_mul_le n _ _ (by omega)
  intro xs perm
  let N := n - commonCount xs (sorted n)
  have ne : N ≤ n := Nat.sub_le _ _
  by_cases le : n ≤ 4*N
  · have fit := contracted_room pos hh le room
    obtain ⟨m,path,cost⟩ := build n h hh xs perm le fit
    refine ⟨m,path,?_⟩
    rw [Nat.mul_assoc]
    have s := Nat.mul_le_mul_left h cost
    rw [Nat.mul_add,Nat.mul_left_comm h C] at s
    have first := Nat.mul_le_mul_left h (Nat.mul_le_mul_left 3 ne)
    have second := Nat.mul_le_mul_left C (Nat.le_trans (Nat.mul_div_le N h) ne)
    rw [Nat.mul_assoc 2 C n]
    exact Nat.le_trans s (Nat.add_le_add first (Nat.le_trans second
      (Nat.le_mul_of_pos_left _ (by decide))))
  · have lab : ((sorted n).map Int.natAbs).Perm (List.range' 1 n) := by
      simp [sorted,List.map_map,Function.comp_def]
    obtain ⟨m,path,cost⟩ := route_by_bonds (valid_of_labels perm)
      (valid_of_labels lab) (perm.trans lab.symm)
    have len : xs.length = n := by simpa using perm.length_eq
    rw [len] at cost
    refine ⟨m,path,?_⟩
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by unfold N at le; omega : 2*m ≤ 3*n))
      (Nat.le_add_right _ _)

theorem cubic_of_contracted (build : Contracted) : Cubic :=
  cubic_of_threshold (threshold_of_contracted build)

end BurntLimit.Rate
