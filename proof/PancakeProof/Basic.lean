import StandaloneRecordProof13_8

/-!
Core concrete definitions for permutations of `{0, ..., n-1}`, prefix reversals,
cyclic adjacency modulo `n`, and the target-cycle connectedness lemma `cyc_closed_full`.
-/

namespace Pancake.Proof

open Pancake.Standalone13_8

/-- A concrete pancake stack of size `n` is a permutation of `List.range n`. -/
def IsPerm (n : Nat) (pi : List Nat) : Prop :=
  pi.Perm (List.range n)

/-- Apply a sequence of prefix reversals from left to right. -/
def applyFlips : List Nat → List α → List α
  | [], xs => xs
  | k :: ks, xs => applyFlips ks (flipPrefix k xs)

@[simp] theorem applyFlips_nil (xs : List α) : applyFlips [] xs = xs := rfl

@[simp] theorem applyFlips_cons (k : Nat) (ks : List Nat) (xs : List α) :
    applyFlips (k :: ks) xs = applyFlips ks (flipPrefix k xs) := rfl

theorem applyFlips_append (fl1 fl2 : List Nat) (xs : List α) :
    applyFlips (fl1 ++ fl2) xs = applyFlips fl2 (applyFlips fl1 xs) := by
  induction fl1 generalizing xs with
  | nil => rfl
  | cons k ks ih => exact ih (flipPrefix k xs)

theorem flipPrefix_perm (k : Nat) (xs : List α) : (flipPrefix k xs).Perm xs := by
  unfold flipPrefix
  have htake : (xs.take k).reverse.Perm (xs.take k) := List.reverse_perm _
  have happ : ((xs.take k).reverse ++ xs.drop k).Perm (xs.take k ++ xs.drop k) :=
    htake.append_right (xs.drop k)
  simpa [List.take_append_drop] using happ

theorem applyFlips_perm (flips : List Nat) (xs : List α) :
    (applyFlips flips xs).Perm xs := by
  induction flips generalizing xs with
  | nil => exact List.Perm.refl _
  | cons k ks ih => exact (ih (flipPrefix k xs)).trans (flipPrefix_perm k xs)

theorem isPerm_flipPrefix {n : Nat} {pi : List Nat} (k : Nat) (h : IsPerm n pi) :
    IsPerm n (flipPrefix k pi) :=
  (flipPrefix_perm k pi).trans h

theorem isPerm_applyFlips {n : Nat} {pi : List Nat} (flips : List Nat) (h : IsPerm n pi) :
    IsPerm n (applyFlips flips pi) :=
  (applyFlips_perm flips pi).trans h

theorem isPerm_length {n : Nat} {pi : List Nat} (h : IsPerm n pi) : pi.length = n := by
  simpa [List.length_range] using h.length_eq

theorem isPerm_nodup {n : Nat} {pi : List Nat} (h : IsPerm n pi) : pi.Nodup :=
  h.nodup_iff.mpr List.nodup_range

theorem isPerm_mem_iff {n : Nat} {pi : List Nat} (h : IsPerm n pi) (x : Nat) :
    x ∈ pi ↔ x < n := by
  simpa [List.mem_range] using h.mem_iff

theorem flipPrefix_length (k : Nat) (xs : List α) : (flipPrefix k xs).length = xs.length :=
  (flipPrefix_perm k xs).length_eq

theorem applyFlips_length (flips : List Nat) (xs : List α) :
    (applyFlips flips xs).length = xs.length :=
  (applyFlips_perm flips xs).length_eq

theorem flipPrefix_zero (xs : List α) : flipPrefix 0 xs = xs := by
  simp [flipPrefix]

theorem flipPrefix_one (xs : List α) : flipPrefix 1 xs = xs := by
  cases xs with
  | nil => simp [flipPrefix]
  | cons x rest => simp [flipPrefix]

theorem flipPrefix_of_ge {k : Nat} {xs : List α} (h : xs.length ≤ k) :
    flipPrefix k xs = xs.reverse := by
  unfold flipPrefix
  rw [List.take_of_length_le h, List.drop_of_length_le h, List.append_nil]

theorem flipPrefix_append_left (xs ys : List α) :
    flipPrefix xs.length (xs ++ ys) = xs.reverse ++ ys := by
  simp [flipPrefix]

/-- Remove trivial no-op flips (`k ≤ 1`) and clamp `k > n` to `n` without
    increasing length or changing the resulting stack. -/
def normalizeFlips (n : Nat) : List Nat → List Nat
  | [] => []
  | k :: ks =>
    let k' := min k n
    if 2 ≤ k' then k' :: normalizeFlips n ks else normalizeFlips n ks

theorem normalizeFlips_length_le (n : Nat) (flips : List Nat) :
    (normalizeFlips n flips).length ≤ flips.length := by
  induction flips with
  | nil => simp [normalizeFlips]
  | cons k ks ih =>
    simp only [normalizeFlips]
    split <;> simp <;> omega

theorem normalizeFlips_bounds (n : Nat) (flips : List Nat) :
    ∀ k ∈ normalizeFlips n flips, 2 ≤ k ∧ k ≤ n := by
  induction flips with
  | nil => intro k hk; cases hk
  | cons k ks ih =>
    intro x hx
    simp only [normalizeFlips] at hx
    split at hx
    · rename_i hge
      cases hx with
      | head => exact ⟨hge, Nat.min_le_right k n⟩
      | tail _ hmem => exact ih x hmem
    · exact ih x hx

theorem flipPrefix_min_length (k : Nat) (xs : List α) :
    flipPrefix (min k xs.length) xs = flipPrefix k xs := by
  by_cases h : k ≤ xs.length
  · rw [Nat.min_eq_left h]
  · have hle : xs.length ≤ k := by omega
    rw [Nat.min_eq_right hle, flipPrefix_of_ge (Nat.le_refl _), flipPrefix_of_ge hle]

theorem applyFlips_normalizeFlips (n : Nat) (flips : List Nat) (xs : List α)
    (hlen : xs.length = n) :
    applyFlips (normalizeFlips n flips) xs = applyFlips flips xs := by
  induction flips generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    simp only [normalizeFlips, applyFlips_cons]
    have hmin : flipPrefix (min k n) xs = flipPrefix k xs := by
      rw [← hlen]; exact flipPrefix_min_length k xs
    split
    · rename_i hge
      simp only [applyFlips_cons, hmin]
      exact ih (flipPrefix k xs) (by rw [flipPrefix_length, hlen])
    · rename_i hlt
      have hk1 : min k n = 0 ∨ min k n = 1 := by omega
      have hnoop : flipPrefix k xs = xs := by
        rw [← hmin]
        rcases hk1 with h0 | h1
        · rw [h0]; exact flipPrefix_zero xs
        · rw [h1]; exact flipPrefix_one xs
      rw [hnoop]
      exact ih xs hlen

/-! ### Cyclic successor, predecessor, and adjacency modulo `n` -/

def cycNext (n x : Nat) : Nat := (x + 1) % n
def cycPrev (n x : Nat) : Nat := (x + n - 1) % n

def cycAdj (n u v : Nat) : Prop :=
  cycNext n u = v ∨ cycNext n v = u

def cycAdjB (n u v : Nat) : Bool :=
  (u + 1) % n == v || (v + 1) % n == u

theorem cycAdjB_eq_true_iff (n u v : Nat) :
    cycAdjB n u v = true ↔ cycAdj n u v := by
  unfold cycAdjB cycAdj cycNext
  simp [Bool.or_eq_true]

instance (n u v : Nat) : Decidable (cycAdj n u v) :=
  decidable_of_iff (cycAdjB n u v = true) (cycAdjB_eq_true_iff n u v)

theorem cycNext_lt {n x : Nat} (hn : 1 ≤ n) : cycNext n x < n :=
  Nat.mod_lt _ (by omega)

theorem cycPrev_lt {n x : Nat} (hn : 1 ≤ n) : cycPrev n x < n :=
  Nat.mod_lt _ (by omega)

theorem cycNext_eq_ite {n x : Nat} (hx : x < n) :
    cycNext n x = if x + 1 < n then x + 1 else 0 := by
  unfold cycNext
  split
  · rename_i hlt; exact Nat.mod_eq_of_lt hlt
  · rename_i hge
    have heq : x + 1 = n := by omega
    rw [heq, Nat.mod_self]

theorem cycPrev_eq_ite {n x : Nat} (hx : x < n) :
    cycPrev n x = if x = 0 then n - 1 else x - 1 := by
  unfold cycPrev
  split
  · rename_i h0
    subst h0
    simp only [Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rename_i hne
    have h1 : x + n - 1 = (x - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cycNext_cycPrev {n x : Nat} (hx : x < n) :
    cycNext n (cycPrev n x) = x := by
  rw [cycPrev_eq_ite hx]
  split
  · rename_i h0
    subst h0
    rw [cycNext_eq_ite (by omega)]
    split <;> omega
  · rename_i hne
    rw [cycNext_eq_ite (by omega)]
    split <;> omega

theorem cycPrev_cycNext {n x : Nat} (hx : x < n) :
    cycPrev n (cycNext n x) = x := by
  rw [cycNext_eq_ite hx]
  split
  · rename_i hlt
    rw [cycPrev_eq_ite (by omega)]
    split <;> omega
  · rename_i hge
    rw [cycPrev_eq_ite (by omega)]
    split <;> omega

theorem cycNext_inj {n u v : Nat} (hu : u < n) (hv : v < n)
    (h : cycNext n u = cycNext n v) : u = v := by
  have := congrArg (cycPrev n) h
  rwa [cycPrev_cycNext hu, cycPrev_cycNext hv] at this

theorem cycPrev_inj {n u v : Nat} (hu : u < n) (hv : v < n)
    (h : cycPrev n u = cycPrev n v) : u = v := by
  have := congrArg (cycNext n) h
  rwa [cycNext_cycPrev hu, cycNext_cycPrev hv] at this

theorem cycAdj_symm {n u v : Nat} (h : cycAdj n u v) : cycAdj n v u :=
  h.symm

theorem cycAdj_iff {n u v : Nat} (hu : u < n) (hv : v < n) :
    cycAdj n u v ↔ v = cycNext n u ∨ v = cycPrev n u := by
  unfold cycAdj
  constructor
  · intro h
    rcases h with h1 | h2
    · exact Or.inl h1.symm
    · right
      have := congrArg (cycPrev n) h2
      rw [cycPrev_cycNext hv] at this
      exact this
  · intro h
    rcases h with h1 | h2
    · exact Or.inl h1.symm
    · right
      rw [h2]
      exact cycNext_cycPrev hu

theorem cycNext_ne_self {n x : Nat} (hn : 2 ≤ n) (hx : x < n) :
    cycNext n x ≠ x := by
  rw [cycNext_eq_ite hx]
  split <;> omega

theorem cycPrev_ne_self {n x : Nat} (hn : 2 ≤ n) (hx : x < n) :
    cycPrev n x ≠ x := by
  rw [cycPrev_eq_ite hx]
  split <;> omega

theorem cycAdj_ne {n u v : Nat} (hn : 2 ≤ n) (hu : u < n) (hv : v < n)
    (h : cycAdj n u v) : u ≠ v := by
  intro heq
  subst heq
  rcases h with h1 | h2
  · exact cycNext_ne_self hn hu h1
  · exact cycNext_ne_self hn hu h2

theorem cycNext_ne_cycPrev {n x : Nat} (hn : 3 ≤ n) (hx : x < n) :
    cycNext n x ≠ cycPrev n x := by
  rw [cycNext_eq_ite hx, cycPrev_eq_ite hx]
  split <;> split <;> omega

theorem cycAdj_cycNext {n x : Nat} : cycAdj n x (cycNext n x) :=
  Or.inl rfl

theorem cycAdj_cycPrev {n x : Nat} (hx : x < n) : cycAdj n x (cycPrev n x) :=
  Or.inr (cycNext_cycPrev hx)

theorem cycAdj_cases {n u v : Nat} (hu : u < n) (hv : v < n)
    (h : cycAdj n u v) :
    v = cycNext n u ∨ v = cycPrev n u :=
  (cycAdj_iff hu hv).mp h

/-! ### Target-cycle connectedness (`cyc_closed_full`) -/

/-- Step `k` times forward around the cycle `C_n`. -/
theorem cycNext_iter_mod (n x k : Nat) (hx : x < n) :
    Nat.repeat (cycNext n) k x = (x + k) % n := by
  induction k with
  | zero =>
    simp [Nat.repeat, Nat.mod_eq_of_lt hx]
  | succ k ih =>
    simp only [Nat.repeat]
    rw [ih]
    unfold cycNext
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Any nonempty subset of `{0, ..., n-1}` closed under `cycNext n` contains
    all of `{0, ..., n-1}`. This single 15-line theorem simultaneously rules out
    proper subcycles and forces all gaps to be empty on spanning cycles. -/
theorem cyc_closed_full (n : Nat) (hn : 1 ≤ n) (P : Nat → Prop)
    (hne : ∃ x, x < n ∧ P x)
    (hclosed : ∀ x, x < n → P x → P (cycNext n x)) :
    ∀ y, y < n → P y := by
  rcases hne with ⟨x0, hx0, hPx0⟩
  have hstep : ∀ k, P ((x0 + k) % n) := by
    intro k
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt hx0] using hPx0
    | succ k ih =>
      have hlt : (x0 + k) % n < n := Nat.mod_lt _ (by omega)
      have hnxt := hclosed _ hlt ih
      unfold cycNext at hnxt
      have heq : ((x0 + k) % n + 1) % n = (x0 + (k + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rwa [heq] at hnxt
  intro y hy
  by_cases hxy : x0 ≤ y
  · have := hstep (y - x0)
    have heq : (x0 + (y - x0)) % n = y := by
      rw [Nat.add_sub_cancel' hxy, Nat.mod_eq_of_lt hy]
    rwa [heq] at this
  · have := hstep (y + n - x0)
    have heq : (x0 + (y + n - x0)) % n = y := by
      have h1 : x0 + (y + n - x0) = y + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    rwa [heq] at this

end Pancake.Proof
