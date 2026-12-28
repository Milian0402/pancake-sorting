import mean.MeanBase

/-! A counting measure on lists. Multiplicity matters for the tree of flip histories. -/
namespace BurntMean

variable {α : Type} {xs ys : List α} {f g : α → Nat}

def mass (xs : List α) (f : α → Nat) := (xs.map f).sum

@[simp] theorem mass_nil (f : α → Nat) : mass [] f = 0 := rfl

@[simp] theorem mass_cons (x : α) (xs : List α) (f : α → Nat) :
    mass (x :: xs) f = f x + mass xs f := by simp [mass]

@[simp] theorem mass_append (xs ys : List α) (f : α → Nat) :
    mass (xs ++ ys) f = mass xs f + mass ys f := by simp [mass, List.sum_append]

theorem mass_perm (p : xs.Perm ys) (f : α → Nat) : mass xs f = mass ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem mass_const (xs : List α) (a : Nat) : mass xs (fun _ => a) = xs.length * a := by
  simp only [mass, List.map_const', List.sum_replicate_nat]

theorem mass_le (h : ∀ x ∈ xs, f x ≤ g x) : mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [mass_cons, mass_cons]
    exact Nat.add_le_add (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

theorem mass_lower {a : Nat} (h : ∀ x ∈ xs, a ≤ f x) :
    xs.length * a ≤ mass xs f := by
  rw [← mass_const]
  exact mass_le h

theorem mass_upper {a : Nat} (h : ∀ x ∈ xs, f x ≤ a) :
    mass xs f ≤ xs.length * a := by
  rw [← mass_const]
  exact mass_le h

theorem mass_subset (nd : xs.Nodup) (sub : xs ⊆ ys) (f : α → Nat) :
    mass xs f ≤ mass ys f := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (sub (.head _))
    have rest : xs ⊆ l ++ r := by
      intro y hy
      have mem := sub (.tail _ hy)
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      exact mem.elim Or.inl fun h => Or.inr (h.resolve_left fun e => absent (e ▸ hy))
    have bound := ih tail rest
    simp only [mass_append, mass_cons] at bound ⊢
    omega

theorem mass_mul (xs : List α) (a : Nat) (f : α → Nat) :
    mass xs (fun x => a * f x) = a * mass xs f := by
  induction xs <;> simp_all [Nat.mul_add]

theorem mass_flat {β : Type} (xs : List α) (u : α → List β) (f : β → Nat) :
    mass (xs.flatMap u) f = mass xs (fun x => mass (u x) f) := by
  induction xs <;> simp_all

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem contacts_bound (xs : List Int) : contacts xs ≤ xs.length - 1 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases xs with
    | nil => simp [contacts]
    | cons b t =>
      rw [contacts]
      simp only [List.length_cons] at ih ⊢
      split <;> omega

/-- Numerators of the weights c! / A^c, with common denominator A^h. -/
def weight (A h c : Nat) := fac c * A^(h-c)

theorem weight_step {A h i : Nat} (hi : i < h) :
    (i+1) * weight A h i = A * weight A h (i+1) := by
  unfold weight
  rw [fac, show h-i = h-(i+1)+1 by omega, Nat.pow_succ]
  ac_rfl

theorem weight_decreases {A h c d : Nat} (ha : h ≤ A) (cd : c ≤ d) (dh : d ≤ h) :
    weight A h d ≤ weight A h c := by
  induction d with
  | zero => simp [show c = 0 by omega]
  | succ d ih =>
    by_cases e : c = d+1
    · simp [e]
    apply Nat.le_trans _ (ih (by omega) (by omega))
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
    rw [weight_step (by omega)]
    exact Nat.mul_le_mul_right _ (by omega)

theorem weight_floor {A h t c : Nat} (ha : 0 < A) (ct : c ≤ t) :
    A^(h-t) ≤ weight A h c := by
  have le := Nat.pow_le_pow_right ha (show h-t ≤ h-c by omega)
  exact Nat.le_trans le (Nat.le_mul_of_pos_left _ (fac_pos c))

end BurntMean
