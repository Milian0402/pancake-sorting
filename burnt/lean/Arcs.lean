import TileEnds

/-!
Directed arcs in a finite permutation. A color is constant on each
orbit. Choosing the finest such colors lets us recognize two ends on
the same orbit without indexing powers of the permutation.
-/
namespace BurntLimit.Tiles.Orbit
open scoped Classical

variable {ids : List Nat} {σ : Nat → Nat} {a b : Nat}

def ConstantOn (ids : List Nat) (σ f : Nat → Nat) := ∀ x ∈ ids, f (σ x) = f x

private def linked (ids : List Nat) (σ : Nat → Nat) (x y : Nat) :=
  ∀ f, ConstantOn ids σ f → f x = f y

noncomputable def orbit (ids : List Nat) (σ : Nat → Nat) (x : Nat) :=
  Classical.epsilon (linked ids σ x)

theorem orbit_fixed (ids : List Nat) (σ : Nat → Nat) : ConstantOn ids σ (orbit ids σ) := by
  intro x hx
  have eq : linked ids σ (σ x) = linked ids σ x := by
    funext y
    exact propext ⟨fun h f c => (c x hx).symm.trans (h f c),
      fun h f c => (c x hx).trans (h f c)⟩
  simp only [orbit,eq]

theorem refine_color (same : orbit ids σ a = orbit ids σ b)
    {f : Nat → Nat} (h : ConstantOn ids σ f) : f a = f b := by
  have e (x : Nat) : f x = f (orbit ids σ x) :=
    Classical.epsilon_spec (show ∃ y, linked ids σ x y from ⟨x, fun _ _ => rfl⟩) f h
  exact (e a).trans ((congrArg f same).trans (e b).symm)

private inductive Hits (σ : Nat → Nat) (a b : Nat) : Nat → Prop
  | here : Hits σ a b b
  | step {x} : x ≠ a → Hits σ a b (σ x) → Hits σ a b x

/-- The selected arc includes a and excludes b. The only changes under σ
are at those two ends. -/
theorem arc (unique : ids.Nodup) (perm : (ids.map σ).Perm ids)
    (ha : a ∈ ids) (hb : b ∈ ids) (ne : a ≠ b)
    (same : orbit ids σ a = orbit ids σ b) :
    ∃ m : Nat → Bool, m a = true ∧ m b = false ∧ m (σ a) = false ∧ m (σ b) = true ∧
      ∀ x ∈ ids, x ≠ a → x ≠ b → m (σ x) = m x := by
  let m := fun x => decide (¬Hits σ a b x)
  have ma : m a = true := by
    apply decide_eq_true
    intro e
    cases e with
    | here => exact ne rfl
    | step h _ => exact h rfl
  have mb : m b = false := by simp [m, Hits.here]
  have rest : ∀ x ∈ ids, x ≠ a → x ≠ b → m (σ x) = m x := by
    intro x _ xa xb
    have eq : Hits σ a b (σ x) ↔ Hits σ a b x := by
      refine ⟨.step xa,?_⟩
      intro hx
      cases hx with
      | here => exact False.elim (xb rfl)
      | step _ e => exact e
    simp [m,eq]
  have out : m (σ a) = true → m (σ b) = false → False := by
    intro sa sb
    have h : ConstantOn ids σ (fun x => (m x).toNat) := by
      intro x hx
      by_cases xa : x = a
      · simp [xa,sa,ma]
      by_cases xb : x = b
      · simp [xb,sb,mb]
      simp [rest x hx xa xb]
    have := refine_color same h
    simp [ma,mb] at this
  let t := (ids.erase a).erase b
  have p : ids.Perm (a :: b :: t) :=
    (List.perm_cons_erase ha).trans (.cons a (List.perm_cons_erase
      ((List.mem_erase_of_ne ne.symm).mpr hb)))
  have d := p.nodup_iff.mp unique
  simp only [List.nodup_cons,List.mem_cons] at d
  have tail : (t.map σ).map m = t.map m := by
    rw [List.map_map]
    exact List.map_inj_left.mpr fun x hx => rest x
      (p.symm.mem_iff.mp (by simp [hx])) (by rintro rfl; exact d.1 (.inr hx))
      (by rintro rfl; exact d.2.1 hx)
  have count := (((p.symm.map σ).trans (perm.trans p)).map m).count_eq true
  simp only [List.map_cons,ma,mb,tail] at count
  refine ⟨m,ma,mb,?_⟩
  cases sa : m (σ a) <;> cases sb : m (σ b) <;> simp [sa,sb] at count ⊢
  · exact rest
  · exact out sa sb

end BurntLimit.Tiles.Orbit
