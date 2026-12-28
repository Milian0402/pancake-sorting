import TileEnds

/-!
The endpoint permutation of a signed rearrangement of the gaps.
Substitution at a tile is compatible with every signed rearrangement
provided it respects reversal and exchange of the two ends.
-/

namespace BurntLimit.Tiles.Orbit

open Centers.Projection Batching

private theorem turn_subst {α : Type} (inv : α → α) (f : Tile → List α)
    (turn : ∀ x, f x.swap = (f x).reverse.map inv) (ts : List Tile) :
    (ts.reverse.map Prod.swap).flatMap f = (ts.flatMap f).reverse.map inv := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.map_append,List.flatMap_append,ih,
      List.flatMap_cons,List.reverse_append,List.map_append]
    simp [turn]

private theorem substitute {α : Type} (inv : α → α) (f : Tile → List α)
    (turn : ∀ x, f x.swap = (f x).reverse.map inv) (g : Board) (π : Word) :
    π.flatMap (signed inv (fun i => (g i).flatMap f)) = (layout g π).flatMap f := by
  unfold layout
  induction π with
  | nil => rfl
  | cons x π ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_append,ih]
    congr 1
    cases x with
    | ofNat i => cases i <;> rfl
    | negSucc i => exact (turn_subst inv f turn (g i)).symm

theorem layout_grow (g : Board) (π : Word) (m : Nat → Bool) :
    layout (grow g m) π = (layout g π).flatMap (insert m) := by
  apply substitute Prod.swap (insert m) _ g π
  rintro ⟨x,y⟩
  cases h : m x <;> cases t : m y <;> simp [insert,h,t]

theorem layout_slots (g : Board) (π : Word) (f : Nat → Port) :
    π.flatMap (signed revPort (fun i => (g i).flatMap (fun x => [f x.1,revPort (f x.2)]))) =
      (layout g π).flatMap (fun x => [f x.1,revPort (f x.2)]) := by
  apply substitute revPort (fun x => [f x.1,revPort (f x.2)]) _ g π
  intro x
  simp [revPort]

private theorem turn_ends (ts : List Tile) :
    ends (ts.reverse.map Prod.swap) = (ends ts).reverse := by
  simpa [ends] using turn_subst id (fun x => [x.1,x.2]) (by intro x; simp) ts

private theorem ends_append (ts vs : List Tile) : ends (ts ++ vs) = ends ts ++ ends vs :=
  List.flatMap_append

private def copy (g : Board) : Nat → List Tile
  | 0 => []
  | i+1 => g i

private theorem end_labels (g : Board) (π : Word) :
    (ends (layout g π)).Perm (ends ((π.map Int.natAbs).flatMap (copy g))) := by
  induction π with
  | nil => exact .nil
  | cons x π ih =>
    rw [layout,List.map_cons,List.flatMap_cons,List.flatMap_cons,ends_append,ends_append]
    apply List.Perm.append _ ih
    cases x with
    | ofNat i => cases i <;> exact .refl _
    | negSucc i =>
      change (ends ((g i).reverse.map Prod.swap)).Perm (ends (g i))
      rw [turn_ends]
      exact List.reverse_perm _

private theorem copy_labels (g : Board) (k : Nat) :
    (labels k).flatMap (copy g) = join g k := by
  induction k with
  | zero =>
    rw [show labels 0 = [1] by rfl,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl
  | succ k ih =>
    rw [labels_succ,List.flatMap_cons,ih]
    rfl

theorem layout_ends {k : Nat} {π : Word} (g : Board)
    (v : (π.map Int.natAbs).Perm (labels k)) :
    (ends (layout g π)).Perm (ends (join g k)) := by
  have p := v.flatMap_right (copy g)
  rw [copy_labels] at p
  exact (end_labels g π).trans (p.flatMap_right _)

theorem ends_paint (σ : Nat → Nat) (ts : List Tile) :
    ends (ts.map (paint σ)) = (ends ts).map σ := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    change σ x.1 :: σ x.2 :: ends (xs.map (paint σ)) =
      σ x.1 :: σ x.2 :: (ends xs).map σ
    rw [ih]

private theorem ends_length (ts : List Tile) : (ends ts).length = 2*ts.length := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    change (ends xs).length + 2 = 2 * (xs.length + 1)
    rw [ih,Nat.mul_succ]

/-- At each tile assign its two labels to the two labels occupying its
new positions. Later assignments use disjoint names. -/
private theorem assign (ts vs : List Tile) (nd : (ends ts).Nodup)
    (len : ts.length = vs.length) :
    ∃ σ : Nat → Nat, vs = ts.map (paint σ) := by
  induction ts generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨id,rfl⟩
    | cons => contradiction
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons y ys =>
      change (x.1 :: x.2 :: ends xs).Nodup at nd
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd
      obtain ⟨σ,rfl⟩ := ih ys nd.2.2 (Nat.succ.inj len)
      let τ (i : Nat) := if i = x.1 then y.1 else if i = x.2 then y.2 else σ i
      have tail : xs.map (paint τ) = xs.map (paint σ) := by
        apply List.map_inj_left.mpr
        intro z mz
        have agree (i : Nat) (m : i ∈ ends xs) : τ i = σ i := by
          have a : i ≠ x.1 := fun e => nd.1.2 (e ▸ m)
          have b : i ≠ x.2 := fun e => nd.2.1 (e ▸ m)
          simp [τ,a,b]
        exact Prod.ext (agree _ (List.mem_flatMap.mpr ⟨z,mz,.head _⟩))
          (agree _ (List.mem_flatMap.mpr ⟨z,mz,.tail _ (.head _)⟩))
      refine ⟨τ,?_⟩
      rw [List.map_cons,tail]
      simp [paint,τ,Ne.symm nd.1.1]

theorem motion {g : Board} {k : Nat} {π : Word}
    (h : Good g k) (v : (π.map Int.natAbs).Perm (labels k)) :
    ∃ σ : Nat → Nat, layout g π = (join g k).map (paint σ) ∧
      ((ends (join g k)).map σ).Perm (ends (join g k)) := by
  have p := layout_ends g v
  have len := p.length_eq
  rw [ends_length,ends_length] at len
  obtain ⟨σ,eq⟩ := assign _ (layout g π) h.unique (by omega)
  rw [eq,ends_paint] at p
  exact ⟨σ,eq,p⟩

end BurntLimit.Tiles.Orbit
