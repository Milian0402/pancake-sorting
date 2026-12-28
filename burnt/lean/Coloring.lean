import Pairing
import Branches

/-!
Coloring the block supports in the full graph of cuts and joins.
A block touches at most 2R vertices and at most four blocks can touch
a given vertex. Colors separate supports in the full graph, regardless
of which edges are present between consecutive stages.
-/
namespace BurntLimit.Blocks
open Pairing

variable {m R L x y z k : Nat} {adj : Nat → List Nat}

structure Network (m R : Nat) where
  adj : Nat → List Nat
  degree : ∀ x, (adj x).length ≤ 4
  symmetric : ∀ x y, y ∈ adj x → x ∈ adj y
  support : Nat → List Nat
  small : ∀ i < m, (support i).length ≤ 2*R
  touching : Nat → List Nat
  slots : ∀ x, (touching x).length ≤ 4
  covers : ∀ i < m, ∀ x ∈ support i, i ∈ touching x

/-- A ball is allowed to list the same vertex many times. -/
theorem flat_bound {α β : Type} (xs : List α) (f : α → List β)
    (bound : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*k)]
    exact Nat.add_le_add (bound _ (.head _)) (ih (fun _ m => bound _ (.tail _ m)))

private theorem ball_size (degree : ∀ x, (adj x).length ≤ 4) (L x : Nat) :
    (ball adj L x).length ≤ 5^L := by
  induction L generalizing x with
  | zero => exact Nat.le_refl _
  | succ L ih =>
    rw [ball,Nat.pow_succ']
    apply Nat.le_trans (flat_bound _ _ (fun y _ => ih y))
    rw [List.length_cons]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (degree x))

private theorem reachable (p : Within adj L x y) : y ∈ ball adj L x := by
  induction p with
  | here x L =>
    induction L with
    | zero => simp [ball]
    | succ L ih =>
      rw [ball]
      exact List.mem_flatMap.mpr ⟨x,.head _,ih⟩
  | step edge _ ih =>
    rw [ball]
    exact List.mem_flatMap.mpr ⟨_,.tail _ edge,ih⟩

theorem farther (a : Within adj L x y) (le : L ≤ k) : Within adj k x y := by
  induction a generalizing k with
  | here => exact .here _ _
  | step e _ ih =>
    cases k with
    | zero => omega
    | succ k => exact .step e (ih (by omega))

theorem join_paths (a : Within adj L x y) (b : Within adj k y z) :
    Within adj (L+k) x z := by
  induction a with
  | here => exact farther b (by omega)
  | step e _ ih =>
    rw [Nat.succ_add]
    exact .step e (ih b)

theorem turn_back (rev : ∀ x y, y ∈ adj x → x ∈ adj y) (p : Within adj L x y) :
    Within adj L y x := by
  induction p with
  | here => exact .here _ _
  | step e _ ih => exact join_paths ih (.step (rev _ _ e) (.here _ 0))

def palette (L R : Nat) := 2*R*(5^L*4)+1

structure Separated (g : Network m R) (L : Nat) (color : Nat → Nat) (k : Nat) : Prop where
  small : ∀ i < k, color i < palette L R
  far : ∀ i < k, ∀ j < k, color i = color j →
    ∀ x ∈ g.support i, ∀ y ∈ g.support j, Within g.adj L x y → i = j

namespace Network
variable (g : Network m R)

def forbidden (L i : Nat) :=
  (g.support i).flatMap (fun x => (ball g.adj L x).flatMap g.touching)

theorem bound (L i : Nat) (hi : i < m) : (g.forbidden L i).length < palette L R := by
  apply Nat.lt_succ_of_le
  refine Nat.le_trans (flat_bound _ _ (k := 5^L*4) ?_) (Nat.mul_le_mul_right _ (g.small _ hi))
  intro x _
  exact Nat.le_trans (flat_bound _ _ (fun y _ => g.slots y))
    (Nat.mul_le_mul_right _ (ball_size g.degree L x))

theorem nearby {i j : Nat} (hj : j < m) (hx : x ∈ g.support i) (hy : y ∈ g.support j)
    (p : Within g.adj L x y) : j ∈ g.forbidden L i :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,reachable p,g.covers j hj y hy⟩⟩

end Network

theorem Network.paint (g : Network m R) (L : Nat) :
    ∃ color, Separated g L color m := by
  suffices ∀ k ≤ m, ∃ color, Separated g L color k from this m (by omega)
  intro k hk
  induction k with
  | zero => exact ⟨fun _ => 0,by constructor <;> simp⟩
  | succ k ih =>
    obtain ⟨c,ok⟩ := ih (by omega)
    have fresh : ∃ t, t < palette L R ∧ t ∉ (g.forbidden L k).map c := by
      apply Classical.byContradiction
      intro no
      have sub : List.range (palette L R) ⊆ (g.forbidden L k).map c :=
        fun t ht => Classical.byContradiction (fun ne => no ⟨t,List.mem_range.mp ht,ne⟩)
      have := Tiles.Branches.length_le List.nodup_range sub
      rw [List.length_range,List.length_map] at this
      exact Nat.not_lt_of_ge this (g.bound _ _ hk)
    obtain ⟨t,hit,free⟩ := fresh
    let color := fun i => if i = k then t else c i
    refine ⟨color,?_,?_⟩
    · intro i hi
      unfold color
      split
      · exact hit
      · exact ok.small i (by omega)
    · intro i hi j hj same x hx y hy near
      by_cases a : i = k <;> by_cases b : j = k
      · exact a.trans b.symm
      · subst i
        have eq : c j = t := by simpa [color,b] using same.symm
        exact (free (List.mem_map.mpr ⟨j,g.nearby (by omega) hx hy near,eq⟩)).elim
      · subst j
        have eq : c i = t := by simpa [color,a] using same
        exact (free (List.mem_map.mpr ⟨i,g.nearby (by omega) hy hx
          (turn_back g.symmetric near),eq⟩)).elim
      · simp only [color,if_neg a,if_neg b] at same
        exact ok.far i (by omega) j (by omega) same x hx y hy near

end BurntLimit.Blocks
