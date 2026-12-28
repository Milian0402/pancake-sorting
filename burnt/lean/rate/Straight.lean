import rate.TrialInterval
import rate.WholeRow

/-!
A passage using only unopened cuts is a straight interval of the
original block indices. A barrier at each missing cut detects its
end directions, and excludes all other visits of the same row.
-/
namespace BurntLimit.Rate.Input

open Centers.Projection Batching Ledger Splices Payment Incidences Mounting
variable {ws : Chain} {u : Word} {τ : Word → Nat} {t x y z : Nat} {p q : Int}

def Later (ws : Chain) (τ : Word → Nat) (t k : Nat) : Prop :=
  ∃ w ∈ ws, t < τ w ∧ k ∈ w.map visitIndex

def Straight (ws : Chain) (τ : Word → Nat) (t : Nat) (p q : Int) : Prop :=
  ∀ P : Nat → Prop,
    (∀ w ∈ ws, t < τ w → ∀ z ∈ w, P (visitIndex z) ↔ P (visitIndex z + 1)) →
    P (sideIndex (-p)) → P (sideIndex q)

theorem Straight.reverse (pass : Straight ws τ t p q) : Straight ws τ t (-q) (-p) := by
  intro P step seed
  rw [Int.neg_neg] at seed
  apply Classical.byContradiction
  exact fun h => pass (fun k => ¬P k) (fun _ m a _ n => not_congr (step _ m a _ n)) h seed

theorem Straight.cut (pass : Straight ws τ t p q)
    (l : sideIndex (-p) ≤ z) (r : z < sideIndex q) : Later ws τ t z := by
  apply Classical.byContradiction
  intro stop
  apply Nat.not_le_of_gt r
  apply pass (fun k => k ≤ z) _ l
  intro w m lt a ma
  have ne : visitIndex a ≠ z :=
    fun eq => stop ⟨_,m,lt,eq ▸ List.mem_map_of_mem ma⟩
  omega

theorem Straight.span (pass : Straight ws τ t p q)
    (left : ¬Later ws τ t (visitIndex p)) (right : ¬Later ws τ t (visitIndex q))
    (lt : visitIndex p < visitIndex q) (nz : q ≠ 0) :
    0 < p ∧ 0 < q ∧ ∀ k, visitIndex p < k → k < visitIndex q → Later ws τ t k := by
  have side : sideIndex (-p) ≤ visitIndex p + 1 := by
    simp [sideIndex,visitIndex]
    cases decide (0 < p) <;> decide
  have offset : visitIndex q ≤ sideIndex q := Nat.le_add_right _ _
  have a : 0 < p := by
    apply Classical.byContradiction
    intro no
    apply left (pass.cut _ (Nat.lt_of_lt_of_le lt offset))
    simp [sideIndex,visitIndex,no]
  have b : 0 < q := by
    apply Classical.byContradiction
    intro no
    apply right (pass.cut (Nat.le_trans side lt) _)
    simp [sideIndex,show q < 0 by omega]
  exact ⟨a,b,fun _ m n => pass.cut (by omega) (by omega)⟩

theorem no_later (nd : (ws.flatten.map visitIndex).Nodup) (m : u ∈ ws)
    (hit : x ∈ u.map visitIndex) : ¬Later ws τ (τ u) x := by
  rintro ⟨v,mv,lt,hv⟩
  rw [← List.flatMap_id, List.map_flatMap] at nd
  have eq := Mounting.unique_part (f := fun w => w.map visitIndex) nd m mv hit hv
  exact Nat.lt_irrefl _ (eq ▸ lt)

theorem Straight.ordered (pass : Straight ws τ (τ u) p q)
    (nd : (ws.flatten.map visitIndex).Nodup) (m : u ∈ ws)
    (l : p.natAbs ∈ u.map Int.natAbs) (r : q.natAbs ∈ u.map Int.natAbs)
    (b : q ≠ 0) (lt : visitIndex p < visitIndex q) :
    0 < p ∧ p < q ∧
    (∀ k ∈ u.map visitIndex, visitIndex p < k → k < visitIndex q → False) ∧
    (∀ k, visitIndex p ≤ k → k ≤ visitIndex q → Remaining ws τ (τ u) k) := by
  have here (x : Int) (hx : x.natAbs ∈ u.map Int.natAbs) : visitIndex x ∈ u.map visitIndex := by
    obtain ⟨v,mv,e⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨_,mv,by simp [visitIndex,e]⟩
  obtain ⟨hp,hq,gap⟩ := pass.span (no_later nd m (here _ l)) (no_later nd m (here _ r)) lt b
  refine ⟨hp,by unfold visitIndex at lt;omega,fun k h d f => no_later nd m h (gap k d f),?_⟩
  intro k left right
  rcases Nat.eq_or_lt_of_le left with rfl|d
  · exact ⟨_,m,Nat.le_refl _,here _ l⟩
  rcases Nat.eq_or_lt_of_le right with rfl|f
  · exact ⟨_,m,Nat.le_refl _,here _ r⟩
  obtain ⟨w,t,wk,end'⟩ := gap k d f
  exact ⟨w,t,Nat.le_of_lt wk,end'⟩

end BurntLimit.Rate.Input
