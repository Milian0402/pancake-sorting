import Pairing
import Branches

/-!
Cost of omissions in both signed coordinates. Once a contact is omitted
there may be more path ends. Every endpoint that has lost a role is an
initial piece end on at least one side.
-/
namespace BurntLimit.Payment
open Pairing

abbrev Columns := List (List (Nat → Int))

variable {columns : Columns}
    {i H left right g : Nat}

private theorem one_sign (keep : Nat → Bool) (f : Nat → Bool) (c : List Nat) :
    (total (c.filter keep) (fun x => sign (f x))).natAbs + (c.filter keep).length ≤
      (total c (fun x => sign (f x))).natAbs + c.length := by
  let s := fun x => sign (f x)
  have change (xs : List Nat) :
      (total (xs.filter keep) s - total xs s).natAbs + (xs.filter keep).length ≤ xs.length := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      have si : s x = 1 ∨ s x = -1 := by unfold s sign; split <;> simp
      unfold total at ih
      cases h : keep x <;> simp [h,total] <;> omega
  have a := change c
  have b := Int.natAbs_add_le (total (c.filter keep) s - total c s) (total c s)
  rw [Int.sub_add_cancel] at b
  change (total (c.filter keep) s).natAbs + _ ≤ (total c s).natAbs + _
  omega

theorem after_filter (r : Roles) (keep : Nat → Bool) (cs : List (List Nat)) :
    loss r (cs.map (List.filter keep)) + 2*(cs.map (List.filter keep)).flatten.length ≤
      loss r cs + 2*cs.flatten.length := by
  induction cs with
  | nil => simp [loss]
  | cons c cs ih =>
    have a := one_sign keep (fun x => (r x).1) c
    have b := one_sign keep (fun x => (r x).2) c
    simp only [loss,List.map_cons,List.sum_cons,gap,List.flatten_cons,List.length_append] at ih ⊢
    omega

private theorem coordinate_size (r : Roles) (cs : List (List Nat)) :
    (coordinates r cs).length = 2*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold coordinates at ih ⊢
    rw [List.flatMap_cons,List.length_append,ih]
    simp
    omega

/-- Index the two ends of each final common path. The row tables
describe both coordinates before omissions. A surviving endpoint
keeps both roles. Any other end must occur on an initial piece. -/
structure Table (columns : Columns) (i H left right g : Nat) where
  a : Frame
  b : Frame
  roles : Roles
  before : List (List Nat)
  once : before.flatten.Nodup
  inside : before.flatten ⊆ List.range (2*H)
  sums : (columns.map (fun c => signal c i)).Perm (coordinates roles before)
  live : Nat → Bool
  startA : Nat → Nat
  startB : Nat → Nat
  covers : ∀ x < 2*H, (x ∈ before.flatten ∧ live x = true) ∨
    (∃ j < 2*left, startA j = x) ∨ (∃ j < 2*right, startB j = x)

namespace Table
variable (t : Table columns i H left right g)

def cells := t.before.map (List.filter t.live)
def joins := (greedy t.roles (obstacles t.a.side t.b.side g) t.cells).1

theorem unique : t.cells.flatten.Nodup := by
  rw [cells,← List.filter_flatten]
  exact t.once.filter _

theorem uncovered : 2*H ≤ t.cells.flatten.length + 2*left + 2*right := by
  have sub : List.range (2*H) ⊆ t.cells.flatten ++ (List.range (2*left)).map t.startA ++
      (List.range (2*right)).map t.startB := by
    intro x m
    rw [cells,← List.filter_flatten]
    rcases t.covers x (List.mem_range.mp m) with a|⟨j,hj,e⟩|⟨j,hj,e⟩
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_filter.mpr a))))
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,e⟩))))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,e⟩))
  simpa only [List.length_range,List.length_append,List.length_map] using
    Tiles.Branches.length_le List.nodup_range sub

theorem discrepancy : loss t.roles t.cells ≤ delta columns i + 4*(left+right) := by
  have a := Tiles.Branches.length_le t.once t.inside
  rw [List.length_range] at a
  have b := t.uncovered
  unfold cells at b ⊢
  have c := after_filter t.roles t.live t.before
  rw [loss_eq_delta _ _ _ _ t.sums] at c
  omega

theorem count :
    Built t.roles (obstacles t.a.side t.b.side g) t.cells t.joins ∧ (ends t.joins).Nodup ∧
    2*H ≤ 2*t.joins.length + 6*(left+right) + delta columns i + 16*5^g*columns.length := by
  obtain ⟨valid,nd,bound⟩ := join_count_with_error t.a.side t.b.side g H left right t.unique
    t.uncovered columns i _ t.discrepancy
  have size := t.sums.length_eq
  rw [List.length_map,coordinate_size] at size
  have c : t.cells.length ≤ columns.length := by
    rw [cells,List.length_map]
    omega
  have := Nat.mul_le_mul_left (16*5^g) c
  refine ⟨valid,nd,?_⟩
  unfold joins
  omega

end Table

end BurntLimit.Payment
