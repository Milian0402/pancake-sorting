import rate.LocalTests

/-!
Two consecutive tails in the same piece cannot both survive as senders.
The intervening sites may be arbitrarily numerous if none carries a tail.
-/
namespace BurntLimit.Rate.Input
open Phases Incidences Dependencies

variable {b : Dependencies.Board} {ps : List Piece} {keep : List Nat} {h x y i j : Nat}

/-- If every consecutive pair fits in one piece, the entire interval
fits in the piece containing its first site. -/
theorem fit_interval (lt : x < y) (fits : ∀ z, x ≤ z → z < y → Fit ps z 2) :
    Fit ps x (y + 1 - x) := by
  induction ps generalizing x y with
  | nil => exact False.elim (fits x (Nat.le_refl _) lt)
  | cons p ps ih =>
    rw [Fit]
    split
    · by_cases inside : y < p.length
      · omega
      have edge := fits (p.length - 1) (by omega) (by omega)
      rw [Fit,if_pos (by omega)] at edge
      omega
    · have eq : y + 1 - x = (y - p.length) + 1 - (x - p.length) := by omega
      rw [eq]
      apply ih (by omega)
      intro z l r
      have pair := fits (p.length + z) (by omega) (by omega)
      rw [Fit,if_neg (by omega),Nat.add_sub_cancel_left] at pair
      exact pair

theorem spaced (ok : Sound b keep h) (sep : Dependencies.Separated b ps keep)
    (l : i ∈ keep) (r : j ∈ keep) (a : At b x (tailSlot b.d i))
    (c : At b y (tailSlot b.d j)) (lt : x < y)
    (fits : ∀ z, x ≤ z → z < y → Fit ps z 2)
    (empty : ∀ z, x < z → z < y → ¬ Dependencies.Has b z) : False := by
  obtain ⟨p,hp,left⟩ := a
  obtain ⟨q,hq,right⟩ := c
  obtain ⟨lx,ex⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨ly,ey⟩ := List.getElem?_eq_some_iff.mp hq
  let mid := (b.vs.drop (x+1)).take (y-(x+1))
  have clear : mid.flatten.filterMap (tail b.d) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro s ms
    obtain ⟨site,m,hit⟩ := List.mem_flatten.mp ms
    obtain ⟨k,lk,eq⟩ := List.mem_iff_getElem.mp m
    unfold mid at lk eq
    rw [List.getElem_take,List.getElem_drop] at eq
    rw [List.length_take,List.length_drop] at lk
    cases t : tail b.d s with
    | none => rfl
    | some u =>
      rw [tail_inj t] at hit
      have whereAt : b.vs[x+1+k]? = some site := by
        rw [List.getElem?_eq_getElem (by omega),eq]
      exact (empty _ (by omega) (by omega) ⟨u,site,whereAt,hit⟩).elim
  apply Dependencies.spaced sep l r (single ok l hp left) (single ok r hq right)
    mid clear (x := x)
  · have size : (p :: mid ++ [q]).length = y + 1 - x := by
      simp only [mid,List.length_append,List.length_cons,List.length_nil,List.length_take,
        List.length_drop]
      omega
    rw [size]
    exact fit_interval lt fits
  have split : b.vs.drop (x+1) = mid ++ b.vs.drop y := by
    have eq := List.take_append_drop (y-(x+1)) (b.vs.drop (x+1))
    rw [List.drop_drop,show x+1+(y-(x+1)) = y by omega] at eq
    exact eq.symm
  rw [List.drop_eq_getElem_cons lx,ex,split,List.drop_eq_getElem_cons ly,ey]
  exact ⟨b.vs.drop (y+1),by simp⟩

end BurntLimit.Rate.Input
