import mean.MeanCatalog
import mean.MeanLive

/-!
# Every generated window is represented on its candidate board

Induct over births inside a block, then over blocks. At a setup the
chosen pivot predates every cut of the new rooted chain. Thus all
short paths from the top avoid it and no short circuit is created.
-/

namespace BurntMean.Named

open Names Families Coins Gaps

variable {zs : List State} {z : State} {i j k t a l s x : Nat}

theorem catalog_iterate (valid : ∀ z ∈ zs, Valid s z)
    (old : ∀ z ∈ zs, Catalog l z.word z.order z.board) (i : Nat) :
    ∀ z ∈ iterate s zs i, Catalog l z.word z.order z.board := by
  induction i with
  | zero => exact old
  | succ i ih =>
    intro z hz
    obtain ⟨w,hw,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    exact catalog_birth (valid_iterate valid i w hw) (List.mem_range.mp hu) (ih w hw)

theorem remote_iterate (valid : ∀ z ∈ zs, Valid s z) (lt : x < s) (i : Nat) :
    ∀ z ∈ iterate s zs i, Remote z.word z.order i x := by
  induction i with
  | zero =>
    intro z _ k ms size root
    have len : ms.length = 0 := by have := root.length; omega
    rw [List.length_eq_zero_iff.mp len]
    simp [labels]
  | succ i ih =>
    intro z hz
    obtain ⟨w,hw,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    exact remote_birth (valid_iterate valid i w hw) (List.mem_range.mp hu) (by omega) (ih w hw)

theorem pivot_available (valid : ∀ z ∈ zs, Valid s z)
    (hz : z ∈ iterate s zs l) (hx : x ∈ pivots s) :
    x ∈ z.order ∧ Away z.word l (z.order.idxOf x + 1) := by
  have h := valid_iterate valid l z hz
  obtain ⟨i,le,eq⟩ := List.mem_range'.mp hx
  simp only [Nat.one_mul] at eq
  have mem : x ∈ z.order := order_mem h.names (by omega) (by omega)
  exact ⟨mem,(remote_iterate valid (x := x) (by omega) l z hz).away
    (mem_draws.mp h.names).2.1 mem⟩

theorem catalog_output (hs : 0 < s) (a l j : Nat) :
    ∀ z ∈ output a s l j, Catalog l z.word z.order z.board := by
  induction j with
  | zero =>
    exact catalog_iterate (s := 1) (zs := [start]) (by simpa using valid_start)
      (by simpa using initial_catalog l) (s-1)
  | succ j ih =>
    intro z hz
    obtain ⟨w,hw,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    have valid := valid_output hs a l j
    obtain ⟨mem,away⟩ := pivot_available valid hw hx
    exact catalog_setup (valid_iterate valid l w hw) mem (catalog_iterate valid ih l w hw) away a _

theorem covered_of_catalog (h : Valid t z) (c : Catalog l z.word z.order z.board)
    (le : k ≤ l) : Covered t (k+1) z := by
  intro ms win
  exact ⟨labels z.order ms,c.ordinary le win,labels_draws h win,positions_labels h win⟩

theorem covered_output (hs : 0 < s) (le : k ≤ l) (hz : z ∈ output a s l j) :
    Covered (s+j*l) (k+1) z :=
  covered_of_catalog (valid_output hs a l j z hz) (catalog_output hs a l j z hz) le

theorem covered_iterate (hs : 0 < s) (le : k ≤ l)
    (hz : z ∈ iterate (s+j*l) (output a s l j) i) :
    Covered (s+j*l+i) (k+1) z :=
  covered_of_catalog (valid_iterate (valid_output hs a l j) i z hz)
    (catalog_iterate (valid_output hs a l j) (catalog_output hs a l j) i z hz) le

theorem noShort_output (hs : 0 < s) (hz : z ∈ output a s l j) :
    NoShort z.word l := (catalog_output hs a l j z hz).safe

theorem noShort_iterate (hs : 0 < s) (hz : z ∈ iterate (s+j*l) (output a s l j) i) :
    NoShort z.word l :=
  (catalog_iterate (valid_output hs a l j) (catalog_output hs a l j) i z hz).safe

end BurntMean.Named
