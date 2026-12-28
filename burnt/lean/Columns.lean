import Sorting

/-!
Physical execution of signed columns.

A signed prefix schedule can act on words of arbitrary lengths in place
of individual symbols. We also give the explicit two-band instance of
batch execution. Two adjacent columns supply their rows in opposite
orders. Any words between consecutive cuts may move as units. In each
round the two new prefix reversals install one specified contact.
-/

namespace BurntLimit

/-- Substitution commutes with turning over a whole word. -/
theorem expand_flip (f : Int → List Int) (turn : ∀ i, f (-i) = flip (f i)) (p : List Int) :
    (flip p).flatMap f = flip (p.flatMap f) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have step : flip (a :: p) = flip p ++ [-a] := by simp [flip]
    rw [step, List.flatMap_append, ih]
    simp only [List.flatMap_cons, turn, List.flatMap_nil, List.append_nil, flip_append]

/-- Lift a signed schedule, skipping flips whose entire prefix expands to
the empty word. In particular a gap symbol may be empty. -/
theorem Path.expand_le {xs ys : List Int} {m : Nat} (p : Path xs ys m)
    (f : Int → List Int) (turn : ∀ i, f (-i) = flip (f i)) :
    ∃ k, k ≤ m ∧ Path (xs.flatMap f) (ys.flatMap f) k := by
  induction p with
  | done => exact ⟨0, Nat.le_refl _, .done _⟩
  | step a b _ _ ih =>
    obtain ⟨k, hk, q⟩ := ih
    rw [List.flatMap_append, expand_flip f turn] at q
    rw [List.flatMap_append]
    by_cases h : a.flatMap f = []
    · rw [h] at q ⊢
      exact ⟨k, by omega, q⟩
    · exact ⟨k + 1, by omega, .step _ _ h q⟩

/-- Nonempty images retain the exact number of visits. -/
theorem Path.expand {xs ys : List Int} {m : Nat} (p : Path xs ys m)
    (f : Int → List Int) (turn : ∀ i, f (-i) = flip (f i)) (live : ∀ i, f i ≠ []) :
    Path (xs.flatMap f) (ys.flatMap f) m := by
  induction p with
  | done => exact .done _
  | step a b used _ ih =>
    rw [List.flatMap_append, expand_flip f turn] at ih
    rw [List.flatMap_append]
    have ne : a.flatMap f ≠ [] := by
      intro h
      cases a with
      | nil => contradiction
      | cons x t => exact live x (List.flatMap_eq_nil_iff.mp h x (List.mem_cons_self ..))
    exact .step _ _ ne ih

namespace Columns

/-- The cuts are a|b and c|d in physical order. The intended join is a|d.
Unmarked material immediately after a band can be included in b or d. -/
structure Row where
  a : List Int
  b : List Int
  c : List Int
  d : List Int
  first : a ≠ []
  second : c ≠ []

def left : List Row → List Int
  | [] => []
  | r :: rs => left rs ++ r.a ++ r.b

def right : List Row → List Int
  | [] => []
  | r :: rs => r.c ++ r.d ++ right rs

/-- Each row contributes its joined word and two unattached pieces. -/
def products : List Row → List (List Int)
  | [] => []
  | r :: rs => (r.a ++ r.d) :: r.b :: r.c :: products rs

/-- The moving gaps to the left, between and to the right of the bands
are arbitrary words. Neither visit touches the interior of a gap. -/
theorem two_visits (r : Row) (u v w : List Int) :
    Path (u ++ r.a ++ r.b ++ v ++ r.c ++ r.d ++ w)
      (flip r.c ++ flip v ++ flip r.b ++ u ++ r.a ++ r.d ++ w) 2 := by
  let p := u ++ r.a
  let q := flip p ++ r.b ++ v ++ r.c
  have hp : p ≠ [] := by simp [p, r.first]
  have hq : q ≠ [] := by simp [q, r.second]
  have out : Path (q ++ (r.d ++ w)) (flip q ++ (r.d ++ w)) 1 :=
    .step q _ hq (.done _)
  have link : Path (flip p ++ (r.b ++ v ++ r.c ++ r.d ++ w))
      (flip q ++ (r.d ++ w)) 1 := by
    simpa only [q, List.append_assoc] using out
  have run := Path.step p (r.b ++ v ++ r.c ++ r.d ++ w) hp link
  simpa only [q, p, flip_append, flip_flip, List.append_assoc] using run

/-- Install all a|d contacts. The front list keeps pieces from previous
visits separate. The most recent join is the gap for the next pair. -/
theorem run (rows : List Row) (front : List (List Int)) (gap tail : List Int) :
    ∃ zs : List (List Int),
      (zs.map blockKey).Perm ((front ++ gap :: tail :: products rows).map blockKey) ∧
      Path (front.flatten ++ left rows ++ gap ++ right rows ++ tail)
        zs.flatten (2 * rows.length) := by
  induction rows generalizing front gap with
  | nil =>
    refine ⟨front ++ [gap, tail], .refl _, ?_⟩
    simp only [left, right, List.append_nil, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.length_nil, Nat.mul_zero, List.append_assoc]
    exact .done _
  | cons r rs ih =>
    let front' := flip r.c :: flip gap :: flip r.b :: front
    obtain ⟨zs, perm, later⟩ := ih front' (r.a ++ r.d)
    refine ⟨zs, perm.trans ?_, ?_⟩
    · apply List.perm_iff_count.mpr
      intro x
      simp only [front', products, List.map_append, List.map_cons, blockKey_flip,
        List.count_append, List.count_cons]
      omega
    · have step := two_visits r (front.flatten ++ left rs) gap (right rs ++ tail)
      have step' : Path (front.flatten ++ left (r :: rs) ++ gap ++ right (r :: rs) ++ tail)
          (front'.flatten ++ left rs ++ (r.a ++ r.d) ++ right rs ++ tail) 2 := by
        simpa only [front', left, right, List.flatten_cons, List.append_assoc] using step
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
      exact step'.trans later

/-- Preparing two correctly ordered columns in arbitrary order and
orientation costs at most six flips, independently of the batch size. -/
theorem batch (rows : List Row) {cols : List (List Int)}
    (h : (cols.map blockKey).Perm ([left rows, right rows].map blockKey)) :
    ∃ zs : List (List Int), ∃ m, m ≤ 6 + 2 * rows.length ∧
      (zs.map blockKey).Perm ((products rows).map blockKey) ∧
      Path cols.flatten zs.flatten m := by
  obtain ⟨i, hi, prep⟩ := reorder_blocks h
  obtain ⟨ys, perm, path⟩ := run rows [] [] []
  obtain ⟨zs, good, same⟩ : ∃ zs : List (List Int),
      (zs.map blockKey).Perm ((products rows).map blockKey) ∧ zs.flatten = ys.flatten := by
    simp only [List.nil_append, List.map_cons] at perm
    have strip (us vs : List (List Int))
        (e : (us.map blockKey).Perm (blockKey [] :: vs.map blockKey)) :
        ∃ ws : List (List Int), (ws.map blockKey).Perm (vs.map blockKey) ∧
          ws.flatten = us.flatten := by
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp (e.mem_iff.mpr (List.mem_cons_self ..))
      have empty : x = [] := by simpa [blockKey_eq, flip] using eq
      subst x
      obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hx
      rw [List.map_append, List.map_cons] at e
      refine ⟨a ++ b, ?_, by simp⟩
      rw [List.map_append]
      exact (List.perm_middle.symm.trans e).cons_inv
    obtain ⟨ws, a, b⟩ := strip ys ([] :: products rows) perm
    obtain ⟨zs, c, d⟩ := strip ws (products rows) a
    exact ⟨zs, c, d.trans b⟩
  refine ⟨zs, i + 2 * rows.length, Nat.add_le_add_right hi _, good, ?_⟩
  rw [same]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at prep
  simp only [List.flatten_nil, List.nil_append, List.append_nil] at path
  exact prep.trans path

end Columns
end BurntLimit
