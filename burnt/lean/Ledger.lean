import Fragments

/-!
Cost of reconciling two physical walks using only their proposed cuts
and contacts. Both orientations of a bond occur in the accounts.
Opening and later reinstalling the same bond is allowed.
-/

namespace BurntLimit

theorem Path.keeps_labels {xs ys : List Int} {n : Nat} (p : Path xs ys n) :
    (xs.map Int.natAbs).Perm (ys.map Int.natAbs) := by
  induction p with
  | done => exact .refl _
  | step a b _ _ ih =>
    refine List.Perm.trans ?_ ih
    simp only [flip, List.map_append, List.map_map, Function.comp_def,
      Int.natAbs_neg, List.map_reverse]
    exact (List.reverse_perm _).symm.append_right _

theorem Path.keeps_valid {xs ys : List Int} {n : Nat} (p : Path xs ys n)
    (v : Valid xs) : Valid ys := by
  induction p with
  | done => assumption
  | step _ _ _ _ ih => exact ih (valid_flip v)

theorem valid_of_labels {xs : List Int} {n : Nat}
    (h : (xs.map Int.natAbs).Perm (List.range' 1 n)) : Valid xs := by
  refine ⟨h.symm.nodup List.nodup_range', ?_⟩
  intro m
  have z := h.mem_iff.mp (List.mem_map_of_mem m)
  obtain ⟨i,_,e⟩ := List.mem_range'.mp z
  simp at e
  omega

namespace Ledger

abbrev Edges := List (Int × Int)

private def inWord (ys : List Int) (es : Edges) :=
  (es.filter (fun e => e ∈ bonds ys)).length

private theorem add (ys : List Int) (s t : Edges) :
    inWord ys (s ++ t) = inWord ys s + inWord ys t := by simp [inWord]

private theorem transport (ys : List Int) {s t : Edges} (p : s.Perm t) :
    inWord ys s = inWord ys t :=
  (p.filter _).length_eq

private theorem all (ys : List Int) : inWord ys (bonds ys) = (bonds ys).length := by
  unfold inWord
  rw [List.filter_eq_self.mpr (by simp)]

private theorem cap (ys : List Int) (s : Edges) : inWord ys s ≤ s.length :=
  List.length_filter_le _ _

private theorem snoc (p : List Int) (a b : Int) :
    directed (p ++ [a,b]) = directed (p ++ [a]) ++ [(a,b)] := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    cases p with
    | nil => rfl
    | cons d p =>
      simp only [List.cons_append, directed] at ih ⊢
      rw [ih]

private theorem both (xs ys : List Int) :
    inWord ys (directed (flip xs)) = inWord ys (directed xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      have t : flip (a::b::xs) = flip xs ++ [-b,-a] := by simp [flip]
      have r : flip (b::xs) = flip xs ++ [-b] := by simp [flip]
      have eq : (-b,-a) ∈ bonds ys ↔ (a,b) ∈ bonds ys :=
        ⟨fun h => by simpa using Fragments.swap h, Fragments.swap⟩
      rw [t, snoc, ← r, add, ih, directed]
      change _ = inWord ys ([(a,b)] ++ directed (b::xs))
      rw [add, Nat.add_comm]
      simp only [inWord, List.filter_cons, eq]
      split <;> rfl

theorem twice (xs ys : List Int) :
    ((bonds xs).filter (fun e => e ∈ bonds ys)).length = 2 * commonCount xs ys := by
  change inWord ys (directed xs ++ directed (flip xs)) = _
  rw [add, both, Nat.two_mul]
  rfl

/-- The intended bonds, except for an explicit list of losses, are
covered by the original bonds and the scheduled installations after
accounting for all opened cuts. This can be checked before either walk. -/
def Supplies (src : List Int) (cuts made wanted lost : Edges) : Prop :=
  ∃ spare : Edges, (bonds src ++ made ++ lost).Perm (cuts ++ wanted ++ spare)

variable {src dst xs ys : List Int} {cuts made wanted lost extras : Edges}

theorem Supplies.endpoints (s : Supplies src cuts made wanted lost)
    (run : (bonds dst ++ cuts).Perm (bonds src ++ made ++ extras)) :
    ∃ spare : Edges, (bonds dst ++ lost).Perm (wanted ++ spare) := by
  obtain ⟨rest,h⟩ := s
  refine ⟨rest ++ extras, List.perm_iff_count.mpr ?_⟩
  intro e
  have a := List.perm_iff_count.mp run e
  have b := List.perm_iff_count.mp h e
  simp only [List.count_append] at a b ⊢
  omega

/-- Every missing directed bond can be charged to a loss on one side.
The output counts each physical bond only once. -/
theorem surviving {lp lq sp sq : Edges}
    (p : (bonds xs ++ lp).Perm (wanted ++ sp))
    (q : (bonds ys ++ lq).Perm (wanted ++ sq)) :
    wanted.length ≤ 2 * commonCount xs ys + lp.length + lq.length := by
  have i := transport ys p
  have j := transport ys q
  have k := q.length_eq
  rw [List.length_append, List.length_append] at k
  rw [add, add] at i
  rw [add, add, all] at j
  have cnt : inWord ys (bonds xs) = 2 * commonCount xs ys := twice xs ys
  have := cap ys lp
  have := cap ys sq
  omega

/-- Reconstruct the common partition from the proposed adjacencies.
No assumption on the order or the signs at the two endpoints is needed. -/
theorem finish {u v : List Int} {i j k : Nat} {lp lq sp sq : Edges}
    (valid : Valid xs) (valid' : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (p : Path xs u i) (q : Path ys v j)
    (left : (bonds u ++ lp).Perm (wanted ++ sp))
    (right : (bonds v ++ lq).Perm (wanted ++ sq))
    (size : 2 * xs.length + lp.length + lq.length ≤ wanted.length + 2 * k) :
    Shared u v k := by
  have lab := p.keeps_labels.symm.trans (labels.trans q.keeps_labels)
  obtain ⟨ps,qs,a,b,perm,count⟩ :=
    shared_bonds (p.keeps_valid valid) (q.keeps_valid valid') lab
  have len := p.keeps_labels.length_eq
  simp only [List.length_map] at len
  have := surviving left right
  exact ⟨ps,qs,a,b,perm,by omega⟩

end Ledger
end BurntLimit
