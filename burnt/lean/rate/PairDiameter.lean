import Diameter

/-!
Sorting to the positive identity and connecting arbitrary pairs of
signed permutations have the same least uniform cost. The relabeling
associated to the target sends each positive index to its target
entry, and the opposite index to the opposite entry.
-/
namespace BurntLimit

def PairCovers (n b : Nat) : Prop :=
  ∀ xs ys : List Int, (xs.map Int.natAbs).Perm (List.range' 1 n) →
    (ys.map Int.natAbs).Perm (List.range' 1 n) →
    ∃ m, m ≤ b ∧ Path xs ys m

theorem Path.relabel {xs ys : List Int} {m : Nat} (p : Path xs ys m)
    (f : Int → Int) (opp : ∀ i, f (-i) = -f i) :
    Path (xs.map f) (ys.map f) m := by
  induction p with
  | done => exact .done _
  | step a b nonempty _ ih =>
    rw [List.map_append] at ih ⊢
    have commute : (flip a).map f = flip (a.map f) := by
      simp [flip,List.map_reverse,Function.comp_def,opp]
    rw [commute] at ih
    exact .step _ _ (by simpa using nonempty) ih

private def labelAt (ys : List Int) (i : Int) : Int :=
  if i = 0 then 0 else
    let j := ys[i.natAbs - 1]?.getD 0
    if i < 0 then -j else j

private theorem labelAt_neg (ys : List Int) (i : Int) :
    labelAt ys (-i) = -labelAt ys i := by
  by_cases zero : i = 0
  · simp [labelAt,zero]
  by_cases neg : i < 0
  · simp [labelAt,zero,neg,show ¬0 < i by omega]
  · simp [labelAt,zero,neg,show 0 < i by omega]

private theorem labelAt_sorted {ys : List Int} {n : Nat} (len : ys.length = n) :
    (sorted n).map (labelAt ys) = ys := by
  apply List.ext_getElem (by simp [sorted,len])
  intro i _ h
  simp [sorted,List.getElem_range',labelAt,List.getElem?_eq_getElem h,
    Nat.add_comm 1 i,show (i:Int)+1 ≠ 0 by omega,show ¬ (i:Int)+1 < 0 by omega,
    show ((i:Int)+1).natAbs = i+1 by omega]

/-- Pull a signed permutation back through the relabeling. At each
step remove one matching absolute label and choose its required sign. -/
private theorem pull_labels {xs zs : List Int} (f : Int → Int)
    (opp : ∀ i, f (-i) = -f i)
    (labels : (xs.map Int.natAbs).Perm ((zs.map f).map Int.natAbs)) :
    ∃ us : List Int, (us.map Int.natAbs).Perm (zs.map Int.natAbs) ∧ us.map f = xs := by
  induction xs generalizing zs with
  | nil =>
    have : zs = [] := by simpa using labels.symm.eq_nil
    exact ⟨[],by simp [this],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (labels.subset (.head _))
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hi
    have mid : (l ++ i :: r).Perm (i :: (l ++ r)) := List.perm_middle
    have split := labels.trans ((mid.map f).map Int.natAbs)
    simp only [List.map_cons,eq] at split
    obtain ⟨us,perm,rfl⟩ := ih split.cons_inv
    have prep := (perm.cons i.natAbs).trans (mid.map Int.natAbs).symm
    rcases Int.natAbs_eq_natAbs_iff.mp eq with same|neg
    · exact ⟨i :: us,prep,by simp [same]⟩
    · exact ⟨-i :: us,by simpa using prep,by simp [opp,neg]⟩

theorem pair_covers_iff (n b : Nat) : PairCovers n b ↔ Covers n b := by
  have idlabels : (sorted n).map Int.natAbs = List.range' 1 n := by
    simp [sorted,List.map_map,Function.comp_def]
  constructor
  · exact fun both xs labels => both xs (sorted n) labels (by rw [idlabels])
  intro sort xs ys left right
  have target := labelAt_sorted (ys := ys) (n := n) (by simpa using right.length_eq)
  obtain ⟨us,perm,eq⟩ := pull_labels (zs := sorted n) (labelAt ys) (labelAt_neg ys)
    (xs := xs) (by rw [target]; exact left.trans right.symm)
  rw [idlabels] at perm
  obtain ⟨m,le,path⟩ := sort us perm
  have renamed := path.relabel (labelAt ys) (labelAt_neg ys)
  rw [eq,target] at renamed
  exact ⟨m,le,renamed⟩

theorem pair_diameter (n : Nat) :
    PairCovers n (diameter n) ∧ ∀ k, PairCovers n k → diameter n ≤ k :=
  ⟨(pair_covers_iff n _).mpr (diameter_spec n).1,
   fun k h => (diameter_spec n).2 k ((pair_covers_iff n k).mp h)⟩

end BurntLimit
