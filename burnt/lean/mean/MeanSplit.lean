import mean.MeanDistance
import Columns
import Ledger

/-!
# A reversible step for generating signed stacks

Split one item into two neighbors in target order and turn the prefix
through the first child. The new top determines the two children, and
the position of the second child recovers the length of that prefix.
-/

namespace BurntMean

open BurntLimit

namespace Split

/-- Leave a space above rank i. -/
def bump (i : Nat) (x : Int) :=
  if x.natAbs ≤ i then x else if x < 0 then x-1 else x+1

def first (x : Int) := if x < 0 then x-1 else x

def second (x : Int) := first x + 1

/-- In a negative item the higher absolute rank comes first. -/
def pair (i : Nat) (x : Int) : List Int :=
  if x.natAbs = i then [first x,second x] else [bump i x]

theorem pair_turn {i : Nat} (hi : 0 < i) (x : Int) :
    pair i (-x) = BurntLimit.flip (pair i x) := by
  simp only [pair,Int.natAbs_neg]
  split
  · simp [BurntLimit.flip,second,first]
    split <;> split <;> omega
  · simp [BurntLimit.flip,bump]
    repeat' first | omega | split

theorem pair_nonempty (i : Nat) (x : Int) : pair i x ≠ [] := by
  unfold pair
  split <;> simp

theorem avoid (i : Nat) (w : List Int) (miss : i ∉ w.map Int.natAbs) :
    w.flatMap (pair i) = w.map (bump i) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    rw [List.flatMap_cons, ih miss.2, pair, if_neg (Ne.symm miss.1)]
    rfl

theorem here (l : List Int) (a : Int) (r : List Int)
    (nd : ((l ++ a :: r).map Int.natAbs).Nodup) :
    (l ++ a :: r).flatMap (pair a.natAbs) =
      (l.map (bump a.natAbs) ++ [first a]) ++ second a :: r.map (bump a.natAbs) := by
  simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at nd
  have miss : a.natAbs ∉ l.map Int.natAbs := fun h => nd.2.2 _ h _ (.head _) rfl
  rw [List.flatMap_append,avoid _ _ miss,List.flatMap_cons,avoid _ _ nd.2.1.1]
  simp [pair]

theorem target_succ (n : Nat) : sorted (n+1) = sorted n ++ [Int.ofNat (n+1)] := by
  simp [sorted,List.range'_1_concat, Nat.add_comm]

theorem target_abs (n : Nat) : (sorted n).map Int.natAbs = List.range' 1 n := by
  simp [sorted,List.map_map,Function.comp_def]

theorem target_fixed (n : Nat) : (sorted n).flatMap (pair (n+1)) = sorted n := by
  have miss : n+1 ∉ (sorted n).map Int.natAbs := by
    rw [target_abs]
    rintro mem
    obtain ⟨j,hj,e⟩ := List.mem_range'.mp mem
    omega
  rw [avoid _ _ miss]
  suffices h : (sorted n).map (bump (n+1)) = (sorted n).map id by simpa using h
  apply List.map_inj_left.mpr
  intro x m
  have mem := List.mem_map_of_mem (f := Int.natAbs) m
  rw [target_abs] at mem
  obtain ⟨j,hj,e⟩ := List.mem_range'.mp mem
  rw [bump, if_pos (by omega)]
  rfl

theorem target {n i : Nat} (hi : 0 < i) (le : i ≤ n) :
    (sorted n).flatMap (pair i) = sorted (n+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [target_succ n, List.flatMap_append, List.flatMap_singleton]
    by_cases eq : i = n+1
    · subst i
      rw [target_fixed,target_succ (n+1),target_succ n]
      simp [pair,second,first, show ((n:Int)+1).natAbs = n+1 by omega,
        show ¬ (n:Int)+1 < 0 by omega]
    · have bound : i ≤ n := by omega
      rw [ih bound,target_succ (n+1)]
      simp [pair, bump, show ((n:Int)+1).natAbs = n+1 by omega,
        show ¬ (n:Int)+1 < 0 by omega, Ne.symm eq, show ¬ n+1 ≤ i by omega]

theorem bump_injective (i : Nat) (a b : Int) (e : bump i a = bump i b) : a = b := by
  unfold bump at e
  repeat' first | omega | split at e

private theorem position (l r : List Int) (x : Int)
    (nd : ((l ++ x :: r).map Int.natAbs).Nodup) :
    ((l ++ x :: r).map Int.natAbs).idxOf x.natAbs = l.length := by
  simp only [List.map_append,List.map_cons,List.nodup_append] at nd
  have miss : x.natAbs ∉ l.map Int.natAbs := fun h => nd.2.2 _ h _ (.head _) rfl
  rw [List.map_append,List.map_cons,List.idxOf_append,if_neg miss,List.idxOf_cons_self,
      Nat.zero_add,List.length_map]

theorem delimiter {l r s t : List Int} {x : Int}
    (nd : ((l ++ x :: r).map Int.natAbs).Nodup)
    (eq : l ++ x :: r = s ++ x :: t) : l = s ∧ r = t := by
  have len := position _ _ _ nd
  rw [eq] at nd len
  rw [position _ _ _ nd] at len
  obtain ⟨e,f⟩ := List.append_inj eq len.symm
  exact ⟨e,(List.cons.inj f).2⟩

end Split

open Split

def splitStep (l : List Int) (a : Int) (r : List Int) : List Int :=
  BurntLimit.flip (l.map (bump a.natAbs) ++ [first a]) ++ second a :: r.map (bump a.natAbs)

variable {n m : Nat} {l r s t : List Int} {a b : Int}

theorem split_path (p : Path (l ++ a :: r) (sorted n) m) :
    Path (splitStep l a r) (sorted (n+1)) (m+1) := by
  have labels := p.keeps_labels
  rw [target_abs] at labels
  have nd := labels.symm.nodup List.nodup_range'
  have ha : a.natAbs ∈ (l ++ a :: r).map Int.natAbs := by simp
  obtain ⟨j,hj,e⟩ := List.mem_range'.mp (labels.subset ha)
  have hi : 0 < a.natAbs := by omega
  have le : a.natAbs ≤ n := by omega
  have lifted := p.expand (pair a.natAbs) (pair_turn hi) (pair_nonempty _)
  rw [here l a r nd, target hi le] at lifted
  apply Path.step _ _ (by simp [BurntLimit.flip])
  rw [BurntLimit.flip_flip]
  exact lifted

theorem split_sample (hx : l ++ a :: r ∈ sample n) :
    splitStep l a r ∈ sample (n+1) := by
  apply mem_sample.mpr
  have labels := (split_path (distance_spec hx).1).keeps_labels
  rwa [target_abs] at labels

theorem split_distance (hx : l ++ a :: r ∈ sample n) :
    distance (splitStep l a r) ≤ distance (l ++ a :: r)+1 :=
  (distance_spec (split_sample hx)).2 _ (split_path (distance_spec hx).1)

theorem split_shape (l : List Int) (a : Int) (r : List Int) :
    splitStep l a r = -first a :: (BurntLimit.flip (l.map (bump a.natAbs)) ++
        second a :: r.map (bump a.natAbs)) := by
  rw [splitStep,flip_append]
  rfl

/-- The output uniquely determines both the old stack and the chosen position. -/
theorem split_injective (hx : l ++ a :: r ∈ sample n) (_hy : s ++ b :: t ∈ sample n)
    (e : splitStep l a r = splitStep s b t) : l = s ∧ a = b ∧ r = t := by
  have nd := (mem_sample.mp (split_sample hx)).symm.nodup List.nodup_range'
  rw [split_shape] at nd
  rw [split_shape,split_shape,List.cons.injEq] at e
  have h := e.1
  have eq : a = b := by unfold first at h; split at h <;> split at h <;> omega
  subst b
  rw [List.map_cons, List.nodup_cons] at nd
  obtain ⟨left,right⟩ := delimiter nd.2 e.2
  have old := congrArg BurntLimit.flip left
  rw [BurntLimit.flip_flip, BurntLimit.flip_flip] at old
  exact ⟨(List.map_inj_right (bump_injective _)).mp old,rfl,
    (List.map_inj_right (bump_injective _)).mp right⟩

end BurntMean
