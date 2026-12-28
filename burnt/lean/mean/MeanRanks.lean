import mean.MeanCoins
import mean.MeanSplit

/-!
# Tracking marked cuts through physical splits

A signed letter x displays exterior slots x and −x. A cut joins
the second slot of the letter above it to the first slot below it.
When a rank is split, identify every old slot with the corresponding
external slot. A mark records a rank and the side of the chosen slot.
-/
namespace BurntMean.Coins
open Split BurntLimit

def relabel (i : Nat) (x : Int) :=
  if x.natAbs = i then first x else bump i x

private def entry (w : List Int) (k : Nat) := (w[k]?).getD 0

def display (w : List Int) (m : Mark) :=
  if m.2 then (-entry w (m.1-1),entry w m.1)
  else (entry w m.1,-entry w (m.1-1))

theorem relabel_injective {i : Nat} (hi : 0 < i) {x y : Int} (h : relabel i x = relabel i y) :
    x = y := by
  unfold relabel first bump at h
  repeat' first | omega | split at h

variable {l r : List Int} {a : Int} {i : Nat}

private theorem before (miss : a.natAbs ∉ l.map Int.natAbs) (hi : i ≤ l.length) :
    entry (l.map (bump a.natAbs) ++ [first a]) i =
      relabel a.natAbs (entry (l ++ a :: r) i) := by
  unfold entry
  rcases Nat.eq_or_lt_of_le hi with e|e
  · rw [e,List.getElem?_append_right (by simp),List.getElem?_append_right (by omega)]
    simp [relabel]
  · rw [List.getElem?_append_left (by simpa using e),List.getElem?_append_left e,
        List.getElem?_map,List.getElem?_eq_getElem e]
    have ne : l[i].natAbs ≠ a.natAbs :=
      fun eq => miss (List.mem_map.mpr ⟨_,List.getElem_mem e,eq⟩)
    simp [relabel,ne]

private theorem after (miss : a.natAbs ∉ r.map Int.natAbs) (pos : 0 < a.natAbs)
    (lo : l.length ≤ i) (hi : i < (l ++ a :: r).length) :
    -entry (second a :: r.map (bump a.natAbs)) (i-l.length) =
      relabel a.natAbs (-entry (l ++ a :: r) i) := by
  unfold entry
  rw [List.getElem?_append_right lo]
  rcases Nat.eq_or_lt_of_le lo with e|e
  · rw [e,Nat.sub_self]
    simp [relabel,first,second]
    repeat' first | omega | split
  · have ge : i-l.length = i-l.length-1+1 := by omega
    have mid : i-l.length-1 < r.length := by simp at hi; omega
    rw [ge,List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_map,
      List.getElem?_eq_getElem mid]
    have ne : r[i-l.length-1].natAbs ≠ a.natAbs :=
      fun eq => miss (List.mem_map.mpr ⟨_,List.getElem_mem mid,eq⟩)
    simp [relabel,ne,bump]
    repeat' first | omega | split

private theorem within {p s : List Int} {j : Nat} (sum : j + i + 1 = p.length) :
    entry (BurntLimit.flip p ++ s) j = -entry p i := by
  unfold entry BurntLimit.flip
  rw [List.getElem?_append_left (by simp; omega),List.getElem?_map,List.getElem?_reverse' sum]
  cases p[i]? <;> simp

private theorem beyond {p s : List Int} {j : Nat} (sum : p.length + i = j) :
    entry (BurntLimit.flip p ++ s) j = entry s i := by
  unfold entry BurntLimit.flip
  rw [List.getElem?_append_right (by simp; omega)]
  simp [← sum]


private theorem commute {x : Int} (ne : x.natAbs ≠ i) :
    relabel i (-x) = -relabel i x := by
  simp [relabel,ne,bump]
  repeat' first | omega | split

/-- The signed rank update is exactly the change in the two slots of
a cut during the split. In particular an old cut survives, with the
designated slot on the side predicted by the Boolean coordinate. -/
theorem physical_step {n : Nat} (h : l ++ a :: r ∈ sample n)
    (lo : 1 ≤ i) (hi : i < n) (s : Bool) :
    display (splitStep l a r) (step (l.length+1) (i,s)) =
      Prod.map (relabel a.natAbs) (relabel a.natAbs) (display (l ++ a :: r) (i,s)) := by
  have labels := mem_sample.mp h
  have len : (l ++ a :: r).length = n := by simpa using labels.length_eq
  have nd := labels.symm.nodup List.nodup_range'
  simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at nd
  have miss : a.natAbs ∉ l.map Int.natAbs := fun m => nd.2.2 _ m _ (.head _) rfl
  have no : a.natAbs ∉ r.map Int.natAbs := nd.2.1.1
  have pos : 0 < a.natAbs := by
    obtain ⟨_,_,_⟩ := List.mem_range'.mp (labels.subset (show a.natAbs ∈
      (l ++ a :: r).map Int.natAbs by simp))
    omega
  let p := l.map (bump a.natAbs) ++ [first a]
  let z := second a :: r.map (bump a.natAbs)
  have plen : p.length = l.length + 1 := by simp [p]
  have shape : splitStep l a r = BurntLimit.flip p ++ z := rfl
  by_cases inside : i < l.length+1
  · have prev : (entry (l ++ a :: r) (i-1)).natAbs ≠ a.natAbs := by
      have m : i-1 < l.length := by omega
      rw [entry,List.getElem?_append_left m,List.getElem?_eq_getElem m]
      exact fun e => miss (List.mem_map.mpr ⟨_,List.getElem_mem m,e⟩)
    have x : -entry (splitStep l a r) (l.length+1-i-1) =
        relabel a.natAbs (entry (l ++ a :: r) i) := by
      rw [shape,within (i := i) (by omega),Int.neg_neg]
      exact before miss (by omega)
    have y : entry (splitStep l a r) (l.length+1-i) =
        relabel a.natAbs (-entry (l ++ a :: r) (i-1)) := by
      rw [shape,within (i := i-1) (by omega),commute prev]
      exact congrArg Neg.neg (before miss (by omega))
    cases s <;> simp [display,step,inside,x,y]
  · have next : (entry (l ++ a :: r) i).natAbs ≠ a.natAbs := by
      have m : i-l.length-1 < r.length := by simp at len; omega
      rw [entry,List.getElem?_append_right (by omega),
        show i-l.length = i-l.length-1+1 by omega,List.getElem?_cons_succ,
        List.getElem?_eq_getElem m]
      exact fun e => no (List.mem_map.mpr ⟨_,List.getElem_mem m,e⟩)
    have x : -entry (splitStep l a r) i =
        relabel a.natAbs (-entry (l ++ a :: r) (i-1)) := by
      rw [shape,beyond (i := i-1-l.length) (by omega)]
      exact after no pos (by omega) (by omega)
    have y : entry (splitStep l a r) (i+1) =
        relabel a.natAbs (entry (l ++ a :: r) i) := by
      rw [shape,beyond (i := i-l.length) (by omega)]
      have f := after (l := l) (i := i) no pos (by omega) (by omega)
      rw [commute next] at f
      exact Int.neg_inj.mp f
    cases s <;> simp [display,step,inside,x,y]


theorem fresh_cut {n : Nat} (h : l ++ a :: r ∈ sample n) :
    display (splitStep l a r) (l.length+1,true) =
      (relabel a.natAbs ((l ++ a :: r).headD 0), second a) := by
  have nd := (mem_sample.mp h).symm.nodup List.nodup_range'
  simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at nd
  have miss : a.natAbs ∉ l.map Int.natAbs := fun m => nd.2.2 _ m _ (.head _) rfl
  let p := l.map (bump a.natAbs) ++ [first a]
  let z := second a :: r.map (bump a.natAbs)
  have plen : p.length = l.length + 1 := by simp [p]
  have shape : splitStep l a r = BurntLimit.flip p ++ z := rfl
  have head (w : List Int) : entry w 0 = w.headD 0 := by cases w <;> rfl
  change (-entry (splitStep l a r) (l.length+1-1),entry (splitStep l a r) (l.length+1)) = _
  rw [shape,within (i := 0) (by omega),Int.neg_neg,beyond (i := 0) (by omega),
    ← head]
  exact Prod.ext (before miss (Nat.zero_le _)) rfl

def setupMark (j : Nat) (m : Mark) : Mark :=
  if m.1 < j then (j - m.1,!m.2) else m

/-- A setup flip preserves every cut other than its own boundary.
At the boundary the old cut is lost, so the formula for that rank
is only used for formal tracking. -/
theorem physical_setup {p s : List Int} (lo : 1 ≤ i) (ne : i ≠ p.length) (x : Bool) :
    display (BurntLimit.flip p ++ s) (setupMark p.length (i,x)) = display (p ++ s) (i,x) := by
  by_cases h : i < p.length
  · have prev : entry (p ++ s) (i-1) = entry p (i-1) := by
      rw [entry,List.getElem?_append_left (by omega)]
      rfl
    have curr : entry (p ++ s) i = entry p i := by
      rw [entry,List.getElem?_append_left h]
      rfl
    have left := within (p := p) (s := s) (j := p.length - i - 1) (i := i) (by omega)
    have right := within (p := p) (s := s) (j := p.length - i) (i := i-1) (by omega)
    cases x <;> simp [display,setupMark,h,prev,curr,left,right]
  · have outside (k : Nat) (big : p.length ≤ k) :
        entry (BurntLimit.flip p ++ s) k = entry (p ++ s) k := by
      rw [beyond (i := k - p.length) (by omega)]
      unfold entry
      rw [List.getElem?_append_right big]
    cases x <;> simp [display,setupMark,h,outside i (by omega),outside (i-1) (by omega)]

end BurntMean.Coins
