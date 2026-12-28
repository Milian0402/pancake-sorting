import Process
import Lane

/-! Initial density comes from the signed orders of the actual pieces.
Orders are rank vectors in fixed piece indexing. Different vectors label
different states, even if some piece words happen to coincide. -/
namespace BurntLimit.Runs
open Boxes Completions Centers.Projection Batching Tiles Ledger

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (c : Nat)
    (e : ∀ i ∈ xs, (f i).length = c) : (xs.flatMap f).length = xs.length*c := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.flatMap_cons, List.length_append, e i (.head _),
      ih (fun j m => e j (.tail _ m)), List.length_cons, Nat.succ_mul, Nat.add_comm]

private def orders : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, rs => rs.flatMap fun i => (orders k (rs.erase i)).map (i :: ·)

private theorem orders_count {k : Nat} {rs : List Nat} (h : rs.length = k) :
    (orders k rs).length = fac k := by
  induction k generalizing rs with
  | zero => rfl
  | succ k ih =>
    rw [orders, fac, ← h]
    apply flat_length
    intro i m
    rw [List.length_map, ih (by rw [List.length_erase_of_mem m, h, Nat.succ_sub_one])]

private theorem orders_distinct (k : Nat) {rs : List Nat} (d : rs.Nodup) :
    (orders k rs).Nodup := by
  induction k generalizing rs with
  | zero => simp [orders]
  | succ k ih =>
    rw [orders]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun _ne e => _ne (List.cons.inj e).2) (ih (d.erase i)))
    · apply List.Pairwise.imp _ d
      intro i j ne x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fun e => ne (List.cons.inj e).1

private theorem mem_orders {k : Nat} {rs xs : List Nat} (h : rs.length = k) :
    xs ∈ orders k rs ↔ xs.Perm rs := by
  induction k generalizing rs xs with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero h]
    simp [orders]
  | succ k ih =>
    rw [orders, List.mem_flatMap]
    constructor
    · rintro ⟨i,m,hx⟩
      obtain ⟨ys,my,rfl⟩ := List.mem_map.mp hx
      have e : (rs.erase i).length = k := by rw [List.length_erase_of_mem m, h, Nat.succ_sub_one]
      exact (((ih e).mp my).cons i).trans (List.perm_cons_erase m).symm
    · intro p
      cases xs with
      | nil => have := p.length_eq; simp [h] at this
      | cons i ys =>
        have m := p.mem_iff.mp (.head _)
        have e : (rs.erase i).length = k := by rw [List.length_erase_of_mem m, h, Nat.succ_sub_one]
        exact ⟨i,m,List.mem_map.mpr ⟨ys,(ih e).mpr (by simpa using p.erase i),rfl⟩⟩

private def allStates (j : Nat) :=
  (choices (List.range j)).flatMap fun neg =>
    (orders j (List.range j)).map (fun order => Snapshot.mk [] neg order)

private theorem all_distinct (j : Nat) : (allStates j).Nodup := by
  unfold allStates
  apply List.pairwise_flatMap.mpr
  constructor
  · intro _ _
    exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun ne e => ne (congrArg Snapshot.order e)) (orders_distinct j List.nodup_range))
  · apply List.Pairwise.imp _ (choices_nodup List.nodup_range)
    intro i j ne x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact fun e => ne (congrArg Snapshot.neg e)

private def readPiece (before : List Word) (s : Snapshot) (r : Nat) : Word :=
  let i := (s.order.idxOf? r).getD 0
  let w := before[i]?.getD []
  if i ∈ s.neg then flip w else w

/-- Stack in physical rank order, with the sign assigned to each piece. -/
def arrange (before : List Word) (s : Snapshot) :=
  (List.range before.length).map (readPiece before s)

variable (before : List Word) (v : Nat) (cuts made : Edges)

def initial : Layer where
  size := before.length
  states := allStates before.length
  distinct := all_distinct _
  atState s := ⟨(arrange before s).flatten, v, cuts, made⟩

theorem initial_size : (initial before v cuts made).size = before.length := rfl

theorem initial_count :
    (initial before v cuts made).states.length = ordersCount before.length := by
  change (allStates before.length).length = _
  unfold allStates ordersCount
  rw [flat_length _ _ (fac before.length), choices_length, List.length_range]
  intro neg _
  rw [List.length_map, orders_count List.length_range]

variable {before v cuts made} {s : Snapshot}

theorem mem_initial : s ∈ (initial before v cuts made).states ↔
    s.done = [] ∧ s.neg.Sublist (List.range before.length) ∧
    s.order.Perm (List.range before.length) := by
  change s ∈ allStates before.length ↔ _
  rw [allStates, List.mem_flatMap]
  constructor
  · rintro ⟨neg,m,h⟩
    obtain ⟨order,p,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,mem_choices.mp m,(mem_orders List.length_range).mp p⟩
  · rintro ⟨d,m,p⟩
    refine ⟨s.neg, mem_choices.mpr m, List.mem_map.mpr ⟨s.order, (mem_orders List.length_range).mpr p, ?_⟩⟩
    rw [← d]

private theorem read_at (p : s.order.Perm (List.range before.length)) (i : Nat)
    (hi : i < before.length) :
    readPiece before s (get s.order i) =
      if i ∈ s.neg then flip before[i] else before[i] := by
  have n : s.order.length = before.length := by simpa using p.length_eq
  have h : i < s.order.length := n.symm ▸ hi
  have d := p.nodup_iff.mpr List.nodup_range
  have e : s.order.idxOf? (get s.order i) = some i := by
    simp only [Boxes.get, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.idxOf?_eq_some_iff.mpr ⟨h, rfl,
      fun j lt => List.pairwise_iff_getElem.mp d j i (Nat.lt_trans lt h) h lt⟩
  simp [readPiece, e, List.getElem?_eq_getElem hi]

theorem arrange_at (p : s.order.Perm (List.range before.length)) (i : Nat)
    (hi : i < before.length) :
    (arrange before s)[get s.order i]? =
      some (if i ∈ s.neg then flip before[i] else before[i]) := by
  have n : s.order.length = before.length := by simpa using p.length_eq
  have hr : get s.order i < before.length := by
    apply List.mem_range.mp
    apply p.mem_iff.mp
    simp [Boxes.get,List.getElem?_eq_getElem (show i < s.order.length from n.symm ▸ hi)]
  simp [arrange, List.getElem?_eq_getElem (show get s.order i < (List.range before.length).length
    by simpa using hr),read_at p i hi]

theorem initial_state (m : s ∈ (initial before v cuts made).states) :
    ∃ after : List Word, (before.map blockKey).Perm (after.map blockKey) ∧
      (initial before v cuts made).atState s = ⟨after.flatten,v,cuts,made⟩ := by
  refine ⟨arrange before s, ?_, rfl⟩
  have p := (mem_initial.mp m).2.2
  have n : s.order.length = before.length := by simpa using p.length_eq
  have e : before.map blockKey = (s.order.map (readPiece before s)).map blockKey := by
    apply List.ext_getElem (by simp [n])
    intro i hi _
    have hb : i < before.length := by simpa using hi
    have hr : i < s.order.length := by omega
    have eq := read_at p i hb
    simp only [Boxes.get,List.getElem?_eq_getElem hr,Option.getD_some] at eq
    simp only [List.getElem_map, eq]
    split <;> simp [blockKey_flip]
  rw [e]
  exact (p.map _).map _

end BurntLimit.Runs
