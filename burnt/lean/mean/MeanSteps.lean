import mean.MeanBase

/-!
# First losses of target contacts

Every prefix length gives one child, counted even if outputs coincide.
A signed reversal keeps all contacts internal to the flipped prefix.
It can lower the contact count only if the cut itself is a target contact.
-/

namespace BurntMean

open BurntLimit

private theorem count_edges (xs : List Int) :
    contacts xs = (edges xs).count 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [contacts, ih, edges, List.count_cons]
      unfold edge
      split <;> simp [Nat.add_comm]
      split <;> simp

theorem contacts_flip (xs : List Int) :
    contacts (BurntLimit.flip xs) = contacts xs := by
  rw [count_edges, edges_flip, List.count_reverse, count_edges]

theorem contacts_append (p : List Int) (a : Int) (s : List Int) (hp : p ≠ []) :
    contacts (p ++ a :: s) = contacts p + contacts (a :: s) +
      (if a = p.getLastD 0 + 1 then 1 else 0) := by
  rw [count_edges, edges_append _ _ _ hp, List.count_append, List.count_cons,
    count_edges p, count_edges (a :: s), Nat.add_assoc]
  unfold edge
  split <;> simp
  split <;> simp

private theorem sorted_aux (a k : Nat) :
    contacts ((List.range' a (k+1)).map Int.ofNat) = k := by
  induction k generalizing a with
  | zero => simp [List.range'_succ, contacts]
  | succ k ih =>
    rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons,
      contacts, ← List.map_cons, ← List.range'_succ, ih]
    simp [Nat.add_comm]

theorem sorted_contacts (n : Nat) : contacts (sorted n) = n-1 := by
  cases n with
  | zero => rfl
  | succ k => exact sorted_aux 1 k

private def cutsFrom (p : List Int) : List Int → List (List Int)
  | [] => []
  | x :: xs => (BurntLimit.flip (p ++ [x]) ++ xs) :: cutsFrom (p ++ [x]) xs

/-- All nonempty signed prefix flips in order of increasing length. -/
def children (xs : List Int) : List (List Int) := cutsFrom [] xs

private theorem cuts_length (p xs : List Int) : (cutsFrom p xs).length = xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => rw [cutsFrom, List.length_cons, ih, List.length_cons]

theorem children_length (xs : List Int) : (children xs).length = xs.length :=
  cuts_length [] xs

private theorem cuts_mem {p xs ys : List Int} (h : ys ∈ cutsFrom p xs) :
    ∃ a b, a ≠ [] ∧ p ++ xs = a ++ b ∧ ys = BurntLimit.flip a ++ b := by
  induction xs generalizing p with
  | nil => simp [cutsFrom] at h
  | cons x xs ih =>
    rw [cutsFrom, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨p ++ [x],xs,by simp,by simp,rfl⟩
    · simpa using ih h

theorem mem_children {xs ys : List Int} (h : ys ∈ children xs) :
    ∃ a b, a ≠ [] ∧ xs = a ++ b ∧ ys = BurntLimit.flip a ++ b := by
  exact cuts_mem (p := []) (xs := xs) h

theorem child_length {xs ys : List Int} (h : ys ∈ children xs) :
    ys.length = xs.length := by
  obtain ⟨a,b,_,rfl,rfl⟩ := mem_children h
  simp [BurntLimit.flip]

private theorem cut_mem (p a b : List Int) (ha : a ≠ []) :
    BurntLimit.flip (p ++ a) ++ b ∈ cutsFrom p (a ++ b) := by
  induction a generalizing p with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.cons_append, cutsFrom, List.mem_cons]
    by_cases h : xs = []
    · simp [h]
    · right
      simpa using ih (p ++ [x]) h

theorem cut_child (a b : List Int) (ha : a ≠ []) :
    BurntLimit.flip a ++ b ∈ children (a ++ b) :=
  cut_mem [] a b ha

private theorem drop_cut (p : List Int) (x : Int) (xs : List Int) (hp : p ≠ []) :
    contacts (p ++ x :: xs) ≤ contacts (BurntLimit.flip p ++ x :: xs) +
      (if x = p.getLastD 0 + 1 then 1 else 0) := by
  have ne : BurntLimit.flip p ≠ [] := by simp [BurntLimit.flip,hp]
  rw [contacts_append _ _ _ hp, contacts_append _ _ _ ne, contacts_flip]
  omega

theorem drop_at_most_one {xs ys : List Int} (h : ys ∈ children xs) :
    contacts xs ≤ contacts ys + 1 := by
  obtain ⟨p,s,hp,rfl,rfl⟩ := mem_children h
  cases s with
  | nil => simp [contacts_flip]
  | cons x xs =>
    have := drop_cut p x xs hp
    split at this <;> omega

private theorem few_from (p xs : List Int) :
    ((cutsFrom p xs).filter (fun ys => decide (contacts ys < contacts (p ++ xs)))).length
      ≤ contacts xs := by
  induction xs generalizing p with
  | nil => simp [cutsFrom]
  | cons x xs ih =>
    rw [cutsFrom, List.filter_cons]
    simp only [decide_eq_true_eq]
    have bound := ih (p ++ [x])
    simp only [List.append_assoc, List.singleton_append] at bound
    split
    · rename_i lost
      rw [List.length_cons]
      cases xs with
      | nil => simp [contacts_flip] at lost
      | cons y ys =>
        have code := drop_cut (p ++ [x]) y ys (by simp)
        rw [List.getLastD_concat] at code
        simp only [List.append_assoc, List.singleton_append] at code
        rw [contacts]
        split at code <;> split <;> omega
    · cases xs with
      | nil => exact bound
      | cons y ys =>
        rw [contacts]
        omega

theorem few_drops (xs : List Int) :
    ((children xs).filter (fun ys => decide (contacts ys < contacts xs))).length ≤ contacts xs :=
  few_from [] xs

private theorem prefix_tops (p x : List Int) :
    (cutsFrom p x).map (fun y => (y.headD 0).natAbs) = x.map Int.natAbs := by
  induction x generalizing p with
  | nil => rfl
  | cons a r ih =>
    rw [cutsFrom,List.map_cons,ih,List.map_cons]
    simp [BurntLimit.flip]

/-- The top label after a flip uniquely identifies the cut. -/
theorem children_nodup {x : List Int} (nd : (x.map Int.natAbs).Nodup) :
    (children x).Nodup := by
  have h : ((children x).map (fun y => (y.headD 0).natAbs)).Nodup := by
    rw [children,prefix_tops]
    exact nd
  generalize children x = xs at h ⊢
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun m => h.1 (List.mem_map_of_mem m),ih h.2⟩

end BurntMean
