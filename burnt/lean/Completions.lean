import Std

/-!
Expose some ranks first, then count the possible completions without
replacement. The list of proposed prefixes may include repetitions and
invalid codes. Counting them all is an upper bound.
-/
namespace BurntLimit.Completions
open scoped Classical

variable {α β : Type} {s : List α} {l : List β} {C : Nat}

theorem count_cases (p : β → α → Prop) (hit : ∀ a ∈ s, ∃ b ∈ l, p b a)
    (each : ∀ b ∈ l, ∀ t : List α, t.Sublist s → (∀ a ∈ t, p b a) → t.length ≤ C) :
    s.length ≤ l.length*C := by
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => simp
    | cons a t => obtain ⟨_,m,_⟩ := hit a (.head _); contradiction
  | cons b l ih =>
    let f := fun a => decide (p b a)
    have h := each b (.head _) _ (List.filter_sublist (p := f))
      (fun a m => of_decide_eq_true (List.mem_filter.mp m).2)
    have j : ∀ a ∈ s.filter (fun a => !f a), ∃ c ∈ l, p c a := by
      intro a ha
      obtain ⟨m,e⟩ := List.mem_filter.mp ha
      obtain ⟨c,hc,q⟩ := hit a m
      rcases List.mem_cons.mp hc with rfl|u
      · simp [f,q] at e
      · exact ⟨c,u,q⟩
    have r := ih j (fun c m t sub => each c (.tail _ m) t (sub.trans List.filter_sublist))
    rw [List.length_cons,Nat.succ_mul]
    have splitLen (xs : List α) : (xs.filter f).length + (xs.filter (fun a => !f a)).length = xs.length := by
      induction xs with
      | nil => rfl
      | cons x xs h => cases q : f x <;> simp [q] <;> omega
    have := splitLen s
    omega

def fac : Nat → Nat
  | 0 => 1
  | j+1 => (j+1)*fac j

theorem count_orders {ls : List (List Nat)} {rs : List Nat}
    (nd : ls.Nodup) (ok : ∀ a ∈ ls, a.Perm rs) : ls.length ≤ fac rs.length := by
  induction hn : rs.length generalizing rs ls with
  | zero =>
    have all (x) (hx : x ∈ ls) : x = [] :=
      List.eq_nil_of_length_eq_zero ((ok x hx).length_eq.trans hn)
    match ls with
    | [] => simp [fac]
    | [_] => simp [fac]
    | x::y::xs =>
      have e := (all x (.head _)).trans (all y (.tail _ (.head _))).symm
      exact ((List.nodup_cons.mp nd).1 (by simp [e])).elim
  | succ n ih =>
    rw [fac,← hn]
    apply count_cases (fun i a => ∃ t, a = i::t)
    · intro a ha
      have m := ok _ ha
      cases a with
      | nil => have := m.length_eq; simp at this; omega
      | cons x t => exact ⟨x,m.mem_iff.mp (.head _),t,rfl⟩
    · intro i hi t sub h
      have d : (t.map List.tail).Nodup := by
        apply List.pairwise_map.mpr
        refine List.Pairwise.imp_of_mem ?_ (sub.nodup nd)
        intro a b ma mb ne e
        obtain ⟨_,rfl⟩ := h a ma
        obtain ⟨_,rfl⟩ := h b mb
        exact ne (congrArg (List.cons i) e)
      rw [← List.length_map (f := List.tail)]
      apply ih d (rs := rs.erase i)
      · intro a ha
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
        have p := (ok _ (sub.subset hb)).erase i
        obtain ⟨_,rfl⟩ := h b hb
        rw [List.erase_cons_head] at p
        exact p
      · rw [List.length_erase_of_mem hi]; omega

private def remaining : List Nat → List Nat → List Nat
  | rs, [] => rs
  | rs, x::xs => remaining (rs.erase x) xs

private theorem leftover {pre t rs : List Nat} (p : (pre ++ t).Perm rs) :
    t.Perm (remaining rs pre) := by
  induction pre generalizing rs with
  | nil => exact p
  | cons x pre ih =>
    have u := p.erase x
    rw [List.cons_append,List.erase_cons_head] at u
    exact ih u

/-- Count any injectively encoded family. A fixed prefix leaves at
most (j-r)! free orderings of the remaining j-r ranks. -/
theorem complete {code : α → List Nat} {menu : List (List Nat)} {j r : Nat}
    (nd : s.Nodup)
    (inj : ∀ a ∈ s, ∀ b ∈ s, code a = code b → a = b)
    (perm : ∀ a ∈ s, (code a).Perm (List.range j))
    (prefixes : ∀ a ∈ s, ∃ pre ∈ menu, pre.length = r ∧ ∃ t, code a = pre ++ t) :
    s.length ≤ menu.length * fac (j-r) := by
  apply count_cases (fun pre a => pre.length = r ∧ ∃ t, code a = pre ++ t) prefixes
  intro pre _ ts sub e
  cases ts with
  | nil => simp
  | cons x xs =>
    let post := fun a => (code a).drop r
    have split' (a) (ha : a ∈ x::xs) : code a = pre ++ post a := by
      obtain ⟨len,t,h⟩ := e a ha
      simp [post,h,← len]
    have d : ((x::xs).map post).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (sub.nodup nd)
      intro a b ma mb ne eq
      apply ne
      apply inj _ (sub.subset ma) _ (sub.subset mb)
      rw [split' a ma,split' b mb,eq]
    have q (a) (m : a ∈ x::xs) : (post a).Perm (remaining (List.range j) pre) := by
      apply leftover
      rw [← split' a m]
      exact perm a (sub.subset m)
    have len := (q x (.head _)).length_eq
    have original := (perm x (sub.subset (.head _))).length_eq
    simp only [post,List.length_drop,original,List.length_range] at len
    rw [len,← List.length_map (f := post)]
    apply count_orders d
    intro b hb
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hb
    exact q a ma

theorem factorial_ratio {j r : Nat} (h : r ≤ j) :
    (j-r)^r * fac (j-r) ≤ fac j := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub,Nat.pow_succ',Nat.mul_assoc,fac]
      exact Nat.mul_le_mul (by omega) (ih (by omega))

end BurntLimit.Completions
