import Boxes

/-!
Expose u rows from a state with many remaining rows of one type.
An exposure is a sublist of row IDs, then their ranks in row-major
order. Row choices, support choices and admissible rank words are
counted by lists independent of the unknown state.
-/
namespace BurntLimit.Boxes

/-- All sublists, enumerated by positions. No equality test on tuples
or quotient by row permutations is needed. -/
def choices {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => choices xs ++ (choices xs).map (x :: ·)

theorem choices_length {α : Type} (xs : List α) : (choices xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [choices,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem mem_choices {α : Type} {xs ys : List α} : xs ∈ choices ys ↔ xs.Sublist ys := by
  induction ys generalizing xs with
  | nil => simp [choices]
  | cons y ys ih =>
    simp only [choices,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
    constructor
    · rintro (m|⟨zs,h,rfl⟩)
      · exact .inl m
      · exact .inr ⟨zs,rfl,h⟩
    · rintro (m|⟨zs,rfl,h⟩)
      · exact .inl m
      · exact .inr ⟨zs,h,rfl⟩

theorem choices_nodup {α : Type} {xs : List α} (nd : xs.Nodup) : (choices xs).Nodup := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih =>
    obtain ⟨nx,n⟩ := List.nodup_cons.mp nd
    specialize ih n
    rw [choices,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun h eq => h (List.cons.inj eq).2) ih)
    · intro a ha b hb eq
      obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hb
      subst a
      exact nx ((mem_choices.mp ha).subset (.head _))

/-- The active coordinates lie in range and the unused tail is fixed. -/
theorem grid_coordinates {κ k : Nat} {t : Tuple} (m : t ∈ grid κ k) (j : Nat) :
    (j < k → t j < κ) ∧ (k ≤ j → t j = 0) := by
  induction k generalizing t with
  | zero =>
    simp only [grid,List.mem_singleton] at m
    subst t
    simp
  | succ k ih =>
    obtain ⟨x,mx,h⟩ := List.mem_flatMap.mp m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,b⟩ := ih mv
    rw [List.mem_range] at mx
    unfold extend
    split <;> omega

theorem grid_nodup (κ k : Nat) : (grid κ k).Nodup := by
  induction k with
  | zero => simp [grid]
  | succ k ih =>
    rw [grid]
    refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
    · intro x _
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ ih
      intro s t ms mt ne eq
      apply ne
      funext i
      by_cases h : i=k
      · subst i
        rw [(grid_coordinates ms k).2 (Nat.le_refl _),(grid_coordinates mt k).2 (Nat.le_refl _)]
      · simpa [extend,h] using congrFun eq i
    · refine List.Pairwise.imp ?_ List.nodup_range
      intro x y ne s ms t mt eq
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp ms
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp mt
      exact ne (by simpa [extend] using congrFun eq k)

theorem support_universe (κ k : Nat) :
    (choices (grid κ k)).Nodup ∧ (choices (grid κ k)).length = 2^(κ^k) ∧
    ∀ (τ : Nat) (rows : List Nat) (record : Nat → Tuple),
      support κ k τ rows record ∈ choices (grid κ k) := by
  exact ⟨choices_nodup (grid_nodup ..),by rw [choices_length,grid_size],
    fun _ _ _ => mem_choices.mpr List.filter_sublist⟩

/-- Expose each selected row's k ranks in increasing column order. -/
def ranks (k : Nat) (rank : Nat → Tuple) (xs : List Nat) :=
  xs.flatMap (fun x => (List.range k).map (rank x))

theorem ranks_length (k : Nat) (rank : Nat → Tuple) (xs : List Nat) :
    (ranks k rank xs).length = xs.length*k := by
  induction xs with
  | nil => simp [ranks]
  | cons x xs ih =>
    unfold ranks at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem ranks_sublist {xs ys : List Nat} (h : xs.Sublist ys) (k : Nat) (rank : Nat → Tuple) :
    (ranks k rank xs).Sublist (ranks k rank ys) := by
  induction h with
  | slnil => exact .slnil
  | cons x _ ih => exact List.Sublist.trans ih (List.sublist_append_right ..)
  | cons_cons x _ ih => exact ih.append_left _

theorem flat_cap {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (bound : ∀ x ∈ xs, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*n)]
    exact Nat.add_le_add (bound x (.head _)) (ih (fun _ m => bound _ (.tail _ m)))

private def fiber (bins : Bins) (t : Tuple) : List Nat → List (List Nat)
  | [] => [[]]
  | j :: js => (bins (t j)).flatMap (fun x => (fiber bins t js).map (x :: ·))

private theorem fiber_bound (bins : Bins) (t : Tuple) (js : List Nat) {B : Nat}
    (cap : ∀ j ∈ js, (bins (t j)).length ≤ B) :
    (fiber bins t js).length ≤ B^js.length := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    rw [fiber,List.length_cons,Nat.pow_succ']
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (cap j (.head _)))
    apply flat_cap
    intro x _
    rw [List.length_map]
    exact ih (fun i m => cap i (.tail _ m))

private theorem fiber_mem (bins : Bins) (t : Tuple) (js : List Nat) (r : Tuple)
    (inside : ∀ j ∈ js, r j ∈ bins (t j)) : js.map r ∈ fiber bins t js := by
  induction js with
  | nil => exact .head _
  | cons j js ih =>
    exact List.mem_flatMap.mpr ⟨r j,inside _ (.head _),
      List.mem_map_of_mem (ih (fun i m => inside i (.tail _ m)))⟩

/-- Enumerate u successive words of k ranks. Allow collisions between
ranks when counting, so this is a cover of the admissible rank lists. -/
def rankWords (bins : Bins) (k u : Nat) (s : List Tuple) : List (List Nat) :=
  match u with
  | 0 => [[]]
  | v+1 => s.flatMap (fun t => (fiber bins t (List.range k)).flatMap (fun w =>
    (rankWords bins k v s).map (w ++ ·)))

theorem rankWords_bound (bins : Bins) (k u : Nat) (s : List Tuple) {B : Nat}
    (cap : ∀ t ∈ s, ∀ j < k, (bins (t j)).length ≤ B) :
    (rankWords bins k u s).length ≤ (s.length * B^k)^u := by
  induction u with
  | zero => exact Nat.le_refl _
  | succ u ih =>
    rw [rankWords,Nat.pow_succ',Nat.mul_assoc]
    apply flat_cap
    intro t mt
    have e := fiber_bound bins t (List.range k) (B := B) (by simpa using cap t mt)
    rw [List.length_range] at e
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ e)
    apply flat_cap
    intro w _
    rw [List.length_map]
    exact ih

theorem rankWords_cap {κ B : Nat} (bins : Bins) (k u : Nat) (s : List Tuple)
    (allowed : s ∈ choices (grid κ k)) (cap : ∀ i < κ, (bins i).length ≤ B) :
    (rankWords bins k u s).length ≤ (s.length * B^k)^u :=
  rankWords_bound bins k u s (fun _ m j h =>
    cap _ ((grid_coordinates ((mem_choices.mp allowed).subset m) j).1 h))

theorem rankWords_length {bins : Bins} {k u : Nat} {s : List Tuple} {w : List Nat}
    (m : w ∈ rankWords bins k u s) : w.length = u*k := by
  have size (t : Tuple) (js : List Nat) (xs : List Nat) (e : xs ∈ fiber bins t js) :
      xs.length = js.length := by
    induction js generalizing xs with
    | nil =>
      have : xs = [] := List.mem_singleton.mp e
      simp [this]
    | cons j js ih =>
      obtain ⟨x,_,e⟩ := List.mem_flatMap.mp e
      obtain ⟨ys,my,rfl⟩ := List.mem_map.mp e
      simp [ih ys my]
  induction u generalizing w with
  | zero =>
    have : w = [] := List.mem_singleton.mp m
    simp [this]
  | succ u ih =>
    obtain ⟨t,_,e⟩ := List.mem_flatMap.mp m
    obtain ⟨x,hx,e⟩ := List.mem_flatMap.mp e
    obtain ⟨ys,my,rfl⟩ := List.mem_map.mp e
    rw [List.length_append,size t (List.range k) x hx,List.length_range,ih my,Nat.succ_mul,
      Nat.add_comm]

theorem rankWords_mem (bins : Bins) (k : Nat) (s : List Tuple) (rank : Nat → Tuple)
    (xs : List Nat) (valid : ∀ x ∈ xs, ∃ t ∈ s, ∀ j < k, rank x j ∈ bins (t j)) :
    ranks k rank xs ∈ rankWords bins k xs.length s := by
  induction xs with
  | nil => exact .head _
  | cons x xs ih =>
    obtain ⟨t,mt,fit⟩ := valid x (.head _)
    have m := fiber_mem bins t (List.range k) (rank x) (by simpa using fit)
    specialize ih (fun _ h => valid _ (.tail _ h))
    rw [List.length_cons,rankWords]
    exact List.mem_flatMap.mpr ⟨t,mt,List.mem_flatMap.mpr ⟨_,m,List.mem_map_of_mem ih⟩⟩

/-- Select rows in their original enumeration order. The two choice
lists are fixed before the rank assignment is known. -/
theorem expose {κ k τ u : Nat} (rows : List Nat) (rank : Nat → Tuple)
    (bin : Nat → Nat) (bins : Bins) (nd : rows.Nodup)
    (inside : ∀ x ∈ rows, ∀ j < k, bin (rank x j) < κ)
    (fits : ∀ x ∈ rows, ∀ j < k, rank x j ∈ bins (bin (rank x j)))
    (many : u + (2*κ)^k*τ ≤ rows.length) :
    ∃ xs ∈ choices rows, xs.Sublist rows ∧ xs.length = u ∧ xs.Nodup ∧
      (∀ x ∈ xs, ∃ t ∈ support κ k τ rows (fun x j => bin (rank x j)),
        ∀ j < k, bin (rank x j) = t j) ∧
      ranks k rank xs ∈ rankWords bins k u (support κ k τ rows (fun x j => bin (rank x j))) := by
  let recd x j := bin (rank x j)
  obtain ⟨ys,sub,ny,ok⟩ := light_bound (κ := κ) (k := k) (τ := τ) rows recd inside
  have used := (List.take_sublist u ys).trans sub
  have len : (ys.take u).length = u := by rw [List.length_take]; omega
  have chosen (x) (m : x ∈ ys.take u) := ok x (List.take_subset _ _ m)
  refine ⟨ys.take u,mem_choices.mpr used,used,len,nd.sublist used,chosen,?_⟩
  have valid (x) (m : x ∈ ys.take u) :
      ∃ t ∈ support κ k τ rows recd, ∀ j < k, rank x j ∈ bins (t j) := by
    obtain ⟨t,mt,eq⟩ := chosen x m
    refine ⟨t,mt,?_⟩
    intro j hj
    rw [← eq j hj]
    exact fits x (used.subset m) j hj
  have mem := rankWords_mem bins k _ rank (ys.take u) valid
  rw [len] at mem
  exact mem

end BurntLimit.Boxes
