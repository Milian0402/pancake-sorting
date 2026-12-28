import Std

/-! Splitting both kinds of row strings. A cycle already carries a
chosen starting row. Each list of blocks below refines a single string,
so no new join is introduced between two different strings. -/
namespace BurntLimit.Blocks

variable {α : Type}

def Short (h : Nat) (bs : List (List α)) :=
  ∀ b ∈ bs, b ≠ [] ∧ b.length ≤ h

theorem one (h : Nat) (hp : 0 < h) (xs : List α) :
    ∃ bs : List (List α), bs.flatten = xs ∧ Short h bs ∧
      bs.length * h ≤ xs.length + h := by
  induction len : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    by_cases small : n ≤ h
    · by_cases ne : xs = []
      · exact ⟨[],by simp [ne],by simp [Short],by simp⟩
      exact ⟨[xs],by simp,by simp [Short,ne,len,small],by simp⟩
    have low : (xs.drop h).length < n := by rw [List.length_drop]; omega
    obtain ⟨bs,flat,short,cost⟩ := ih _ low (xs.drop h) rfl
    have first := List.length_take_of_le (l := xs) (i := h) (by omega)
    refine ⟨xs.take h :: bs,?_,?_,?_⟩
    · rw [List.flatten_cons,flat,List.take_append_drop]
    · intro b m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨List.ne_nil_of_length_pos (by omega),by omega⟩
      · exact short b m
    · rw [List.length_cons,Nat.succ_mul]
      rw [List.length_drop] at cost
      omega

theorem refine_strings (h : Nat) (hp : 0 < h) (strings : List (List α)) :
    ∃ groups : List (List (List α)), groups.map List.flatten = strings ∧
      Short h groups.flatten ∧ groups.flatten.length * h ≤
        strings.flatten.length + strings.length * h := by
  induction strings with
  | nil => exact ⟨[],rfl,by simp [Short],by simp⟩
  | cons xs strings ih =>
    obtain ⟨bs,flat,short,cost⟩ := one h hp xs
    obtain ⟨groups,eq,ready,tail⟩ := ih
    refine ⟨bs :: groups,?_,?_,?_⟩
    · rw [List.map_cons,flat,eq]
    · intro b m
      rw [List.flatten_cons] at m
      rcases List.mem_append.mp m with a|a
      · exact short b a
      · exact ready b a
    · rw [List.flatten_cons,List.length_append,Nat.add_mul,List.flatten_cons,
        List.length_append,List.length_cons,Nat.succ_mul]
      omega

theorem open_cost (h : Nat) (hp : 0 < h) (cycles : List (List α))
    (long : ∀ c ∈ cycles, h < c.length) : cycles.length ≤ cycles.flatten.length / h := by
  apply (Nat.le_div_iff_mul_le hp).mpr
  induction cycles with
  | nil => simp
  | cons c cs ih =>
    specialize ih (fun d m => long d (.tail _ m))
    have := long c (.head _)
    rw [List.length_cons,Nat.succ_mul,List.flatten_cons,List.length_append]
    omega

/-- Count cycle openings separately from the cuts at multiples of h.
This preserves the floors even when the division has a remainder. -/
theorem refine_all (h : Nat) (hp : 0 < h) (paths cycles : List (List α))
    (long : ∀ c ∈ cycles, h < c.length) :
    ∃ gs : List (List (List α)), gs.map List.flatten = paths ++ cycles ∧
      Short h gs.flatten ∧
      gs.flatten.length ≤ paths.length + 2*((paths ++ cycles).flatten.length/h) := by
  obtain ⟨gs,eq,short,cost⟩ := refine_strings h hp (paths ++ cycles)
  refine ⟨gs,eq,short,?_⟩
  have cuts : gs.flatten.length - (paths ++ cycles).length ≤
      (paths ++ cycles).flatten.length / h := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.sub_mul]
    omega
  have opened := Nat.le_trans (open_cost h hp cycles long)
    (Nat.div_le_div_right (show cycles.flatten.length ≤ (paths ++ cycles).flatten.length by
      simp))
  rw [List.length_append] at cuts
  omega

theorem split (h : Nat) (hp : 0 < h) (paths cycles : List (List α))
    (long : ∀ c ∈ cycles, h < c.length) :
    ∃ bs : List (List α), bs.flatten = (paths ++ cycles).flatten ∧
      (∀ b ∈ bs, b ≠ [] ∧ b.length ≤ h) ∧
      bs.length ≤ paths.length + 2*((paths ++ cycles).flatten.length/h) := by
  obtain ⟨gs,eq,short,cost⟩ := refine_all h hp paths cycles long
  refine ⟨gs.flatten,?_,short,cost⟩
  rw [← eq,List.flatten_flatten]

variable {β : Type} {h W n : Nat}

theorem flatten_bounds {rows : List (List β)}
    (row : ∀ x ∈ rows, x ≠ [] ∧ x.length ≤ W) :
    rows.length ≤ rows.flatten.length ∧ rows.flatten.length ≤ rows.length * W := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,len⟩ := row x (.head _)
    have pos := List.length_pos_iff.mpr ne
    specialize ih (fun y m => row _ (.tail _ m))
    rw [List.length_cons,List.flatten_cons,List.length_append,Nat.succ_mul]
    omega

/-- Each row is a nonempty visit word of length at most W. -/
theorem divide_groups (hp : 0 < h) (paths cycles : List (List (List β)))
    (long : ∀ c ∈ cycles, h < c.length)
    (row : ∀ x ∈ (paths ++ cycles).flatten, x ≠ [] ∧ x.length ≤ W)
    (total : (paths ++ cycles).flatten.flatten.length ≤ n) :
    ∃ gs : List (List (List (List β))), gs.map List.flatten = paths ++ cycles ∧
      (∀ b ∈ gs.flatten, b ≠ [] ∧ b.length ≤ h ∧ b.flatten.length ≤ h*W) ∧
      gs.flatten.length ≤ paths.length + 2*(n/h) := by
  obtain ⟨gs,eq,short,cost⟩ := refine_all h hp paths cycles long
  have cap := Nat.div_le_div_right (c := h) (Nat.le_trans (flatten_bounds row).1 total)
  refine ⟨gs,eq,?_,by omega⟩
  intro b m
  have live : ∀ x ∈ b, x ≠ [] ∧ x.length ≤ W := by
    intro x hx
    apply row
    rw [← eq,← List.flatten_flatten]
    exact List.mem_flatten.mpr ⟨b,m,hx⟩
  obtain ⟨ne,len⟩ := short b m
  exact ⟨ne,len,Nat.le_trans (flatten_bounds live).2 (Nat.mul_le_mul_right _ len)⟩

/-- Each row is a nonempty visit word of length at most W. -/
theorem divide (hp : 0 < h) (paths cycles : List (List (List β)))
    (long : ∀ c ∈ cycles, h < c.length)
    (row : ∀ x ∈ (paths ++ cycles).flatten, x ≠ [] ∧ x.length ≤ W)
    (total : (paths ++ cycles).flatten.flatten.length ≤ n) :
    ∃ bs : List (List (List β)), bs.flatten = (paths ++ cycles).flatten ∧
      (∀ b ∈ bs, b ≠ [] ∧ b.length ≤ h ∧ b.flatten.length ≤ h*W) ∧
      bs.length ≤ paths.length + 2*(n/h) := by
  obtain ⟨gs,eq,bounds,cost⟩ := divide_groups hp paths cycles long row total
  refine ⟨gs.flatten,?_,bounds,cost⟩
  rw [← eq,List.flatten_flatten]

/-- Discard is indexed by position, even when two words coincide. -/
def dropped (bs : List (List (List β))) (drop : Nat → Bool) :=
  (bs.zipIdx.filter (fun p => drop p.2)).map Prod.fst

def kept (bs : List (List (List β))) (drop : Nat → Bool) :=
  (bs.zipIdx.filter (fun p => !drop p.2)).map Prod.fst

theorem partition (bs : List (List (List β))) (drop : Nat → Bool) :
    (dropped bs drop ++ dropped bs (fun i => !drop i)).Perm bs := by
  have p := (List.filter_append_perm (fun x => drop x.2) bs.zipIdx).map Prod.fst
  rw [List.map_append,List.zipIdx_map_fst] at p
  exact p

end BurntLimit.Blocks
