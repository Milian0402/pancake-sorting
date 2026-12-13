import PancakeProof.Basic

/-!
Maximal cyclic runs, the No-Zigzag Merge Lemma, uniqueness of the maximal-run
decomposition, and the Coarsening Bridge Theorem connecting any valid cyclic-run
decomposition to `maximalRuns n pi` via `Pancake.Standalone13_8.Coarsens`.
-/

namespace Pancake.Proof

open Pancake.Standalone13_8

/-- Directed cyclic step: `+1 mod n` if `fwd = true`, `-1 mod n` if `fwd = false`. -/
def cycStep (n : Nat) (fwd : Bool) (x : Nat) : Nat :=
  if fwd then cycNext n x else cycPrev n x

theorem cycStep_lt {n x : Nat} (fwd : Bool) (hn : 1 ≤ n) : cycStep n fwd x < n := by
  cases fwd <;> simp [cycStep, cycNext_lt hn, cycPrev_lt hn]

theorem cycStep_inv {n x : Nat} (fwd : Bool) (hx : x < n) :
    cycStep n (!fwd) (cycStep n fwd x) = x := by
  cases fwd
  · simp [cycStep, cycNext_cycPrev hx]
  · simp [cycStep, cycPrev_cycNext hx]

theorem cycStep_inj {n u v : Nat} (fwd : Bool) (hu : u < n) (hv : v < n)
    (h : cycStep n fwd u = cycStep n fwd v) : u = v := by
  have := congrArg (cycStep n (!fwd)) h
  rwa [cycStep_inv fwd hu, cycStep_inv fwd hv] at this

theorem cycAdj_cycStep {n x : Nat} (fwd : Bool) (hx : x < n) :
    cycAdj n x (cycStep n fwd x) := by
  cases fwd
  · simpa [cycStep] using cycAdj_cycPrev hx
  · simpa [cycStep] using cycAdj_cycNext

theorem cycStep_ne_opp {n x : Nat} (fwd : Bool) (hn : 3 ≤ n) (hx : x < n) :
    cycStep n fwd x ≠ cycStep n (!fwd) x := by
  cases fwd
  · simpa [cycStep] using (cycNext_ne_cycPrev hn hx).symm
  · simpa [cycStep] using cycNext_ne_cycPrev hn hx

theorem cycAdj_iff_cycStep {n u v : Nat} (hu : u < n) (hv : v < n) :
    cycAdj n u v ↔ ∃ fwd : Bool, v = cycStep n fwd u := by
  rw [cycAdj_iff hu hv]
  constructor
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · rintro ⟨fwd, h⟩
    cases fwd
    · exact Or.inr h
    · exact Or.inl h

/-! ### Valid cyclic runs -/

/-- `IsStepRun n fwd r` means `r` is a nonempty list of elements `< n`
    stepping consistently by `cycStep n fwd`. -/
def IsStepRun (n : Nat) (fwd : Bool) : List Nat → Prop
  | [] => False
  | [x] => x < n
  | x :: y :: rest => x < n ∧ y = cycStep n fwd x ∧ IsStepRun n fwd (y :: rest)

/-- `IsCycRun n r` means `r` is a valid cyclic run in some direction. -/
def IsCycRun (n : Nat) (r : List Nat) : Prop :=
  ∃ fwd : Bool, IsStepRun n fwd r

theorem isStepRun_ne_nil {n : Nat} {fwd : Bool} {r : List Nat}
    (h : IsStepRun n fwd r) : r ≠ [] := by
  cases r with
  | nil => exact False.elim h
  | cons _ _ => exact List.cons_ne_nil _ _

theorem isCycRun_ne_nil {n : Nat} {r : List Nat} (h : IsCycRun n r) : r ≠ [] := by
  rcases h with ⟨_, hf⟩
  exact isStepRun_ne_nil hf

theorem isStepRun_mem_lt {n : Nat} {fwd : Bool} {r : List Nat}
    (h : IsStepRun n fwd r) : ∀ x ∈ r, x < n := by
  induction r with
  | nil => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx; exact h
    | cons b bs =>
      rcases h with ⟨ha, _, hrest⟩
      intro x hx
      cases hx with
      | head => exact ha
      | tail _ hmem => exact ih hrest x hmem

theorem isCycRun_mem_lt {n : Nat} {r : List Nat} (h : IsCycRun n r) :
    ∀ x ∈ r, x < n := by
  rcases h with ⟨_, hf⟩
  exact isStepRun_mem_lt hf

theorem isStepRun_singleton {n x : Nat} (fwd : Bool) (hx : x < n) :
    IsStepRun n fwd [x] := hx

theorem isCycRun_singleton {n x : Nat} (hx : x < n) :
    IsCycRun n [x] := ⟨true, hx⟩

theorem isStepRun_tail {n : Nat} {fwd : Bool} {a b : Nat} {rest : List Nat}
    (h : IsStepRun n fwd (a :: b :: rest)) : IsStepRun n fwd (b :: rest) :=
  h.2.2

theorem isStepRun_append {n : Nat} {fwd : Bool} {u v : List Nat}
    (hu : IsStepRun n fwd u) (hv : IsStepRun n fwd v)
    (hlink : v.head (isStepRun_ne_nil hv) = cycStep n fwd (u.getLast (isStepRun_ne_nil hu))) :
    IsStepRun n fwd (u ++ v) := by
  induction u with
  | nil => exact False.elim hu
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases v with
      | nil => exact False.elim hv
      | cons b bs =>
        simp only [List.singleton_append]
        exact ⟨hu, hlink, hv⟩
    | cons b bs =>
      rcases hu with ⟨ha, hab, hrest⟩
      simp only [List.cons_append]
      refine ⟨ha, hab, ih hrest ?_⟩
      simpa using hlink

theorem isStepRun_reverse {n : Nat} {fwd : Bool} {r : List Nat}
    (h : IsStepRun n fwd r) : IsStepRun n (!fwd) r.reverse := by
  induction r with
  | nil => exact False.elim h
  | cons a rest ih =>
    cases rest with
    | nil => simpa [IsStepRun] using h
    | cons b bs =>
      rcases h with ⟨ha, hab, hrest⟩
      have hrev := ih hrest
      have hsing : IsStepRun n (!fwd) [a] := ha
      have hlast : (b :: bs).reverse.getLast (isStepRun_ne_nil hrev) = b := by
        simp
      have hlink : a = cycStep n (!fwd) ((b :: bs).reverse.getLast (isStepRun_ne_nil hrev)) := by
        rw [hlast, hab, cycStep_inv fwd ha]
      simpa [List.reverse_cons] using isStepRun_append hrev hsing hlink

theorem isCycRun_reverse {n : Nat} {r : List Nat} (h : IsCycRun n r) :
    IsCycRun n r.reverse := by
  rcases h with ⟨fwd, hf⟩
  exact ⟨!fwd, isStepRun_reverse hf⟩

/-- Split a step-run at any point: both non-empty prefix and suffix are step-runs
    in the same direction, and the boundary steps by `cycStep n fwd`. -/
theorem isStepRun_split {n : Nat} {fwd : Bool} {u v : List Nat}
    (h : IsStepRun n fwd (u ++ v)) (hu : u ≠ []) (hv : v ≠ []) :
    IsStepRun n fwd u ∧ IsStepRun n fwd v ∧
    v.head hv = cycStep n fwd (u.getLast hu) := by
  induction u with
  | nil => exact False.elim (hu rfl)
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases v with
      | nil => exact False.elim (hv rfl)
      | cons b bs =>
        simp only [List.singleton_append] at h
        rcases h with ⟨ha, hab, hbs⟩
        exact ⟨ha, hbs, hab⟩
    | cons b bs =>
      simp only [List.cons_append] at h
      rcases h with ⟨ha, hab, htail⟩
      have ⟨h1, h2, h3⟩ := ih htail (List.cons_ne_nil _ _)
      refine ⟨⟨ha, hab, h1⟩, h2, ?_⟩
      simpa using h3

/-- If a step-run has length ≥ 2, its penultimate element is `cycStep n (!fwd)` of its last. -/
theorem isStepRun_last_two {n : Nat} {fwd : Bool} {p : List Nat} {x a : Nat}
    (h : IsStepRun n fwd (p ++ [x, a])) :
    a = cycStep n fwd x ∧ x = cycStep n (!fwd) a := by
  have hx : x < n := isStepRun_mem_lt h x (by simp)
  have h2 : IsStepRun n fwd [x, a] := by
    cases p with
    | nil => simpa using h
    | cons hd tl =>
      have ⟨_, hright, _⟩ := isStepRun_split h (List.cons_ne_nil hd tl) (List.cons_ne_nil x [a])
      exact hright
  rcases h2 with ⟨_, hax, _⟩
  refine ⟨hax, ?_⟩
  rw [hax, cycStep_inv fwd hx]

/-- Every list of length ≥ 2 decomposes as `p ++ [x, a]` with `a = r.getLast`. -/
theorem list_eq_append_two {α : Type u} {r : List α} (hlen : 2 ≤ r.length) :
    ∃ p x a, r = p ++ [x, a] := by
  cases hrev : r.reverse with
  | nil =>
    have : r.length = 0 := by simpa [hrev] using (List.length_reverse (as := r)).symm
    omega
  | cons a tl =>
    cases tl with
    | nil =>
      have : r.length = 1 := by simpa [hrev] using (List.length_reverse (as := r)).symm
      omega
    | cons x rest =>
      refine ⟨rest.reverse, x, a, ?_⟩
      have := congrArg List.reverse hrev
      simpa [List.append_assoc] using this

/-- **No-Zigzag Merge Lemma**: merging two disjoint cyclic runs whose adjacent
    boundary endpoints are cyclically adjacent always yields a valid cyclic run. -/
theorem isCycRun_merge {n : Nat} {u v : List Nat}
    (hnd : (u ++ v).Nodup)
    (hu : IsCycRun n u) (hv : IsCycRun n v)
    (hadj : cycAdj n (u.getLast (isCycRun_ne_nil hu)) (v.head (isCycRun_ne_nil hv))) :
    IsCycRun n (u ++ v) := by
  have hua : u.getLast (isCycRun_ne_nil hu) < n :=
    isCycRun_mem_lt hu _ (List.getLast_mem _)
  have hvb : v.head (isCycRun_ne_nil hv) < n :=
    isCycRun_mem_lt hv _ (List.head_mem _)
  rcases (cycAdj_iff_cycStep hua hvb).mp hadj with ⟨fwd, hstep⟩
  refine ⟨fwd, isStepRun_append ?_ ?_ hstep⟩
  · -- Show `IsStepRun n fwd u`
    rcases hu with ⟨fu, hfu⟩
    by_cases hlen : u.length ≤ 1
    · cases u with
      | nil => exact False.elim (isStepRun_ne_nil hfu rfl)
      | cons a rest =>
        cases rest with
        | nil => exact hfu
        | cons _ _ => simp at hlen
    · have hlen2 : 2 ≤ u.length := by omega
      rcases list_eq_append_two hlen2 with ⟨p, x, a, heq⟩
      have ha_last : u.getLast (isCycRun_ne_nil ⟨fu, hfu⟩) = a := by
        subst heq; simp
      have hfu' : IsStepRun n fu (p ++ [x, a]) := heq ▸ hfu
      have ⟨_, hxa⟩ := isStepRun_last_two hfu'
      by_cases hfeq : fu = fwd
      · rwa [← hfeq]
      · -- Contradiction: `x = cycStep n fwd a = v.head`, violating `(u ++ v).Nodup`!
        have hopp : (!fu) = fwd := by cases fu <;> cases fwd <;> simp at hfeq ⊢
        have hxv : x = v.head (isCycRun_ne_nil hv) := by
          rw [hstep, ha_last, hxa, hopp]
        have hx_in_u : x ∈ u := by rw [heq]; simp
        have hv_in_v : v.head (isCycRun_ne_nil hv) ∈ v := List.head_mem _
        have hdisj := (List.nodup_append.mp hnd).2.2
        exact False.elim (hdisj x hx_in_u _ hv_in_v hxv)
  · -- Show `IsStepRun n fwd v`
    rcases hv with ⟨fv, hfv⟩
    cases v with
    | nil => exact False.elim (isStepRun_ne_nil hfv rfl)
    | cons b rest =>
      cases rest with
      | nil => exact hfv
      | cons y bs =>
        rcases hfv with ⟨hb, hby, hrest⟩
        by_cases hfeq : fv = fwd
        · rw [← hfeq]; exact ⟨hb, hby, hrest⟩
        · -- Contradiction: `y = cycStep n (!fwd) b = u.getLast`, violating `(u ++ v).Nodup`!
          have hopp : fv = !fwd := by cases fv <;> cases fwd <;> simp at hfeq ⊢
          have hyu : y = u.getLast (isCycRun_ne_nil hu) := by
            rw [hby, hopp]
            have hstep' : b = cycStep n fwd (u.getLast (isCycRun_ne_nil hu)) := hstep
            rw [hstep', cycStep_inv fwd hua]
          have hu_in_u : u.getLast (isCycRun_ne_nil hu) ∈ u := List.getLast_mem _
          have hy_in_v : y ∈ b :: y :: bs := by simp
          have hdisj := (List.nodup_append.mp hnd).2.2
          exact False.elim (hdisj _ hu_in_u y hy_in_v hyu.symm)

/-! ### Interior and boundary cyclic neighbors of a run -/

/-- Every interior element of a cyclic run has BOTH its cyclic neighbors inside the run. -/
theorem isStepRun_interior_nbs {n : Nat} {fwd : Bool} {pre post : List Nat} {z : Nat}
    (h : IsStepRun n fwd (pre ++ [z] ++ post)) (hpre : pre ≠ []) (hpost : post ≠ []) :
    cycNext n z ∈ pre ++ [z] ++ post ∧ cycPrev n z ∈ pre ++ [z] ++ post := by
  have h1 : IsStepRun n fwd (pre ++ ([z] ++ post)) := by
    simpa [List.append_assoc] using h
  have ⟨hpre_run, hzp_run, hlink1⟩ := isStepRun_split h1 hpre (List.cons_ne_nil z post)
  have h2 : IsStepRun n fwd ((pre ++ [z]) ++ post) := h
  have ⟨_, _, hlink2⟩ := isStepRun_split h2 (by simp) hpost
  have hlast_pre_lt : pre.getLast hpre < n := isStepRun_mem_lt hpre_run _ (List.getLast_mem hpre)
  have h_prev_mem : cycStep n (!fwd) z ∈ pre ++ [z] ++ post := by
    have hz_eq : z = cycStep n fwd (pre.getLast hpre) := by simpa using hlink1
    have hback : cycStep n (!fwd) z = pre.getLast hpre := by
      rw [hz_eq, cycStep_inv fwd hlast_pre_lt]
    rw [hback]
    exact List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem hpre))
  have h_next_mem : cycStep n fwd z ∈ pre ++ [z] ++ post := by
    have hhead_post : post.head hpost = cycStep n fwd z := by simpa using hlink2
    rw [← hhead_post]
    exact List.mem_append_right _ (List.head_mem hpost)
  cases fwd
  · exact ⟨h_prev_mem, h_next_mem⟩
  · exact ⟨h_next_mem, h_prev_mem⟩

/-- For a block of length ≥ 2, the head's inside cyclic neighbor lies in the block. -/
theorem isStepRun_head_inside {n : Nat} {fwd : Bool} {r : List Nat}
    (h : IsStepRun n fwd r) (hlen : 2 ≤ r.length) :
    cycStep n fwd (r.head (isStepRun_ne_nil h)) ∈ r := by
  cases r with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b bs =>
      rcases h with ⟨_, hab, _⟩
      simp [← hab]

/-- For a block of length ≥ 2, the last element's inside cyclic neighbor lies in the block. -/
theorem isStepRun_last_inside {n : Nat} {fwd : Bool} {r : List Nat}
    (h : IsStepRun n fwd r) (hlen : 2 ≤ r.length) :
    cycStep n (!fwd) (r.getLast (isStepRun_ne_nil h)) ∈ r := by
  rcases list_eq_append_two hlen with ⟨p, x, a, heq⟩
  subst heq
  have ⟨_, hxa⟩ := isStepRun_last_two h
  simp [← hxa]

/-- If `x ∈ r` has a cyclic neighbor `w ∉ r`, then `x` must be `r.head` or `r.getLast`. -/
theorem isStepRun_outside_nb_endpoint {n : Nat} {fwd : Bool} {r : List Nat} {x w : Nat}
    (hr : IsStepRun n fwd r) (hx : x ∈ r) (hw : w < n) (hw_out : w ∉ r)
    (hadj : cycAdj n x w) :
    x = r.head (isStepRun_ne_nil hr) ∨ x = r.getLast (isStepRun_ne_nil hr) := by
  rcases List.append_of_mem hx with ⟨pre, post, rfl⟩
  have hx_lt : x < n := isStepRun_mem_lt hr x (by simp)
  by_cases hpre : pre = []
  · left; subst hpre; simp
  · by_cases hpost : post = []
    · right; subst hpost; simp
    · exfalso
      have h_int := isStepRun_interior_nbs (by simpa [List.append_assoc] using hr) hpre hpost
      have h_int' : cycNext n x ∈ pre ++ x :: post ∧ cycPrev n x ∈ pre ++ x :: post := by
        simpa [List.append_assoc] using h_int
      rcases (cycAdj_iff hx_lt hw).mp hadj with rfl | rfl
      · exact hw_out h_int'.1
      · exact hw_out h_int'.2

/-- Elementary pigeonhole: a `Nodup` list contained in another list is no longer. -/
theorem nodup_subset_length_le [BEq α] [LawfulBEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a rest ih =>
    have ha_in : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hnot : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hsub_erase : ∀ x, x ∈ rest → x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnot (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen_le := ih hnd_rest hsub_erase
    have herase_len : (l2.erase a).length = l2.length - 1 := List.length_erase_of_mem ha_in
    have hl2_pos : 1 ≤ l2.length := by
      cases l2 with | nil => cases ha_in | cons _ _ => simp
    simp only [List.length_cons]
    omega

/-- Any nonempty subset of `{0..n-1}` closed under `cycPrev n` also contains all of `{0..n-1}`. -/
theorem cycPrev_closed_full (n : Nat) (hn : 1 ≤ n) (P : Nat → Prop)
    (hne : ∃ x, x < n ∧ P x)
    (hclosed : ∀ x, x < n → P x → P (cycPrev n x)) :
    ∀ y, y < n → P y := by
  -- Apply `cyc_closed_full` to the reflected predicate `Q z := P ((n - 1) - z)`?
  -- Even simpler: `Q z := P ((n - z) % n)` satisfies `Q (cycNext n z) ↔ P (cycPrev n ((n - z) % n))`!
  let Q : Nat → Prop := fun z => P ((n - z) % n)
  have hQne : ∃ z, z < n ∧ Q z := by
    rcases hne with ⟨x, hx, hPx⟩
    refine ⟨(n - x) % n, Nat.mod_lt _ (by omega), ?_⟩
    dsimp only [Q]
    by_cases hx0 : x = 0
    · subst hx0; simp [Nat.mod_self, hPx]
    · have h1 : (n - x) % n = n - x := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : n - (n - x) = x := by omega
      rw [h2, Nat.mod_eq_of_lt hx]
      exact hPx
  have hQcl : ∀ z, z < n → Q z → Q (cycNext n z) := by
    intro z hz hQz
    dsimp only [Q] at hQz ⊢
    have hstep : (n - cycNext n z) % n = cycPrev n ((n - z) % n) := by
      rw [cycNext_eq_ite hz]
      by_cases hz0 : z = 0
      · subst hz0
        rw [Nat.sub_zero, Nat.mod_self, cycPrev_eq_ite (by omega)]
        simp only [↓reduceIte]
        by_cases h1lt : 1 < n
        · simp only [h1lt, ↓reduceIte]
          exact Nat.mod_eq_of_lt (by omega)
        · have hn1 : n = 1 := by omega
          subst hn1; simp
      · have hnz : (n - z) % n = n - z := Nat.mod_eq_of_lt (by omega)
        rw [hnz, cycPrev_eq_ite (by omega)]
        have hnz_ne : n - z ≠ 0 := by omega
        simp only [hnz_ne, ↓reduceIte]
        split
        · rename_i hlt
          have hsub : n - (z + 1) = n - z - 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
        · rename_i hge
          have hzn : z + 1 = n := by omega
          have hsub : n - z - 1 = 0 := by omega
          rw [hsub, Nat.sub_zero, Nat.mod_self]
    rw [hstep]
    exact hclosed _ (Nat.mod_lt _ (by omega)) hQz
  have hQall := cyc_closed_full n hn Q hQne hQcl
  intro y hy
  have h := hQall ((n - y) % n) (Nat.mod_lt _ (by omega))
  dsimp only [Q] at h
  by_cases hy0 : y = 0
  · subst hy0; simpa [Nat.mod_self] using h
  · have h1 : (n - y) % n = n - y := Nat.mod_eq_of_lt (by omega)
    rw [h1] at h
    have h2 : n - (n - y) = y := by omega
    rw [h2, Nat.mod_eq_of_lt hy] at h
    exact h

/-- For a block `r` (`2 ≤ r.length`) of a permutation with `r.length < n`,
    the outside cyclic neighbor of `r.head` is NOT in `r`, and same for `r.getLast`. -/
theorem isStepRun_block_outside_nbs {n : Nat} {fwd : Bool} {r : List Nat}
    (hn : 1 ≤ n) (hr : IsStepRun n fwd r) (hlt : r.length < n) :
    cycStep n (!fwd) (r.head (isStepRun_ne_nil hr)) ∉ r ∧
    cycStep n fwd (r.getLast (isStepRun_ne_nil hr)) ∉ r := by
  have hnot_closed : ∀ (dir : Bool), ¬ (∀ x ∈ r, cycStep n dir x ∈ r) := by
    intro dir hcl
    have hne : ∃ x, x < n ∧ x ∈ r :=
      ⟨r.head (isStepRun_ne_nil hr), isStepRun_mem_lt hr _ (List.head_mem _), List.head_mem _⟩
    have hall : ∀ y, y < n → y ∈ r := by
      cases dir
      · exact cycPrev_closed_full n hn (fun x => x ∈ r) hne (fun x _ hx => hcl x hx)
      · exact cyc_closed_full n hn (fun x => x ∈ r) hne (fun x _ hx => hcl x hx)
    have hle := nodup_subset_length_le List.nodup_range (fun y hy => hall y (List.mem_range.mp hy))
    rw [List.length_range] at hle
    omega
  constructor
  · intro hmem
    apply hnot_closed (!fwd)
    intro x hx
    rcases List.append_of_mem hx with ⟨pre, post, heq⟩
    by_cases hpre : pre = []
    · subst hpre
      have hxhead : x = r.head (isStepRun_ne_nil hr) := by simp [heq]
      rwa [hxhead]
    · have h1 : IsStepRun n fwd (pre ++ (x :: post)) := by simpa [heq] using hr
      have ⟨hpre_r, _, hlink⟩ := isStepRun_split h1 hpre (List.cons_ne_nil x post)
      have hlast_lt : pre.getLast hpre < n := isStepRun_mem_lt hpre_r _ (List.getLast_mem hpre)
      have hback : cycStep n (!fwd) x = pre.getLast hpre := by
        have hx_eq : x = cycStep n fwd (pre.getLast hpre) := by simpa using hlink
        rw [hx_eq, cycStep_inv fwd hlast_lt]
      rw [hback, heq]
      exact List.mem_append_left _ (List.getLast_mem hpre)
  · intro hmem
    apply hnot_closed fwd
    intro x hx
    rcases List.append_of_mem hx with ⟨pre, post, heq⟩
    by_cases hpost : post = []
    · subst hpost
      have hxlast : x = r.getLast (isStepRun_ne_nil hr) := by simp [heq]
      rwa [hxlast]
    · have h1 : IsStepRun n fwd ((pre ++ [x]) ++ post) := by simpa [heq, List.append_assoc] using hr
      have ⟨_, _, hlink⟩ := isStepRun_split h1 (by simp) hpost
      have hfwd_eq : cycStep n fwd x = post.head hpost := by simpa using hlink.symm
      rw [hfwd_eq, heq]
      exact List.mem_append_right _ (List.mem_cons_of_mem x (List.head_mem hpost))

/-! ### Run-list predicates, `mergeStep`, `maximalRuns`, and Coarsening Bridge -/

/-- No two adjacent runs in `rs` have cyclically adjacent boundary elements. -/
def NoAdjBoundary (n : Nat) : List (List Nat) → Prop
  | [] => True
  | [_] => True
  | r1 :: r2 :: rest =>
    (∀ h1 : r1 ≠ [], ∀ h2 : r2 ≠ [], ¬ cycAdj n (r1.getLast h1) (r2.head h2)) ∧
    NoAdjBoundary n (r2 :: rest)

def countS : List (List Nat) → Nat
  | [] => 0
  | r :: rest => (if r.length = 1 then 1 else 0) + countS rest

def countB : List (List Nat) → Nat
  | [] => 0
  | r :: rest => (if r.length = 1 then 0 else 1) + countB rest

def countSB (rs : List (List Nat)) : Nat × Nat :=
  (countS rs, countB rs)

def phiRuns (rs : List (List Nat)) : Nat :=
  potential (countS rs) (countB rs)

theorem countS_append (rs1 rs2 : List (List Nat)) :
    countS (rs1 ++ rs2) = countS rs1 + countS rs2 := by
  induction rs1 with
  | nil => simp [countS]
  | cons r rest ih => simp [countS, ih, Nat.add_assoc]

theorem countB_append (rs1 rs2 : List (List Nat)) :
    countB (rs1 ++ rs2) = countB rs1 + countB rs2 := by
  induction rs1 with
  | nil => simp [countB]
  | cons r rest ih => simp [countB, ih, Nat.add_assoc]

theorem countS_add_countB (rs : List (List Nat)) :
    countS rs + countB rs = rs.length := by
  induction rs with
  | nil => simp [countS, countB]
  | cons r rest ih =>
    simp only [countS, countB, List.length_cons]
    split <;> omega

theorem countS_reverse_runs (rs : List (List Nat)) :
    countS (rs.reverse.map List.reverse) = countS rs := by
  induction rs with
  | nil => simp [countS]
  | cons r rest ih =>
    rw [List.reverse_cons, List.map_append, countS_append, ih]
    simp [countS, Nat.add_comm]

theorem countB_reverse_runs (rs : List (List Nat)) :
    countB (rs.reverse.map List.reverse) = countB rs := by
  induction rs with
  | nil => simp [countB]
  | cons r rest ih =>
    rw [List.reverse_cons, List.map_append, countB_append, ih]
    simp [countB, Nat.add_comm]

theorem countS_add_two_countB_le (rs : List (List Nat)) (hne : ∀ r ∈ rs, r ≠ []) :
    countS rs + 2 * countB rs ≤ rs.flatten.length := by
  induction rs with
  | nil => simp [countS, countB]
  | cons r rest ih =>
    have hr : r ≠ [] := hne r (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hne x (List.mem_cons_of_mem r hx))
    have hlen : 1 ≤ r.length := by cases r with | nil => exact False.elim (hr rfl) | cons _ _ => simp
    simp only [countS, countB, List.flatten_cons, List.length_append]
    split <;> omega

/-- Left-to-right greedy merge of adjacent cyclically adjacent runs. -/
def mergeStep (n : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | [r] => [r]
  | r1 :: r2 :: rest =>
    match r1.getLast?, r2.head? with
    | some a, some b =>
      if cycAdjB n a b then
        mergeStep n ((r1 ++ r2) :: rest)
      else
        r1 :: mergeStep n (r2 :: rest)
    | _, _ => r1 :: mergeStep n (r2 :: rest)
termination_by rs => rs.length

/-- The canonical maximal cyclic run decomposition of a concrete permutation `pi`. -/
def maximalRuns (n : Nat) (pi : List Nat) : List (List Nat) :=
  mergeStep n (pi.map (fun x => [x]))

def phiPerm (n : Nat) (pi : List Nat) : Nat :=
  phiRuns (maximalRuns n pi)

theorem mergeStep_flatten (n : Nat) (rs : List (List Nat)) :
    (mergeStep n rs).flatten = rs.flatten := by
  match rs with
  | [] => simp [mergeStep]
  | [r] => simp [mergeStep]
  | r1 :: r2 :: rest =>
    rw [mergeStep]
    cases h1 : r1.getLast? with
    | none =>
      simp only [List.flatten_cons]
      rw [mergeStep_flatten n (r2 :: rest)]
      simp
    | some a =>
      cases h2 : r2.head? with
      | none =>
        simp only [List.flatten_cons]
        rw [mergeStep_flatten n (r2 :: rest)]
        simp
      | some b =>
        by_cases hadj : cycAdjB n a b = true
        · simp only [hadj, ↓reduceIte]
          rw [mergeStep_flatten n ((r1 ++ r2) :: rest)]
          simp [List.append_assoc]
        · simp only [hadj, Bool.false_eq_true, ↓reduceIte, List.flatten_cons]
          rw [mergeStep_flatten n (r2 :: rest)]
          simp
termination_by rs.length

theorem mergeStep_first_head {n : Nat} {r : List Nat} {rest : List (List Nat)}
    (hr : r ≠ []) :
    ∃ r' rest', ∃ (hr' : r' ≠ []), mergeStep n (r :: rest) = r' :: rest' ∧
      r'.head hr' = r.head hr := by
  match rest with
  | [] =>
    exact ⟨r, [], hr, by simp [mergeStep], rfl⟩
  | r2 :: tl =>
    rw [mergeStep]
    cases h1 : r.getLast? with
    | none =>
      exact False.elim (hr (List.getLast?_eq_none_iff.mp h1))
    | some a =>
      cases h2 : r2.head? with
      | none =>
        exact ⟨r, mergeStep n (r2 :: tl), hr, rfl, rfl⟩
      | some b =>
        by_cases hadj : cycAdjB n a b = true
        · simp only [hadj, ↓reduceIte]
          have hne_app : r ++ r2 ≠ [] := by simp [hr]
          have ⟨r', rest', hr', heq, hhd⟩ := mergeStep_first_head (n := n) (r := r ++ r2) (rest := tl) hne_app
          refine ⟨r', rest', hr', heq, ?_⟩
          rw [hhd, List.head_append_of_ne_nil hr]
        · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
          exact ⟨r, mergeStep n (r2 :: tl), hr, rfl, rfl⟩
termination_by rest.length

theorem mergeStep_valid {n : Nat} (rs : List (List Nat))
    (hnd : rs.flatten.Nodup) (hval : ∀ r ∈ rs, IsCycRun n r) :
    ∀ r ∈ mergeStep n rs, IsCycRun n r := by
  match rs with
  | [] => simp [mergeStep]
  | [r] => simpa [mergeStep] using hval
  | r1 :: r2 :: rest =>
    rw [mergeStep]
    have hr1 : IsCycRun n r1 := hval r1 (List.mem_cons_self ..)
    have hr2 : IsCycRun n r2 := hval r2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hne1 : r1 ≠ [] := isCycRun_ne_nil hr1
    have hne2 : r2 ≠ [] := isCycRun_ne_nil hr2
    have h1 : r1.getLast? = some (r1.getLast hne1) := List.getLast?_eq_some_getLast hne1
    have h2 : r2.head? = some (r2.head hne2) := List.head?_eq_some_head hne2
    rw [h1, h2]
    by_cases hadj : cycAdjB n (r1.getLast hne1) (r2.head hne2) = true
    · simp only [hadj, ↓reduceIte]
      have hnd12 : (r1 ++ r2).Nodup := by
        have : ((r1 ++ r2) ++ rest.flatten).Nodup := by simpa [List.append_assoc] using hnd
        exact (List.nodup_append.mp this).1
      have hm : IsCycRun n (r1 ++ r2) :=
        isCycRun_merge hnd12 hr1 hr2 ((cycAdjB_eq_true_iff ..).mp hadj)
      apply mergeStep_valid ((r1 ++ r2) :: rest)
      · simpa [List.append_assoc] using hnd
      · intro r hr
        cases hr with
        | head => exact hm
        | tail _ hmem => exact hval r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
    · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
      intro r hr
      cases hr with
      | head => exact hr1
      | tail _ hmem =>
        have hnd2 : (r2 :: rest).flatten.Nodup := (List.nodup_append.mp hnd).2.1
        exact mergeStep_valid (r2 :: rest) hnd2
          (fun x hx => hval x (List.mem_cons_of_mem _ hx)) r hmem
termination_by rs.length

theorem mergeStep_noAdj (n : Nat) (rs : List (List Nat)) (hne : ∀ r ∈ rs, r ≠ []) :
    NoAdjBoundary n (mergeStep n rs) := by
  match rs with
  | [] => simp [mergeStep, NoAdjBoundary]
  | [r] => simp [mergeStep, NoAdjBoundary]
  | r1 :: r2 :: rest =>
    rw [mergeStep]
    have hne1 : r1 ≠ [] := hne r1 (List.mem_cons_self ..)
    have hne2 : r2 ≠ [] := hne r2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h1 : r1.getLast? = some (r1.getLast hne1) := List.getLast?_eq_some_getLast hne1
    have h2 : r2.head? = some (r2.head hne2) := List.head?_eq_some_head hne2
    rw [h1, h2]
    by_cases hadj : cycAdjB n (r1.getLast hne1) (r2.head hne2) = true
    · simp only [hadj, ↓reduceIte]
      apply mergeStep_noAdj n ((r1 ++ r2) :: rest)
      intro r hr
      cases hr with
      | head => simp [hne1]
      | tail _ hmem => exact hne r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
    · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
      have hsub := mergeStep_noAdj n (r2 :: rest) (fun x hx => hne x (List.mem_cons_of_mem _ hx))
      rcases mergeStep_first_head (n := n) (r := r2) (rest := rest) hne2 with ⟨r2', rest', hr2', heq, hhd⟩
      rw [heq] at hsub ⊢
      refine ⟨?_, hsub⟩
      intro _ _ hbad
      rw [hhd] at hbad
      exact hadj ((cycAdjB_eq_true_iff ..).mpr hbad)
termination_by rs.length

theorem extraMerge_of_merge_two (r1 r2 : List Nat) (rest : List (List Nat))
    (hne1 : r1 ≠ []) (hne2 : r2 ≠ []) :
    ExtraMerge (countSB (r1 :: r2 :: rest)) (countSB ((r1 ++ r2) :: rest)) := by
  have h1 : 1 ≤ r1.length := by cases r1 with | nil => exact False.elim (hne1 rfl) | cons _ _ => simp
  have h2 : 1 ≤ r2.length := by cases r2 with | nil => exact False.elim (hne2 rfl) | cons _ _ => simp
  have hm : (r1 ++ r2).length ≠ 1 := by simp; omega
  unfold countSB
  simp only [countS, countB, hm, ↓reduceIte]
  by_cases hs1 : r1.length = 1 <;> by_cases hs2 : r2.length = 1
  · simp only [hs1, hs2, ↓reduceIte]
    have hEq1 : 1 + (1 + countS rest) = countS rest + 2 := by omega
    have hEq2 : 0 + (0 + countB rest) = countB rest := by omega
    have hEq3 : 0 + countS rest = countS rest := by omega
    have hEq4 : 1 + countB rest = countB rest + 1 := by omega
    rw [hEq1, hEq2, hEq3, hEq4]
    exact ExtraMerge.ss (countS rest) (countB rest)
  · simp only [hs1, hs2, ↓reduceIte]
    have hEq1 : 1 + (0 + countS rest) = countS rest + 1 := by omega
    have hEq2 : 0 + (1 + countB rest) = countB rest + 1 := by omega
    have hEq3 : 0 + countS rest = countS rest := by omega
    have hEq4 : 1 + countB rest = countB rest + 1 := by omega
    rw [hEq1, hEq2, hEq3, hEq4]
    exact ExtraMerge.sb (countS rest) (countB rest)
  · simp only [hs1, hs2, ↓reduceIte]
    have hEq1 : 0 + (1 + countS rest) = countS rest + 1 := by omega
    have hEq2 : 1 + (0 + countB rest) = countB rest + 1 := by omega
    have hEq3 : 0 + countS rest = countS rest := by omega
    have hEq4 : 1 + countB rest = countB rest + 1 := by omega
    rw [hEq1, hEq2, hEq3, hEq4]
    exact ExtraMerge.sb (countS rest) (countB rest)
  · simp only [hs1, hs2, ↓reduceIte]
    have hEq1 : 0 + (0 + countS rest) = countS rest := by omega
    have hEq2 : 1 + (1 + countB rest) = countB rest + 2 := by omega
    have hEq3 : 0 + countS rest = countS rest := by omega
    have hEq4 : 1 + countB rest = countB rest + 1 := by omega
    rw [hEq1, hEq2, hEq3, hEq4]
    exact ExtraMerge.bb (countS rest) (countB rest)

theorem extraMerge_add_left (ds db : Nat) {x y : Nat × Nat} (h : ExtraMerge x y) :
    ExtraMerge (ds + x.1, db + x.2) (ds + y.1, db + y.2) := by
  cases h with
  | ss s b =>
    have h1 : ds + (s + 2) = (ds + s) + 2 := by omega
    have h2 : db + (b + 1) = (db + b) + 1 := by omega
    rw [h1, h2]; exact ExtraMerge.ss (ds + s) (db + b)
  | sb s b =>
    have h1 : ds + (s + 1) = (ds + s) + 1 := by omega
    have h2 : db + (b + 1) = (db + b) + 1 := by omega
    rw [h1, h2]; exact ExtraMerge.sb (ds + s) (db + b)
  | bb s b =>
    have h1 : db + (b + 2) = (db + b) + 2 := by omega
    have h2 : db + (b + 1) = (db + b) + 1 := by omega
    rw [h1, h2]; exact ExtraMerge.bb (ds + s) (db + b)

theorem coarsens_add_left (ds db : Nat) {x y : Nat × Nat} (h : Coarsens x y) :
    Coarsens (ds + x.1, db + x.2) (ds + y.1, db + y.2) := by
  induction h with
  | refl sb => exact Coarsens.refl _
  | step a b c hab _ ih =>
    exact Coarsens.step _ _ _ (extraMerge_add_left ds db hab) ih

theorem coarsens_trans {x y z : Nat × Nat} (h1 : Coarsens x y) (h2 : Coarsens y z) :
    Coarsens x z := by
  induction h1 with
  | refl _ => exact h2
  | step a b c hab _ ih => exact Coarsens.step a b z hab (ih h2)

theorem mergeStep_coarsens (n : Nat) (rs : List (List Nat)) (hne : ∀ r ∈ rs, r ≠ []) :
    Coarsens (countSB rs) (countSB (mergeStep n rs)) := by
  match rs with
  | [] => simp [mergeStep]; exact Coarsens.refl _
  | [r] => simp [mergeStep]; exact Coarsens.refl _
  | r1 :: r2 :: rest =>
    rw [mergeStep]
    have hne1 : r1 ≠ [] := hne r1 (List.mem_cons_self ..)
    have hne2 : r2 ≠ [] := hne r2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h1 : r1.getLast? = some (r1.getLast hne1) := List.getLast?_eq_some_getLast hne1
    have h2 : r2.head? = some (r2.head hne2) := List.head?_eq_some_head hne2
    rw [h1, h2]
    by_cases hadj : cycAdjB n (r1.getLast hne1) (r2.head hne2) = true
    · simp only [hadj, ↓reduceIte]
      have hstep := extraMerge_of_merge_two r1 r2 rest hne1 hne2
      have hrest := mergeStep_coarsens n ((r1 ++ r2) :: rest) (by
        intro r hr
        cases hr with
        | head => simp [hne1]
        | tail _ hmem => exact hne r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)))
      exact Coarsens.step _ _ _ hstep hrest
    · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
      have hrest := mergeStep_coarsens n (r2 :: rest) (fun x hx => hne x (List.mem_cons_of_mem _ hx))
      have hadd := coarsens_add_left (if r1.length = 1 then 1 else 0) (if r1.length = 1 then 0 else 1) hrest
      simpa [countSB, countS, countB] using hadd
termination_by rs.length

/-- **Uniqueness of Maximal Runs**: any two valid cyclic-run decompositions of the same
    list with no adjacent cyclically-adjacent boundaries are identical! -/
theorem maximalRuns_unique {n : Nat} {rs1 rs2 : List (List Nat)}
    (hflat : rs1.flatten = rs2.flatten)
    (hv1 : ∀ r ∈ rs1, IsCycRun n r) (hv2 : ∀ r ∈ rs2, IsCycRun n r)
    (hna1 : NoAdjBoundary n rs1) (hna2 : NoAdjBoundary n rs2) :
    rs1 = rs2 := by
  induction rs1 generalizing rs2 with
  | nil =>
    cases rs2 with
    | nil => rfl
    | cons r2 rest2 =>
      exfalso
      have hne2 : r2 ≠ [] := isCycRun_ne_nil (hv2 r2 (List.mem_cons_self ..))
      have : r2 ++ rest2.flatten = [] := by simpa using hflat.symm
      exact hne2 (List.append_eq_nil_iff.mp this).1
  | cons r1 rest1 ih =>
    cases rs2 with
    | nil =>
      exfalso
      have hne1 : r1 ≠ [] := isCycRun_ne_nil (hv1 r1 (List.mem_cons_self ..))
      have : r1 ++ rest1.flatten = [] := by simpa using hflat
      exact hne1 (List.append_eq_nil_iff.mp this).1
    | cons r2 rest2 =>
      have hr1 : IsCycRun n r1 := hv1 r1 (List.mem_cons_self ..)
      have hr2 : IsCycRun n r2 := hv2 r2 (List.mem_cons_self ..)
      have hne1 : r1 ≠ [] := isCycRun_ne_nil hr1
      have hne2 : r2 ≠ [] := isCycRun_ne_nil hr2
      have happ : r1 ++ rest1.flatten = r2 ++ rest2.flatten := by simpa using hflat
      -- Helper: if `a` is a strict prefix of `b` and `b` is a cyclic run, the boundary is cyclically adjacent!
      have h_no_strict : ∀ (a : List Nat) (tlA : List (List Nat)) (b : List Nat) (tlB : List (List Nat)),
          a ++ tlA.flatten = b ++ tlB.flatten →
          IsCycRun n a → IsCycRun n b →
          (∀ r ∈ tlA, IsCycRun n r) →
          NoAdjBoundary n (a :: tlA) →
          a.length < b.length → False := by
        intro a tlA b tlB heq ha hb htlA hna hlt
        have hdrop : b = a ++ b.drop a.length := by
          have htake : b.take a.length = a := by
            have := congrArg (List.take a.length) heq
            rw [List.take_left, List.take_append_of_le_length (by omega)] at this
            exact this.symm
          have h := List.take_append_drop a.length b
          rw [htake] at h
          exact h.symm
        have hrem_ne : b.drop a.length ≠ [] := by
          intro hempty
          have := List.length_drop (l := b) (i := a.length)
          rw [hempty] at this
          simp at this; omega
        have htlA_ne : tlA ≠ [] := by
          intro hnil; subst hnil
          have := congrArg List.length heq
          simp at this; omega
        cases tlA with
        | nil => exact htlA_ne rfl
        | cons a2 restA =>
          have ha2 : IsCycRun n a2 := htlA a2 (List.mem_cons_self ..)
          have hne_a : a ≠ [] := isCycRun_ne_nil ha
          have hne_a2 : a2 ≠ [] := isCycRun_ne_nil ha2
          have hhead_eq : (b.drop a.length).head hrem_ne = a2.head hne_a2 := by
            have h1 : a ++ (a2 ++ restA.flatten) = a ++ (b.drop a.length ++ tlB.flatten) := by
              rw [← List.append_assoc, ← List.append_assoc, ← hdrop]
              simpa [List.flatten_cons] using heq
            have h2 := List.append_cancel_left h1
            have hneL : a2 ++ restA.flatten ≠ [] := by simp [hne_a2]
            have hneR : b.drop a.length ++ tlB.flatten ≠ [] := by simp [hrem_ne]
            have h3 : (a2 ++ restA.flatten).head hneL = (b.drop a.length ++ tlB.flatten).head hneR := by
              simp [h2]
            rw [List.head_append_of_ne_nil hne_a2, List.head_append_of_ne_nil hrem_ne] at h3
            exact h3.symm
          rcases hb with ⟨fb, hfb⟩
          have hfb' : IsStepRun n fb (a ++ b.drop a.length) := hdrop ▸ hfb
          have ⟨_, _, hstep⟩ := isStepRun_split hfb' hne_a hrem_ne
          have halast_lt : a.getLast hne_a < n := isCycRun_mem_lt ha _ (List.getLast_mem hne_a)
          have hadj : cycAdj n (a.getLast hne_a) (a2.head hne_a2) := by
            rw [← hhead_eq, hstep]
            exact cycAdj_cycStep fb halast_lt
          exact hna.1 hne_a hne_a2 hadj
      by_cases hlt1 : r1.length < r2.length
      · exact False.elim (h_no_strict r1 rest1 r2 rest2 happ hr1 hr2
          (fun r hr => hv1 r (List.mem_cons_of_mem _ hr)) hna1 hlt1)
      · by_cases hlt2 : r2.length < r1.length
        · exact False.elim (h_no_strict r2 rest2 r1 rest1 happ.symm hr2 hr1
            (fun r hr => hv2 r (List.mem_cons_of_mem _ hr)) hna2 hlt2)
        · have hlen_eq : r1.length = r2.length := by omega
          have ⟨hr_eq, hrest_flat⟩ := List.append_inj happ hlen_eq
          subst hr_eq
          have hna1' : NoAdjBoundary n rest1 := by
            cases rest1 with
            | nil => trivial
            | cons _ _ => exact hna1.2
          have hna2' : NoAdjBoundary n rest2 := by
            cases rest2 with
            | nil => trivial
            | cons _ _ => exact hna2.2
          congr 1
          exact ih hrest_flat
            (fun r hr => hv1 r (List.mem_cons_of_mem _ hr))
            (fun r hr => hv2 r (List.mem_cons_of_mem _ hr))
            hna1' hna2'

/-! ### Core theorems for `maximalRuns n pi` and the Coarsening Bridge -/

theorem map_singleton_flatten (xs : List α) :
    (xs.map (fun x => [x])).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem maximalRuns_flatten (n : Nat) (pi : List Nat) :
    (maximalRuns n pi).flatten = pi := by
  unfold maximalRuns
  rw [mergeStep_flatten, map_singleton_flatten]

theorem maximalRuns_valid {n : Nat} {pi : List Nat} (hperm : IsPerm n pi) :
    ∀ r ∈ maximalRuns n pi, IsCycRun n r := by
  unfold maximalRuns
  apply mergeStep_valid
  · rw [map_singleton_flatten]
    exact isPerm_nodup hperm
  · intro r hr
    rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
    exact isCycRun_singleton ((isPerm_mem_iff hperm x).mp hx)

theorem maximalRuns_noAdj (n : Nat) (pi : List Nat) :
    NoAdjBoundary n (maximalRuns n pi) := by
  unfold maximalRuns
  apply mergeStep_noAdj
  intro r hr
  rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
  exact List.cons_ne_nil _ _

theorem maximalRuns_ne_nil {n : Nat} {pi : List Nat} (hn : 1 ≤ n) (hperm : IsPerm n pi) :
    maximalRuns n pi ≠ [] := by
  intro h
  have hf := maximalRuns_flatten n pi
  rw [h] at hf
  have hlen := isPerm_length hperm
  rw [← hf] at hlen
  simp at hlen
  omega

/-- **Coarsening Bridge Theorem**: ANY valid cyclic-run decomposition `rs` of a permutation `pi`
    merges cleanly to `maximalRuns n pi` and therefore coarsens `(countSB rs)` to
    `(countSB (maximalRuns n pi))`! -/
theorem mergeStep_eq_maximalRuns {n : Nat} {pi : List Nat} {rs : List (List Nat)}
    (hperm : IsPerm n pi)
    (hflat : rs.flatten = pi) (hval : ∀ r ∈ rs, IsCycRun n r) :
    mergeStep n rs = maximalRuns n pi := by
  have hnd : rs.flatten.Nodup := hflat ▸ isPerm_nodup hperm
  apply maximalRuns_unique (n := n)
  · rw [mergeStep_flatten, hflat, maximalRuns_flatten]
  · exact mergeStep_valid rs hnd hval
  · exact maximalRuns_valid hperm
  · exact mergeStep_noAdj n rs (fun r hr => isCycRun_ne_nil (hval r hr))
  · exact maximalRuns_noAdj n pi

theorem coarsening_bridge {n : Nat} {pi : List Nat} {rs : List (List Nat)}
    (hperm : IsPerm n pi)
    (hflat : rs.flatten = pi) (hval : ∀ r ∈ rs, IsCycRun n r) :
    Coarsens (countSB rs) (countSB (maximalRuns n pi)) := by
  have heq := mergeStep_eq_maximalRuns hperm hflat hval
  rw [← heq]
  exact mergeStep_coarsens n rs (fun r hr => isCycRun_ne_nil (hval r hr))

/-- Strict extra merge lemma: if `rs` is a valid decomposition of `pi` whose length
    strictly exceeds `(maximalRuns n pi).length`, then `phiPerm n pi + 9 ≤ phiRuns rs`! -/
theorem coarsening_strict_drop {x z : Nat × Nat} (h : Coarsens x z) (hlt : z.1 + z.2 < x.1 + x.2) :
    potential z.1 z.2 + 9 ≤ potential x.1 x.2 := by
  cases h with
  | refl _ => omega
  | step _ y _ hab hbc =>
    rcases x with ⟨sx, bx⟩
    rcases y with ⟨sy, by_⟩
    rcases z with ⟨sz, bz⟩
    have h1 := extra_merge_decreases_potential hab
    have h2 := coarsening_decreases_potential hbc
    dsimp only at h2 ⊢
    omega

theorem coarsening_bridge_phi {n : Nat} {pi : List Nat} {rs : List (List Nat)}
    (hperm : IsPerm n pi)
    (hflat : rs.flatten = pi) (hval : ∀ r ∈ rs, IsCycRun n r) :
    phiPerm n pi ≤ phiRuns rs ∧ (maximalRuns n pi).length ≤ rs.length := by
  have hc := coarsening_bridge hperm hflat hval
  have hdec := coarsening_decreases_potential hc
  dsimp only [countSB] at hdec
  refine ⟨hdec.1, ?_⟩
  have h1 := countS_add_countB (maximalRuns n pi)
  have h2 := countS_add_countB rs
  omega

theorem coarsening_bridge_strict_phi {n : Nat} {pi : List Nat} {rs : List (List Nat)}
    (hperm : IsPerm n pi)
    (hflat : rs.flatten = pi) (hval : ∀ r ∈ rs, IsCycRun n r)
    (hlt : (maximalRuns n pi).length < rs.length) :
    phiPerm n pi + 9 ≤ phiRuns rs := by
  have hc := coarsening_bridge hperm hflat hval
  have h1 := countS_add_countB (maximalRuns n pi)
  have h2 := countS_add_countB rs
  exact coarsening_strict_drop hc (by dsimp [countSB]; omega)

theorem potential_perm_pack {n : Nat} {pi : List Nat} (hperm : IsPerm n pi) :
    countS (maximalRuns n pi) + 2 * countB (maximalRuns n pi) ≤ n := by
  have h := countS_add_two_countB_le (maximalRuns n pi)
    (fun r hr => isCycRun_ne_nil (maximalRuns_valid hperm r hr))
  rw [maximalRuns_flatten, isPerm_length hperm] at h
  exact h

theorem potential_perm_le {n : Nat} {pi : List Nat} (hperm : IsPerm n pi) :
    phiPerm n pi ≤ A * n :=
  potential_envelope n _ _ (potential_perm_pack hperm)

theorem potential_perm_with_block {n : Nat} {pi : List Nat} (hperm : IsPerm n pi)
    (hb : 1 ≤ countB (maximalRuns n pi)) :
    phiPerm n pi + 9 ≤ A * n :=
  potential_envelope_with_block n _ _ (potential_perm_pack hperm) hb

end Pancake.Proof
