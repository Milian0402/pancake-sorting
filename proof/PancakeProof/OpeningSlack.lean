import PancakeProof.RootClassify

/-!
Structural lemmas for the tightened `⌊(13n + 6) / 8⌋` pancake sorting bound:
- `two_runs_both_blocks`: any permutation of size `n ≥ 4` with 2 maximal runs has both runs of length ≥ 2 (`Phi = 34`).
- `one_flip_merge_noAdjBoundary`: any 1-flip prefix merge (`c1, c2, c4, c5`) creates zero accidental merges, so `m' = m - 1` unconditionally.
- `countB_zero_ge_five`: an all-singleton permutation of size `n ≥ 4` must have `n ≥ 5`.
- `opening_slack`: for every permutation of size `n ≥ 4` with `m ≥ 2` maximal runs, there is a prefix flip sequence `fl` (of length 0 or 3) landing on `m' ≥ 2` with `8 * fl.length + phiPerm n (applyFlips fl pi) + 3 ≤ 13 * n`.
-/

namespace Pancake.Proof

open Pancake.Standalone13_8

/-! ### Basic potential and block-count helpers -/

theorem phiRuns_ge_13_mul (rs : List (List Nat)) : 13 * rs.length ≤ phiRuns rs := by
  unfold phiRuns potential A B
  have h := countS_add_countB rs
  omega

theorem phiPerm_ge_13_mul (n : Nat) (pi : List Nat) :
    13 * (maximalRuns n pi).length ≤ phiPerm n pi :=
  phiRuns_ge_13_mul (maximalRuns n pi)

theorem len_le_one_of_countB_zero {rs : List (List Nat)} (h0 : countB rs = 0) :
    ∀ r ∈ rs, r.length ≤ 1 := by
  induction rs with
  | nil => intro _ h; cases h
  | cons r rest ih =>
    intro x hx
    simp only [countB] at h0
    by_cases hlen1 : r.length = 1
    · simp only [hlen1, ↓reduceIte] at h0
      cases hx with
      | head => omega
      | tail _ hm => exact ih (by omega) x hm
    · simp only [hlen1, ↓reduceIte] at h0; omega

theorem length_pos_of_ne_nil' {α : Type u} {xs : List α} (h : xs ≠ []) : 1 ≤ xs.length := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons _ _ => simp

theorem countS_add_two_countB_le_flatten {rs : List (List Nat)}
    (hne : ∀ r ∈ rs, r ≠ []) :
    countS rs + 2 * countB rs ≤ rs.flatten.length := by
  induction rs with
  | nil => simp [countS, countB]
  | cons r rest ih =>
    have hr_ne : r ≠ [] := hne r (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))
    have hr_pos : 1 ≤ r.length := length_pos_of_ne_nil' hr_ne
    simp only [countS, countB, List.flatten_cons, List.length_append]
    by_cases h1 : r.length = 1
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]; omega

theorem phiPerm_with_block_le {n : Nat} {pi : List Nat}
    (hperm : IsPerm n pi) (hB : 1 ≤ countB (maximalRuns n pi)) :
    phiPerm n pi + 9 ≤ 13 * n := by
  have hne : ∀ r ∈ maximalRuns n pi, r ≠ [] := fun r hr => isCycRun_ne_nil (maximalRuns_valid hperm r hr)
  have hlen := countS_add_two_countB_le_flatten hne
  rw [maximalRuns_flatten, isPerm_length hperm] at hlen
  unfold phiPerm phiRuns potential A B
  omega

/-! ### Two-run structure: both runs must be blocks (`Phi = 34`) -/

theorem cycNext_ne_self' {n a : Nat} (hn : 2 ≤ n) (ha : a < n) : cycNext n a ≠ a := by
  rw [cycNext_eq_ite ha]; split <;> omega

theorem cycPrev_ne_self' {n a : Nat} (hn : 2 ≤ n) (ha : a < n) : cycPrev n a ≠ a := by
  rw [cycPrev_eq_ite ha]; split <;> omega

theorem stepRun_pred_of_mem_ne_head {n : Nat} {fwd : Bool} {r : List Nat}
    (hstep : IsStepRun n fwd r) (hne : r ≠ []) {x : Nat}
    (hx : x ∈ r) (hne_h : x ≠ r.head hne) :
    ∃ p ∈ r, cycStep n fwd p = x := by
  induction r with
  | nil => exact False.elim (hne rfl)
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hx
      exact False.elim (hne_h hx)
    | cons b rest =>
      simp only [List.head_cons] at hne_h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hrest
      · exact False.elim (hne_h rfl)
      · exact ⟨a, List.mem_cons_self .., hstep.2.1.symm⟩
      · have hne' : b :: rest ≠ [] := List.cons_ne_nil _ _
        by_cases hxb : x = b
        · exact ⟨a, List.mem_cons_self .., hxb ▸ hstep.2.1.symm⟩
        · rcases ih hstep.2.2 hne' (List.mem_cons_of_mem _ hrest) hxb with ⟨p, hp, hpeq⟩
          exact ⟨p, List.mem_cons_of_mem _ hp, hpeq⟩

theorem full_minus_one_run_head_adj {n a : Nat} {r : List Nat}
    (hn : 4 ≤ n) (ha : a < n) (hcyc : IsCycRun n r)
    (ha_not : a ∉ r) (hmem_all : ∀ x, x < n → x ≠ a → x ∈ r) :
    cycAdj n a (r.head (isCycRun_ne_nil hcyc)) := by
  rcases hcyc with ⟨fwd, hstep⟩
  have hne : r ≠ [] := isStepRun_ne_nil hstep
  cases fwd with
  | true =>
    have hu_lt : cycNext n a < n := cycNext_lt (by omega)
    have hu_ne : cycNext n a ≠ a := cycNext_ne_self' (by omega) ha
    have hu_in : cycNext n a ∈ r := hmem_all _ hu_lt hu_ne
    by_cases hh : cycNext n a = r.head hne
    · rw [← hh]; exact cycAdj_cycNext
    · exfalso
      rcases stepRun_pred_of_mem_ne_head hstep hne hu_in hh with ⟨p, hp, hpeq⟩
      have hp_lt : p < n := isStepRun_mem_lt hstep p hp
      have hpa : p = a := cycNext_inj hp_lt ha hpeq
      exact ha_not (hpa ▸ hp)
  | false =>
    have hv_lt : cycPrev n a < n := cycPrev_lt (by omega)
    have hv_ne : cycPrev n a ≠ a := cycPrev_ne_self' (by omega) ha
    have hv_in : cycPrev n a ∈ r := hmem_all _ hv_lt hv_ne
    by_cases hh : cycPrev n a = r.head hne
    · rw [← hh]; exact cycAdj_cycPrev ha
    · exfalso
      rcases stepRun_pred_of_mem_ne_head hstep hne hv_in hh with ⟨p, hp, hpeq⟩
      have hp_lt : p < n := isStepRun_mem_lt hstep p hp
      have hpa : p = a := cycPrev_inj hp_lt ha hpeq
      exact ha_not (hpa ▸ hp)

theorem two_runs_both_blocks {n : Nat} {pi r1 r2 : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (hmr : maximalRuns n pi = [r1, r2]) :
    2 ≤ r1.length ∧ 2 ≤ r2.length := by
  have hval := maximalRuns_valid hperm
  have hcyc1 : IsCycRun n r1 := hval r1 (by rw [hmr]; simp)
  have hcyc2 : IsCycRun n r2 := hval r2 (by rw [hmr]; simp)
  have hne1 : r1 ≠ [] := isCycRun_ne_nil hcyc1
  have hne2 : r2 ≠ [] := isCycRun_ne_nil hcyc2
  have hflat : r1 ++ r2 = pi := by
    have h := maximalRuns_flatten n pi; rw [hmr] at h; simpa using h
  have hnd : (r1 ++ r2).Nodup := hflat ▸ isPerm_nodup hperm
  have hnoAdj : NoAdjBoundary n [r1, r2] := hmr ▸ maximalRuns_noAdj n pi
  have hnot_adj : ¬ cycAdj n (r1.getLast hne1) (r2.head hne2) := hnoAdj.1 hne1 hne2
  constructor
  · by_cases hlt : 2 ≤ r1.length
    · exact hlt
    · exfalso
      have hlen1 : r1.length = 1 := by have := length_pos_of_ne_nil' hne1; omega
      cases hr1 : r1 with
      | nil => exact hne1 hr1
      | cons a tl =>
        cases tl with
        | cons _ _ => rw [hr1] at hlen1; simp at hlen1
        | nil =>
          have ha_lt : a < n := (isPerm_mem_iff hperm a).mp (by rw [← hflat, hr1]; simp)
          have ha_not : a ∉ r2 := by
            rw [hr1] at hnd
            exact (List.nodup_cons.mp hnd).1
          have hmem_all : ∀ x, x < n → x ≠ a → x ∈ r2 := by
            intro x hx hxa
            have hxin : x ∈ [a] ++ r2 := by rw [← hr1, hflat]; exact (isPerm_mem_iff hperm x).mpr hx
            simp only [List.singleton_append, List.mem_cons] at hxin
            rcases hxin with rfl | hm
            · exact False.elim (hxa rfl)
            · exact hm
          have hadj := full_minus_one_run_head_adj hn ha_lt hcyc2 ha_not hmem_all
          have hlast1 : r1.getLast hne1 = a := by subst hr1; rfl
          exact hnot_adj (hlast1 ▸ hadj)
  · by_cases hlt : 2 ≤ r2.length
    · exact hlt
    · exfalso
      have hlen2 : r2.length = 1 := by have := length_pos_of_ne_nil' hne2; omega
      cases hr2 : r2 with
      | nil => exact hne2 hr2
      | cons a tl =>
        cases tl with
        | cons _ _ => rw [hr2] at hlen2; simp at hlen2
        | nil =>
          have ha_lt : a < n := (isPerm_mem_iff hperm a).mp (by rw [← hflat, hr2]; simp)
          have ha_not : a ∉ r1.reverse := by
            rw [List.mem_reverse]
            intro hm
            rw [hr2] at hnd
            exact (List.nodup_append.mp hnd).2.2 a hm a (List.mem_singleton.mpr rfl) rfl
          have hmem_all : ∀ x, x < n → x ≠ a → x ∈ r1.reverse := by
            intro x hx hxa
            rw [List.mem_reverse]
            have hxin : x ∈ r1 ++ [a] := by rw [← hr2, hflat]; exact (isPerm_mem_iff hperm x).mpr hx
            simp only [List.mem_append, List.mem_singleton] at hxin
            rcases hxin with hm | rfl
            · exact hm
            · exact False.elim (hxa rfl)
          have hcyc1r : IsCycRun n r1.reverse := isCycRun_reverse hcyc1
          have hadj := full_minus_one_run_head_adj hn ha_lt hcyc1r ha_not hmem_all
          have hhead1r : r1.reverse.head (isCycRun_ne_nil hcyc1r) = r1.getLast hne1 := List.head_reverse _
          have hhead2 : r2.head hne2 = a := by subst hr2; rfl
          rw [hhead1r] at hadj
          exact hnot_adj (hhead2 ▸ cycAdj_symm hadj)

theorem phiPerm_eq_34_of_two_runs {n : Nat} {pi : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (hm2 : (maximalRuns n pi).length = 2) :
    phiPerm n pi = 34 := by
  cases hmr : maximalRuns n pi with
  | nil => rw [hmr] at hm2; simp at hm2
  | cons r1 rest =>
    cases rest with
    | nil => rw [hmr] at hm2; simp at hm2
    | cons r2 tail =>
      cases tail with
      | cons _ _ => rw [hmr] at hm2; simp at hm2
      | nil =>
        have ⟨h1, h2⟩ := two_runs_both_blocks hn hperm hmr
        have hne1 : r1.length ≠ 1 := by omega
        have hne2 : r2.length ≠ 1 := by omega
        unfold phiPerm phiRuns
        rw [hmr]
        simp [countS, countB, hne1, hne2, potential, A, B]

theorem phiPerm_ge_34_of_ge_two {n : Nat} {pi : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (h2 : 2 ≤ (maximalRuns n pi).length) :
    34 ≤ phiPerm n pi := by
  by_cases heq : (maximalRuns n pi).length = 2
  · rw [phiPerm_eq_34_of_two_runs hn hperm heq]; omega
  · have h3 : 3 ≤ (maximalRuns n pi).length := by omega
    have h := phiPerm_ge_13_mul n pi
    omega

/-! ### 1-Flip Prefix Merge Creates Zero Accidental Merges -/

theorem noAdjBoundary_tail {n : Nat} {r : List Nat} {rs : List (List Nat)}
    (h : NoAdjBoundary n (r :: rs)) : NoAdjBoundary n rs := by
  cases rs with
  | nil => trivial
  | cons r2 rest => exact h.2

theorem noAdjBoundary_append_left {n : Nat} {xs ys : List (List Nat)}
    (h : NoAdjBoundary n (xs ++ ys)) : NoAdjBoundary n xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b tl =>
      simp only [List.cons_append, NoAdjBoundary] at h ⊢
      exact ⟨h.1, ih h.2⟩

theorem noAdjBoundary_append_right {n : Nat} {xs ys : List (List Nat)}
    (h : NoAdjBoundary n (xs ++ ys)) : NoAdjBoundary n ys := by
  induction xs with
  | nil => exact h
  | cons _ rest ih => exact ih (noAdjBoundary_tail h)

theorem noAdjBoundary_append_seam {n : Nat} {xs ys : List (List Nat)}
    (h1 : NoAdjBoundary n xs) (h2 : NoAdjBoundary n ys)
    (hseam : ∀ a b, xs.getLast? = some a → ys.head? = some b →
      ∀ (ha : a ≠ []) (hb : b ≠ []), ¬ cycAdj n (a.getLast ha) (b.head hb)) :
    NoAdjBoundary n (xs ++ ys) := by
  induction xs with
  | nil => exact h2
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b tl =>
        simp only [List.singleton_append, NoAdjBoundary]
        exact ⟨fun ha hb => hseam a b rfl rfl ha hb, h2⟩
    | cons a2 tl =>
      simp only [List.cons_append, NoAdjBoundary] at h1 ⊢
      refine ⟨h1.1, ih h1.2 ?_⟩
      intro u v hu hv
      exact hseam u v (by simpa [List.getLast?_cons_cons] using hu) hv

theorem revSeg_getLast?_eq {xs : List (List Nat)} {r : List Nat}
    (h : xs.head? = some r) : (revSeg xs).getLast? = some r.reverse := by
  cases xs with
  | nil => cases h
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [revSeg]

theorem noAdjBoundary_revSeg {n : Nat} {xs : List (List Nat)}
    (h : NoAdjBoundary n xs) : NoAdjBoundary n (revSeg xs) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => simp [revSeg, NoAdjBoundary]
    | cons b tl =>
      have hsub : revSeg (a :: b :: tl) = revSeg (b :: tl) ++ [a.reverse] := by simp [revSeg]
      rw [hsub]
      apply noAdjBoundary_append_seam (ys := [a.reverse]) (ih h.2) trivial
      intro u v hu hv hu_ne hv_ne
      have hu_eq : u = b.reverse := by
        have hgl := revSeg_getLast?_eq (xs := b :: tl) (r := b) rfl
        rw [hgl] at hu; exact Option.some.inj hu.symm
      have hv_eq : v = a.reverse := by
        simp only [List.head?_singleton, Option.some.injEq] at hv; exact hv.symm
      subst hu_eq; subst hv_eq
      have hne_b : b ≠ [] := by intro hn; rw [hn] at hu_ne; exact hu_ne rfl
      have hne_a : a ≠ [] := by intro hn; rw [hn] at hv_ne; exact hv_ne rfl
      have hl : b.reverse.getLast hu_ne = b.head hne_b := List.getLast_reverse _
      have hh : a.reverse.head hv_ne = a.getLast hne_a := List.head_reverse _
      rw [hl, hh]
      exact fun hadj => h.1 hne_a hne_b (cycAdj_symm hadj)

theorem mergeStep_eq_self_of_noAdj {n : Nat} {rs : List (List Nat)}
    (h : NoAdjBoundary n rs) : mergeStep n rs = rs := by
  match rs with
  | [] => simp [mergeStep]
  | [r] => simp [mergeStep]
  | r1 :: r2 :: rest =>
    rw [mergeStep]
    simp only [NoAdjBoundary] at h
    cases h1 : r1.getLast? with
    | none =>
      dsimp only; congr 1; exact mergeStep_eq_self_of_noAdj h.2
    | some a =>
      cases h2 : r2.head? with
      | none =>
        dsimp only; congr 1; exact mergeStep_eq_self_of_noAdj h.2
      | some b =>
        have hne1 : r1 ≠ [] := by intro hn; rw [hn] at h1; simp at h1
        have hne2 : r2 ≠ [] := by intro hn; rw [hn] at h2; simp at h2
        have ha : r1.getLast hne1 = a := Option.some.inj ((List.getLast?_eq_some_getLast hne1).symm.trans h1)
        have hb : r2.head hne2 = b := Option.some.inj ((List.head?_eq_some_head hne2).symm.trans h2)
        have hbf : cycAdjB n a b = false := by
          cases hb' : cycAdjB n a b
          · rfl
          · exact False.elim (h.1 hne1 hne2 (ha ▸ hb ▸ (cycAdjB_eq_true_iff n a b).mp hb'))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        congr 1; exact mergeStep_eq_self_of_noAdj h.2

/-- **Zero-accidental-merge theorem for 1-flip prefix merges**:
    Any 1-flip prefix merge from `r0 :: (pre ++ t :: post)` to `revSeg pre ++ (r0.reverse ++ t) :: post`
    preserves `NoAdjBoundary`, so `maximalRuns` equals `revSeg pre ++ (r0.reverse ++ t) :: post`
    and the run count decreases by EXACTLY 1. -/
theorem one_flip_merge_noAdjBoundary {n : Nat} {pi r0 t : List Nat} {pre post : List (List Nat)}
    (hperm : IsPerm n pi) (hmr : maximalRuns n pi = r0 :: (pre ++ t :: post))
    (hr0_ne : r0 ≠ []) (ht_ne : t ≠ [])
    (hadj : cycAdj n (r0.head hr0_ne) (t.head ht_ne)) :
    let k := (r0 ++ pre.flatten).length
    let pi' := flipPrefix k pi
    let rs' := revSeg pre ++ (r0.reverse ++ t) :: post
    NoAdjBoundary n rs' ∧
    maximalRuns n pi' = rs' ∧
    (maximalRuns n pi').length + 1 = (maximalRuns n pi).length := by
  have ⟨hflat', hval', _, _⟩ := one_flip_merge_decomp hperm hmr hr0_ne ht_ne hadj
  have hna0 : NoAdjBoundary n (r0 :: (pre ++ t :: post)) := hmr ▸ maximalRuns_noAdj n pi
  have hna_pre : NoAdjBoundary n pre := noAdjBoundary_append_left (noAdjBoundary_tail hna0)
  have hna_tpost : NoAdjBoundary n (t :: post) := noAdjBoundary_append_right (noAdjBoundary_tail hna0)
  have hna_post : NoAdjBoundary n post := noAdjBoundary_tail hna_tpost
  have hna_tail : NoAdjBoundary n ((r0.reverse ++ t) :: post) := by
    cases post with
    | nil => trivial
    | cons q rest =>
      simp only [NoAdjBoundary] at hna_tpost ⊢
      refine ⟨fun hne_m hne_q => ?_, hna_post⟩
      rw [List.getLast_append_of_ne_nil hne_m ht_ne]
      exact hna_tpost.1 ht_ne hne_q
  have hna_rs' : NoAdjBoundary n (revSeg pre ++ (r0.reverse ++ t) :: post) := by
    apply noAdjBoundary_append_seam (noAdjBoundary_revSeg hna_pre) hna_tail
    intro u v hu hv hu_ne hv_ne
    cases pre with
    | nil => simp [revSeg] at hu
    | cons p0 pRest =>
      have hu_eq : u = p0.reverse := by
        have hgl := revSeg_getLast?_eq (xs := p0 :: pRest) (r := p0) rfl
        rw [hgl] at hu; exact Option.some.inj hu.symm
      have hv_eq : v = r0.reverse ++ t := by
        simp only [List.head?_cons, Option.some.injEq] at hv; exact hv.symm
      subst hu_eq; subst hv_eq
      have hne_p0 : p0 ≠ [] := by intro hn; rw [hn] at hu_ne; exact hu_ne rfl
      have hne_r0r : r0.reverse ≠ [] := by simp [hr0_ne]
      have hl : p0.reverse.getLast hu_ne = p0.head hne_p0 := List.getLast_reverse _
      have hh : (r0.reverse ++ t).head hv_ne = r0.getLast hr0_ne := by
        rw [List.head_append_of_ne_nil hne_r0r, List.head_reverse]
      rw [hl, hh]
      simp only [List.cons_append, NoAdjBoundary] at hna0
      exact fun hadj' => hna0.1 hr0_ne hne_p0 (cycAdj_symm hadj')
  have hperm' : IsPerm n (flipPrefix (r0 ++ pre.flatten).length pi) := isPerm_flipPrefix _ hperm
  have hmr' : maximalRuns n (flipPrefix (r0 ++ pre.flatten).length pi) = revSeg pre ++ (r0.reverse ++ t) :: post := by
    rw [← mergeStep_eq_maximalRuns hperm' hflat' hval']
    exact mergeStep_eq_self_of_noAdj hna_rs'
  refine ⟨hna_rs', hmr', ?_⟩
  rw [hmr', hmr]
  simp only [List.length_append, List.length_cons, revSeg, List.length_map, List.length_reverse]

/-! ### All-singleton stacks require `n ≥ 5` -/

theorem not_cycAdj_four_imp {a b : Nat} (ha : a < 4) (hb : b < 4)
    (hne : a ≠ b) (hna : ¬ cycAdj 4 a b) : b = (a + 2) % 4 := by
  unfold cycAdj cycNext at hna
  omega

theorem countB_zero_ge_five {n : Nat} {pi : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (hB0 : countB (maximalRuns n pi) = 0) :
    5 ≤ n := by
  by_cases h5 : 5 ≤ n
  · exact h5
  · exfalso
    have hn4 : n = 4 := by omega
    subst hn4
    have hlen1 : ∀ r ∈ maximalRuns 4 pi, r.length = 1 := by
      intro r hr
      have hle := len_le_one_of_countB_zero hB0 r hr
      have hpos := length_pos_of_ne_nil' (isCycRun_ne_nil (maximalRuns_valid hperm r hr))
      omega
    have hlen_rs : (maximalRuns 4 pi).length = 4 := by
      have hfl : (maximalRuns 4 pi).flatten.length = 4 := by
        rw [maximalRuns_flatten]; exact isPerm_length hperm
      have hsum : ∀ rs : List (List Nat), (∀ r ∈ rs, r.length = 1) → rs.flatten.length = rs.length := by
        intro rs h1; induction rs with
        | nil => rfl
        | cons r tl ih =>
          simp [h1 r (List.mem_cons_self ..), ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx)), Nat.add_comm]
      rw [hsum _ hlen1] at hfl
      exact hfl
    cases hmr : maximalRuns 4 pi with
    | nil => rw [hmr] at hlen_rs; simp at hlen_rs
    | cons r0 rs1 =>
      cases rs1 with
      | nil => rw [hmr] at hlen_rs; simp at hlen_rs
      | cons r1 rs2 =>
        cases rs2 with
        | nil => rw [hmr] at hlen_rs; simp at hlen_rs
        | cons r2 rs3 =>
          cases rs3 with
          | nil => rw [hmr] at hlen_rs; simp at hlen_rs
          | cons r3 rs4 =>
            cases rs4 with
            | cons _ _ => rw [hmr] at hlen_rs; simp at hlen_rs
            | nil =>
              have to_sing : ∀ r ∈ maximalRuns 4 pi, ∃ x, r = [x] := by
                intro r hr
                have hl := hlen1 r hr
                cases r with
                | nil => simp at hl
                | cons x tl => cases tl with | nil => exact ⟨x, rfl⟩ | cons _ _ => simp at hl
              rcases to_sing r0 (by rw [hmr]; simp) with ⟨a, rfl⟩
              rcases to_sing r1 (by rw [hmr]; simp) with ⟨b, rfl⟩
              rcases to_sing r2 (by rw [hmr]; simp) with ⟨c, rfl⟩
              rcases to_sing r3 (by rw [hmr]; simp) with ⟨d, rfl⟩
              have hpi_eq : pi = [a, b, c, d] := by
                have h := maximalRuns_flatten 4 pi; rw [hmr] at h; simpa using h.symm
              have hnd : [a, b, c, d].Nodup := hpi_eq ▸ isPerm_nodup hperm
              have ha : a < 4 := (isPerm_mem_iff hperm a).mp (by rw [hpi_eq]; simp)
              have hb : b < 4 := (isPerm_mem_iff hperm b).mp (by rw [hpi_eq]; simp)
              have hc : c < 4 := (isPerm_mem_iff hperm c).mp (by rw [hpi_eq]; simp)
              have hna : NoAdjBoundary 4 [[a], [b], [c], [d]] := hmr ▸ maximalRuns_noAdj 4 pi
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
              have hna1 : ¬ cycAdj 4 a b := hna.1 (List.cons_ne_nil a []) (List.cons_ne_nil b [])
              have hna2 : ¬ cycAdj 4 b c := hna.2.1 (List.cons_ne_nil b []) (List.cons_ne_nil c [])
              have h1 := not_cycAdj_four_imp ha hb hnd.1.1 hna1
              have h2 := not_cycAdj_four_imp hb hc hnd.2.1.1 hna2
              omega

/-! ### 3-Move Opening Slack Invariant (`PROOF.md` Section 5.1) -/

theorem not_cycAdj_next_prev_ge_five {n x : Nat} (hn : 5 ≤ n) (hx : x < n) :
    ¬ cycAdj n (cycNext n x) (cycPrev n x) := by
  have hu : cycNext n x < n := cycNext_lt (by omega)
  have hv : cycPrev n x < n := cycPrev_lt (by omega)
  unfold cycAdj
  rw [cycNext_eq_ite hu, cycNext_eq_ite hv, cycNext_eq_ite hx, cycPrev_eq_ite hx]
  split <;> split <;> split <;> split <;> omega

theorem cycNext_ne_cycPrev_ge_five {n x : Nat} (hn : 5 ≤ n) (hx : x < n) :
    cycNext n x ≠ cycPrev n x := by
  rw [cycNext_eq_ite hx, cycPrev_eq_ite hx]
  split <;> split <;> omega

theorem list_split_last {α : Type u} {xs : List α} (hne : xs ≠ []) :
    ∃ init last, xs = init ++ [last] := by
  cases hrev : xs.reverse with
  | nil => exact False.elim (hne (by simpa using congrArg List.reverse hrev))
  | cons last initRev =>
    exact ⟨initRev.reverse, last, by simpa using congrArg List.reverse hrev⟩

/-- **3-Move Opening Slack Theorem**:
    Every permutation `pi` of size `n ≥ 4` with `m ≥ 2` maximal runs can reach a permutation
    `pi'` with `m' ≥ 2` maximal runs via `fl` (`fl.length ∈ {0, 3}`) satisfying
    `8 * fl.length + phiPerm n pi' + 3 ≤ 13 * n`. -/
theorem opening_slack {n : Nat} {pi : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (h2 : 2 ≤ (maximalRuns n pi).length) :
    ∃ fl : List Nat,
      2 ≤ (maximalRuns n (applyFlips fl pi)).length ∧
      8 * fl.length + phiPerm n (applyFlips fl pi) + 3 ≤ 13 * n := by
  by_cases hB : 1 ≤ countB (maximalRuns n pi)
  · -- At least one block already present: 0 flips, slack ≥ +9 ≥ +3!
    have hle := phiPerm_with_block_le hperm hB
    exact ⟨[], by simpa [applyFlips] using h2, by simp [applyFlips]; omega⟩
  · -- All-singleton stack: `countB = 0`, so `n ≥ 5`!
    have hB0 : countB (maximalRuns n pi) = 0 := by omega
    have hn5 : 5 ≤ n := countB_zero_ge_five hn hperm hB0
    have hsing0 : ∀ r ∈ maximalRuns n pi, r.length = 1 := by
      intro r hr
      have hle := len_le_one_of_countB_zero hB0 r hr
      have hpos := length_pos_of_ne_nil' (isCycRun_ne_nil (maximalRuns_valid hperm r hr))
      omega
    have hlen0 : (maximalRuns n pi).length = n := by
      have hfl : (maximalRuns n pi).flatten.length = n := by
        rw [maximalRuns_flatten]; exact isPerm_length hperm
      have hsum : ∀ rs : List (List Nat), (∀ r ∈ rs, r.length = 1) → rs.flatten.length = rs.length := by
        intro rs h1; induction rs with
        | nil => rfl
        | cons r tl ih =>
          simp [h1 r (List.mem_cons_self ..), ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx)), Nat.add_comm]
      rw [hsum _ hsing0] at hfl; exact hfl
    -- **Move 1**: Since `countB = 0`, `classify_root` must return `c1`!
    have hmove1 : ∃ (a w1 : Nat) (pre1 post1 : List (List Nat)),
        maximalRuns n pi = [a] :: (pre1 ++ [w1] :: post1) ∧ cycAdj n a w1 := by
      have hcls := classify_root hn hperm h2
      cases hcls with
      | c1 a w1 pre1 post1 hmr hadj => exact ⟨a, w1, pre1, post1, hmr, hadj⟩
      | c2 _ w q mid _ _ hmr _ =>
        exfalso; have := hsing0 (w :: mid ++ [q]) (by rw [hmr]; simp); simp at this
      | c3 _ a1 a2 _ _ midA _ _ _ _ hmr _ _ =>
        exfalso; have := hsing0 (a1 :: midA ++ [a2]) (by rw [hmr]; simp); simp at this
      | c4 b c _ mid0 _ _ hmr _ =>
        exfalso; have := hsing0 (b :: mid0 ++ [c]) (by rw [hmr]; simp); simp at this
      | c5 b c _ _ mid0 _ _ _ hmr _ =>
        exfalso; have := hsing0 (b :: mid0 ++ [c]) (by rw [hmr]; simp); simp at this
      | c6 b c _ _ _ _ mid0 _ _ _ _ _ _ hmr _ _ _ =>
        exfalso; have := hsing0 (b :: mid0 ++ [c]) (by rw [hmr]; simp); simp at this
      | c7 b c _ _ _ _ mid0 _ _ _ _ _ _ hmr _ _ _ _ =>
        exfalso; have := hsing0 (b :: mid0 ++ [c]) (by rw [hmr]; simp); simp at this
      | c8 b c _ _ _ mid0 _ _ _ _ hmr _ _ =>
        exfalso; have := hsing0 (b :: mid0 ++ [c]) (by rw [hmr]; simp); simp at this
      | c9 b c _ _ _ mid0 _ _ _ _ hmr _ _ =>
        exfalso; have := hsing0 (b :: mid0 ++ [c]) (by rw [hmr]; simp); simp at this
    rcases hmove1 with ⟨a, w1, pre1, post1, hmr0, hadj1⟩
    let k1 := ([a] ++ pre1.flatten).length
    let pi1 := flipPrefix k1 pi
    have hperm1 : IsPerm n pi1 := isPerm_flipPrefix k1 hperm
    have ⟨_, hmr1, hlen1_eq⟩ := one_flip_merge_noAdjBoundary hperm hmr0
      (List.cons_ne_nil a []) (List.cons_ne_nil w1 []) hadj1
    change maximalRuns n pi1 = revSeg pre1 ++ [a, w1] :: post1 at hmr1
    change (maximalRuns n pi1).length + 1 = (maximalRuns n pi).length at hlen1_eq
    have hpre1_ne : pre1 ≠ [] := by
      intro hnil
      have hna0 : NoAdjBoundary n ([a] :: (pre1 ++ [w1] :: post1)) := hmr0 ▸ maximalRuns_noAdj n pi
      rw [hnil, List.nil_append] at hna0
      exact hna0.1 (List.cons_ne_nil a []) (List.cons_ne_nil w1 []) hadj1
    rcases list_split_last hpre1_ne with ⟨p1_init, p1_last, hpre1_eq⟩
    have hp1_len : p1_last.length = 1 := hsing0 p1_last (by rw [hmr0, hpre1_eq]; simp)
    have hp1_sing : ∃ x, p1_last = [x] := by
      cases p1_last with
      | nil => simp at hp1_len
      | cons x tl =>
        cases tl with
        | nil => exact ⟨x, rfl⟩
        | cons _ _ => simp at hp1_len
    rcases hp1_sing with ⟨x, hp1_eq⟩
    subst hp1_eq
    have hmr1_top : maximalRuns n pi1 = [x] :: (revSeg p1_init ++ [a, w1] :: post1) := by
      rw [hmr1, hpre1_eq]
      simp [revSeg, List.reverse_append]
    have hB1 : countB (maximalRuns n pi1) = 1 := by
      have hB_pre1 : countB pre1 = 0 := by
        rw [hmr0] at hB0
        simp only [countB, countB_append, List.length_singleton, ↓reduceIte] at hB0; omega
      have hB_post1 : countB post1 = 0 := by
        rw [hmr0] at hB0
        simp only [countB, countB_append, List.length_singleton, ↓reduceIte] at hB0; omega
      rw [hmr1]
      have hne2 : ([a, w1] : List Nat).length ≠ 1 := by simp
      simp only [countB_append, countB_revSeg, countB, hne2, ↓reduceIte, hB_pre1, hB_post1]
    -- **Move 2**: `cycNext n x` and `cycPrev n x` cannot both lie in `[a, w1]`; one is a singleton `[w2]`!
    let rest1 := revSeg p1_init ++ [a, w1] :: post1
    have hrest1_sing : ∀ r ∈ rest1, r ≠ [a, w1] → r.length = 1 := by
      intro r hr hne
      dsimp only [rest1] at hr
      simp only [List.mem_append, List.mem_cons] at hr
      rcases hr with h1 | rfl | h2
      · simp only [revSeg, List.mem_reverse, List.mem_map] at h1
        rcases h1 with ⟨q, hq, rfl⟩
        rw [List.length_reverse]
        exact hsing0 q (by rw [hmr0, hpre1_eq]; simp [hq])
      · exact False.elim (hne rfl)
      · exact hsing0 r (by rw [hmr0]; simp [h2])
    have hx_lt : x < n := (isPerm_mem_iff hperm1 x).mp (by
      have h := maximalRuns_flatten n pi1; rw [hmr1_top] at h; rw [← h]; simp)
    have hu_lt : cycNext n x < n := cycNext_lt (by omega)
    have hv_lt : cycPrev n x < n := cycPrev_lt (by omega)
    have hw2_exists : ∃ w2, w2 < n ∧ w2 ≠ x ∧ cycAdj n x w2 ∧ w2 ∉ ([a, w1] : List Nat) := by
      by_cases hu_in : cycNext n x ∈ ([a, w1] : List Nat)
      · by_cases hv_in : cycPrev n x ∈ ([a, w1] : List Nat)
        · exfalso
          have hne_uv := cycNext_ne_cycPrev_ge_five hn5 hx_lt
          have hna_uv := not_cycAdj_next_prev_ge_five hn5 hx_lt
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_in hv_in
          rcases hu_in with hu | hu <;> rcases hv_in with hv | hv
          · exact hne_uv (hu.trans hv.symm)
          · exact hna_uv (hu.symm ▸ hv.symm ▸ hadj1)
          · exact hna_uv (hu.symm ▸ hv.symm ▸ cycAdj_symm hadj1)
          · exact hne_uv (hu.trans hv.symm)
        · exact ⟨cycPrev n x, hv_lt, cycPrev_ne_self' (by omega) hx_lt, cycAdj_cycPrev hx_lt, hv_in⟩
      · exact ⟨cycNext n x, hu_lt, cycNext_ne_self' (by omega) hx_lt, cycAdj_cycNext, hu_in⟩
    rcases hw2_exists with ⟨w2, hw2_lt, hw2_nex, hadj2, hw2_not_blk⟩
    have hw2_in_rest1 : w2 ∈ rest1.flatten := by
      have hin : w2 ∈ ([x] :: rest1).flatten := by
        rw [← hmr1_top, maximalRuns_flatten]; exact (isPerm_mem_iff hperm1 w2).mpr hw2_lt
      simp only [List.flatten_cons, List.singleton_append, List.mem_cons] at hin
      rcases hin with rfl | hm
      · exact False.elim (hw2_nex rfl)
      · exact hm
    rcases List.mem_flatten.mp hw2_in_rest1 with ⟨t2, ht2_in, hw2_in_t2⟩
    have ht2_ne_blk : t2 ≠ [a, w1] := fun heq => hw2_not_blk (heq ▸ hw2_in_t2)
    have ht2_len : t2.length = 1 := hrest1_sing t2 ht2_in ht2_ne_blk
    have ht2_eq : t2 = [w2] := by
      cases t2 with
      | nil => simp at ht2_len
      | cons z tl =>
        cases tl with
        | cons _ _ => simp at ht2_len
        | nil => simp only [List.mem_singleton] at hw2_in_t2; subst hw2_in_t2; rfl
    subst ht2_eq
    rcases List.append_of_mem ht2_in with ⟨pre2, post2, hrest1_eq⟩
    have hmr1_split : maximalRuns n pi1 = [x] :: (pre2 ++ [w2] :: post2) := by
      rw [hmr1_top, ← hrest1_eq]
    let k2 := ([x] ++ pre2.flatten).length
    let pi2 := flipPrefix k2 pi1
    have hperm2 : IsPerm n pi2 := isPerm_flipPrefix k2 hperm1
    have ⟨_, hmr2, hlen2_eq⟩ := one_flip_merge_noAdjBoundary hperm1 hmr1_split
      (List.cons_ne_nil x []) (List.cons_ne_nil w2 []) hadj2
    change maximalRuns n pi2 = revSeg pre2 ++ [x, w2] :: post2 at hmr2
    change (maximalRuns n pi2).length + 1 = (maximalRuns n pi1).length at hlen2_eq
    have hpre2_ne : pre2 ≠ [] := by
      intro hnil
      have hna1' : NoAdjBoundary n ([x] :: (pre2 ++ [w2] :: post2)) := hmr1_split ▸ maximalRuns_noAdj n pi1
      rw [hnil, List.nil_append] at hna1'
      exact hna1'.1 (List.cons_ne_nil x []) (List.cons_ne_nil w2 []) hadj2
    rcases list_split_last hpre2_ne with ⟨p2_init, p2_last, hpre2_eq⟩
    have hp2_ne : p2_last ≠ [] :=
      isCycRun_ne_nil (maximalRuns_valid hperm1 p2_last (by rw [hmr1_split, hpre2_eq]; simp))
    have hna_p2_w2 : ¬ cycAdj n (p2_last.getLast hp2_ne) w2 := by
      have hna1' : NoAdjBoundary n ([x] :: ((p2_init ++ [p2_last]) ++ [w2] :: post2)) := by
        rw [← hpre2_eq, ← hmr1_split]; exact maximalRuns_noAdj n pi1
      have htail := noAdjBoundary_append_right (xs := [x] :: p2_init) (ys := p2_last :: [w2] :: post2) (by
        simpa [List.append_assoc] using hna1')
      exact htail.1 hp2_ne (List.cons_ne_nil w2 [])
    let top2 := p2_last.reverse
    let rest2 := revSeg p2_init ++ [x, w2] :: post2
    have htop2_ne : top2 ≠ [] := by simp [top2, hp2_ne]
    have htop2_head_not_adj : ¬ cycAdj n (top2.head htop2_ne) w2 := by
      have hh : top2.head htop2_ne = p2_last.getLast hp2_ne := List.head_reverse _
      rw [hh]; exact hna_p2_w2
    have hmr2_top : maximalRuns n pi2 = top2 :: rest2 := by
      rw [hmr2, hpre2_eq]
      simp [top2, rest2, revSeg, List.reverse_append]
    have hB2 : countB (maximalRuns n pi2) = 2 := by
      have hB1_sp : countB pre2 + countB post2 = 1 := by
        rw [hmr1_split] at hB1
        simp only [countB, countB_append, List.length_singleton, ↓reduceIte] at hB1; omega
      rw [hmr2]
      have hne2 : ([x, w2] : List Nat).length ≠ 1 := by simp
      simp only [countB_append, countB_revSeg, countB, hne2, ↓reduceIte]; omega
    have hphi2 : phiPerm n pi2 = 13 * n - 18 := by
      unfold phiPerm phiRuns potential A B
      have hcs := countS_add_countB (maximalRuns n pi2)
      omega
    have h2_pi2 : 2 ≤ (maximalRuns n pi2).length := by omega
    -- **Move 3**: `classify_root` on `pi2` CANNOT be `c3, c6, c7, c8, c9`!
    -- Therefore it is `c1, c2, c4, or c5` (a 1-flip merge with slack ≥ +1 and `m3 = n - 3 ≥ 2`)!
    have hxw_in_rest2 : [x, w2] ∈ rest2 := by simp [rest2]
    have finish_1flip : ∀ (k3 : Nat),
        (maximalRuns n (flipPrefix k3 pi2)).length + 1 = (maximalRuns n pi2).length →
        phiPerm n (flipPrefix k3 pi2) + 9 ≤ phiPerm n pi2 →
        ∃ fl : List Nat,
          2 ≤ (maximalRuns n (applyFlips fl pi)).length ∧
          8 * fl.length + phiPerm n (applyFlips fl pi) + 3 ≤ 13 * n := by
      intro k3 hlen3 hdrop3
      refine ⟨[k1, k2, k3], ?_, ?_⟩
      · change 2 ≤ (maximalRuns n (flipPrefix k3 pi2)).length; omega
      · change 8 * 3 + phiPerm n (flipPrefix k3 pi2) + 3 ≤ 13 * n; omega
    cases classify_root hn hperm2 h2_pi2 with
    | c1 b w pre post hmr hadj =>
      have ⟨_, hmr3, hlen3⟩ := one_flip_merge_noAdjBoundary hperm2 hmr
        (List.cons_ne_nil b []) (List.cons_ne_nil w []) hadj
      apply finish_1flip ([b] ++ pre.flatten).length hlen3
      unfold phiPerm phiRuns potential A B
      rw [hmr3, hmr]
      have hne2 : ([b].reverse ++ [w]).length ≠ 1 := by simp
      simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                 List.length_singleton, ↓reduceIte, hne2]
      omega
    | c2 b w q mid pre post hmr hadj =>
      have ⟨_, hmr3, hlen3⟩ := one_flip_merge_noAdjBoundary hperm2 hmr
        (List.cons_ne_nil b []) (List.cons_ne_nil w (mid ++ [q])) hadj
      apply finish_1flip ([b] ++ pre.flatten).length hlen3
      unfold phiPerm phiRuns potential A B
      rw [hmr3, hmr]
      have hne1 : (w :: mid ++ [q]).length ≠ 1 := by simp
      have hne2 : ([b].reverse ++ (w :: mid ++ [q])).length ≠ 1 := by simp
      simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                 List.length_singleton, ↓reduceIte, hne1, hne2]
      omega
    | c4 b c w mid0 pre post hmr hadj =>
      have ⟨_, hmr3, hlen3⟩ := one_flip_merge_noAdjBoundary hperm2 hmr
        (List.cons_ne_nil b (mid0 ++ [c])) (List.cons_ne_nil w []) hadj
      apply finish_1flip ((b :: mid0 ++ [c]) ++ pre.flatten).length hlen3
      unfold phiPerm phiRuns potential A B
      rw [hmr3, hmr]
      have hne1 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
      have hne2 : ((b :: mid0 ++ [c]).reverse ++ [w]).length ≠ 1 := by simp
      simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                 List.length_singleton, ↓reduceIte, hne1, hne2]
      omega
    | c5 b c w q mid0 mid1 pre post hmr hadj =>
      have ⟨_, hmr3, hlen3⟩ := one_flip_merge_noAdjBoundary hperm2 hmr
        (List.cons_ne_nil b (mid0 ++ [c])) (List.cons_ne_nil w (mid1 ++ [q])) hadj
      apply finish_1flip ((b :: mid0 ++ [c]) ++ pre.flatten).length hlen3
      unfold phiPerm phiRuns potential A B
      rw [hmr3, hmr]
      have hne1 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
      have hne2 : (w :: mid1 ++ [q]).length ≠ 1 := by simp
      have hne3 : ((b :: mid0 ++ [c]).reverse ++ (w :: mid1 ++ [q])).length ≠ 1 := by simp
      simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                 hne1, hne2, hne3, ↓reduceIte]
      omega
    | c3 b h1 h2 j1 j2 midH midJ X Y Z hmr hadjH hadjJ =>
      exfalso
      have hcons := hmr2_top.symm.trans hmr
      have htop_eq : top2 = [b] := (List.cons.inj hcons).1
      have hrest_eq : rest2 = X ++ (h1 :: midH ++ [h2]) :: (Y ++ (j1 :: midJ ++ [j2]) :: Z) :=
        (List.cons.inj hcons).2
      have hB_xyz : countB X = 0 ∧ countB Y = 0 ∧ countB Z = 0 := by
        rw [hmr] at hB2
        have hneH : (h1 :: midH ++ [h2]).length ≠ 1 := by simp
        have hneJ : (j1 :: midJ ++ [j2]).length ≠ 1 := by simp
        simp only [countB, countB_append, List.length_singleton, ↓reduceIte, hneH, hneJ] at hB2
        omega
      have hin := hrest_eq ▸ hxw_in_rest2
      simp only [List.mem_append, List.mem_cons] at hin
      have htop_h : top2.head htop2_ne = b := by simp [htop_eq]
      rcases hin with hX | hH | hY | hJ | hZ
      · have := len_le_one_of_countB_zero hB_xyz.1 _ hX; simp at this
      · have hw2_eq : w2 = h2 := by
          have hl := congrArg List.getLast? hH
          rw [getLast?_cons_append_singleton] at hl
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          exact hl
        exact htop2_head_not_adj (htop_h.symm ▸ hw2_eq.symm ▸ hadjH)
      · have := len_le_one_of_countB_zero hB_xyz.2.1 _ hY; simp at this
      · have hw2_eq : w2 = j2 := by
          have hl := congrArg List.getLast? hJ
          rw [getLast?_cons_append_singleton] at hl
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          exact hl
        exact htop2_head_not_adj (htop_h.symm ▸ hw2_eq.symm ▸ hadjJ)
      · have := len_le_one_of_countB_zero hB_xyz.2.2 _ hZ; simp at this
    | c6 b c h1 h2 _ _ mid0 midH _ preH postH _ _ hmrH _ hadjH _ =>
      exfalso
      have hcons := hmr2_top.symm.trans hmrH
      have htop_eq : top2 = b :: mid0 ++ [c] := (List.cons.inj hcons).1
      have hrest_eq : rest2 = preH ++ (h1 :: midH ++ [h2]) :: postH := (List.cons.inj hcons).2
      have hB_pp : countB preH = 0 ∧ countB postH = 0 := by
        rw [hmrH] at hB2
        have hne0 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
        have hneH : (h1 :: midH ++ [h2]).length ≠ 1 := by simp
        simp only [countB, countB_append, hne0, hneH, ↓reduceIte] at hB2; omega
      have hin := hrest_eq ▸ hxw_in_rest2
      simp only [List.mem_append, List.mem_cons] at hin
      have htop_h : top2.head htop2_ne = b := by simp [htop_eq]
      rcases hin with hP | hH | hQ
      · have := len_le_one_of_countB_zero hB_pp.1 _ hP; simp at this
      · have hw2_eq : w2 = h2 := by
          have hl := congrArg List.getLast? hH
          rw [getLast?_cons_append_singleton] at hl
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          exact hl
        exact htop2_head_not_adj (htop_h.symm ▸ hw2_eq.symm ▸ hadjH)
      · have := len_le_one_of_countB_zero hB_pp.2 _ hQ; simp at this
    | c7 b c h1 h2 _ _ mid0 midH _ preH postH _ _ hmrH _ _ hadjH _ =>
      exfalso
      have hcons := hmr2_top.symm.trans hmrH
      have htop_eq : top2 = b :: mid0 ++ [c] := (List.cons.inj hcons).1
      have hrest_eq : rest2 = preH ++ (h1 :: midH ++ [h2]) :: postH := (List.cons.inj hcons).2
      have hB_pp : countB preH = 0 ∧ countB postH = 0 := by
        rw [hmrH] at hB2
        have hne0 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
        have hneH : (h1 :: midH ++ [h2]).length ≠ 1 := by simp
        simp only [countB, countB_append, hne0, hneH, ↓reduceIte] at hB2; omega
      have hin := hrest_eq ▸ hxw_in_rest2
      simp only [List.mem_append, List.mem_cons] at hin
      have htop_h : top2.head htop2_ne = b := by simp [htop_eq]
      rcases hin with hP | hH | hQ
      · have := len_le_one_of_countB_zero hB_pp.1 _ hP; simp at this
      · have hw2_eq : w2 = h2 := by
          have hl := congrArg List.getLast? hH
          rw [getLast?_cons_append_singleton] at hl
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          exact hl
        exact htop2_head_not_adj (htop_h.symm ▸ hw2_eq.symm ▸ hadjH)
      · have := len_le_one_of_countB_zero hB_pp.2 _ hQ; simp at this
    | c8 b c h1 h2 d mid0 midH X Y Z hmr hadjH _ =>
      exfalso
      have hcons := hmr2_top.symm.trans hmr
      have htop_eq : top2 = b :: mid0 ++ [c] := (List.cons.inj hcons).1
      have hrest_eq : rest2 = X ++ (h1 :: midH ++ [h2]) :: (Y ++ [d] :: Z) := (List.cons.inj hcons).2
      have hB_pp : countB X = 0 ∧ countB Y = 0 ∧ countB Z = 0 := by
        rw [hmr] at hB2
        have hne0 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
        have hneH : (h1 :: midH ++ [h2]).length ≠ 1 := by simp
        simp only [countB, countB_append, List.length_singleton, hne0, hneH, ↓reduceIte] at hB2; omega
      have hin := hrest_eq ▸ hxw_in_rest2
      simp only [List.mem_append, List.mem_cons] at hin
      have htop_h : top2.head htop2_ne = b := by simp [htop_eq]
      rcases hin with hX | hH | hY | hD | hZ
      · have := len_le_one_of_countB_zero hB_pp.1 _ hX; simp at this
      · have hw2_eq : w2 = h2 := by
          have hl := congrArg List.getLast? hH
          rw [getLast?_cons_append_singleton] at hl
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          exact hl
        exact htop2_head_not_adj (htop_h.symm ▸ hw2_eq.symm ▸ hadjH)
      · have := len_le_one_of_countB_zero hB_pp.2.1 _ hY; simp at this
      · have := congrArg List.length hD; simp at this
      · have := len_le_one_of_countB_zero hB_pp.2.2 _ hZ; simp at this
    | c9 b c d h1 h2 mid0 midH X Y Z hmr hadjH _ =>
      exfalso
      have hcons := hmr2_top.symm.trans hmr
      have htop_eq : top2 = b :: mid0 ++ [c] := (List.cons.inj hcons).1
      have hrest_eq : rest2 = X ++ [d] :: (Y ++ (h1 :: midH ++ [h2]) :: Z) := (List.cons.inj hcons).2
      have hB_pp : countB X = 0 ∧ countB Y = 0 ∧ countB Z = 0 := by
        rw [hmr] at hB2
        have hne0 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
        have hneH : (h1 :: midH ++ [h2]).length ≠ 1 := by simp
        simp only [countB, countB_append, List.length_singleton, hne0, hneH, ↓reduceIte] at hB2; omega
      have hin := hrest_eq ▸ hxw_in_rest2
      simp only [List.mem_append, List.mem_cons] at hin
      have htop_h : top2.head htop2_ne = b := by simp [htop_eq]
      rcases hin with hX | hD | hY | hH | hZ
      · have := len_le_one_of_countB_zero hB_pp.1 _ hX; simp at this
      · have := congrArg List.length hD; simp at this
      · have := len_le_one_of_countB_zero hB_pp.2.1 _ hY; simp at this
      · have hw2_eq : w2 = h2 := by
          have hl := congrArg List.getLast? hH
          rw [getLast?_cons_append_singleton] at hl
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          exact hl
        exact htop2_head_not_adj (htop_h.symm ▸ hw2_eq.symm ▸ hadjH)
      · have := len_le_one_of_countB_zero hB_pp.2.2 _ hZ; simp at this

end Pancake.Proof
