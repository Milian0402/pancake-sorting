import PancakeProof.MaxRuns

/-!
Concrete terminalization theorems over permutations of `{0, ..., n-1}`:
  1. `single_run_canonicalize`: any single-run permutation (`n ≥ 2`) sorts to
     `List.range n` in at most `4` flips (at most `3` if forward, `4` if reverse).
  2. `ge_four_of_two_runs`: any permutation with `≥ 2` maximal runs has `n ≥ 4`.
  3. `terminal_3run_case3_sort`: the unique 3-run Case-3 empty-Y spanning cycle
     `[[b], u, v]` sorts to `List.range n` in at most `7` flips.
-/

namespace Pancake.Proof

open Pancake.Standalone13_8

/-- A forward step-run starting at `a` of length `k` equals `List.ofFn` / `range` mod `n`. -/
theorem isStepRun_true_eq_map_range {n a : Nat} {r : List Nat}
    (hr : IsStepRun n true r) (hhead : r.head (isStepRun_ne_nil hr) = a) :
    r = (List.range r.length).map (fun i => (a + i) % n) := by
  induction r generalizing a with
  | nil => exact False.elim hr
  | cons x rest ih =>
    simp only [List.head_cons] at hhead
    subst hhead
    cases rest with
    | nil =>
      have hx : x < n := hr
      simp [Nat.mod_eq_of_lt hx]
    | cons y bs =>
      rcases hr with ⟨hx, hxy, hrest⟩
      have hsub := ih hrest rfl
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hx]
      congr 1
      calc
        y :: bs = List.map (fun i => (y + i) % n) (List.range (y :: bs).length) := hsub
        _ = List.map ((fun i => (x + i) % n) ∘ Nat.succ) (List.range (y :: bs).length) := by
          apply List.map_congr_left
          intro i _
          simp only [Function.comp_apply]
          rw [hxy]
          unfold cycStep cycNext
          simp only [↓reduceIte]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
          omega

/-- Any forward step-run that is a permutation of `List.range n` equals `xs ++ ys`
    with `ys ++ xs = List.range n`. -/
theorem forward_single_run_rotation {n : Nat} {pi : List Nat}
    (hn : 1 ≤ n) (hperm : IsPerm n pi) (hrun : IsStepRun n true pi) :
    ∃ xs ys, pi = xs ++ ys ∧ ys ++ xs = List.range n := by
  have h0_mem : 0 ∈ pi := (isPerm_mem_iff hperm 0).mpr (by omega)
  rcases List.append_of_mem h0_mem with ⟨xs, post, hsplit⟩
  refine ⟨xs, 0 :: post, hsplit, ?_⟩
  have hlen : (0 :: post ++ xs).length = n := by
    have h1 := isPerm_length hperm
    rw [hsplit] at h1
    simp only [List.length_append, List.length_cons] at h1 ⊢
    omega
  -- Show `IsStepRun n true ((0 :: post) ++ xs)`!
  have hstep_rot : IsStepRun n true ((0 :: post) ++ xs) := by
    by_cases hxs : xs = []
    · subst hxs; simpa [hsplit] using hrun
    · have hrun' : IsStepRun n true (xs ++ (0 :: post)) := hsplit ▸ hrun
      have ⟨hxs_run, h0p_run, hlink⟩ := isStepRun_split hrun' hxs (List.cons_ne_nil 0 post)
      -- We need `xs.head hxs = cycNext n ((0 :: post).getLast _)`!
      -- Let `L = (0 :: post).getLast _`. Since `pi.Nodup` and `IsPerm n pi`, `cycNext n L`
      -- is in `pi` and cannot be in `0 :: post` (unless `xs = []`) or after `xs.head`!
      -- Even cleaner: prove directly from `isStepRun_true_eq_map_range`!
      have hhead_0 : (0 :: post).head (List.cons_ne_nil 0 post) = 0 := rfl
      have h0p_eq := isStepRun_true_eq_map_range h0p_run hhead_0
      have hxs_eq := isStepRun_true_eq_map_range hxs_run rfl
      -- Since `xs.getLast = n - 1` (as `0 = (xs.getLast + 1) % n`), `xs.head + xs.length = n`,
      -- and `(0 :: post).length = n - xs.length = xs.head`!
      have hxs_last_lt : xs.getLast hxs < n := isStepRun_mem_lt hxs_run _ (List.getLast_mem hxs)
      have hlink0 : (0 : Nat) = cycNext n (xs.getLast hxs) := by simpa [cycStep] using hlink
      have hxs_last_eq : xs.getLast hxs = n - 1 := by
        rw [cycNext_eq_ite hxs_last_lt] at hlink0
        split at hlink0 <;> omega
      -- Compute `xs.getLast` from `hxs_eq`!
      let a := xs.head hxs
      have ha_lt : a < n := isStepRun_mem_lt hxs_run _ (List.head_mem hxs)
      have hxs_len_pos : 1 ≤ xs.length := by cases xs with | nil => exact False.elim (hxs rfl) | cons _ _ => simp
      have hxs_len_lt : xs.length < n := by
        have h1 := isPerm_length hperm
        rw [hsplit] at h1
        simp only [List.length_append, List.length_cons] at h1
        omega
      -- Every element of `0 :: post` is `i < (0 :: post).length`, and `0 :: post` is disjoint from `xs`!
      have hlen_sum : (0 :: post).length + xs.length = n := by
        simp only [List.length_append, List.length_cons] at hlen ⊢; omega
      have h0p_lt : (0 :: post).length ≤ n := by omega
      have h0p_vals : 0 :: post = List.range (0 :: post).length := by
        rw [h0p_eq]
        have hmap : List.map (fun i => (0 + i) % n) (List.range (0 :: post).length) =
            List.map id (List.range (0 :: post).length) := by
          apply List.map_congr_left
          intro i hi
          have hi_lt : i < (0 :: post).length := List.mem_range.mp hi
          simp [Nat.mod_eq_of_lt (by omega : i < n)]
        simpa using hmap
      -- `a` is NOT in `0 :: post = List.range (0 :: post).length`, so `(0 :: post).length ≤ a`!
      have hnd : (xs ++ (0 :: post)).Nodup := hsplit ▸ isPerm_nodup hperm
      have hdisj := (List.nodup_append.mp hnd).2.2
      have ha_not_in : a ∉ 0 :: post := fun hm => hdisj a (List.head_mem hxs) a hm rfl
      have hge_a : (0 :: post).length ≤ a := by
        rw [h0p_vals, List.mem_range] at ha_not_in
        omega
      -- Also `a + xs.length ≤ n` since `0 ∉ xs`!
      have h0_not_in_xs : 0 ∉ xs := fun hm => hdisj 0 hm 0 (List.mem_cons_self ..) rfl
      have ha_bound : a + xs.length ≤ n := by
        by_cases hle : a + xs.length ≤ n
        · exact hle
        · exfalso
          have hidx : n - a < xs.length := by omega
          have hmem_range : n - a ∈ List.range xs.length := List.mem_range.mpr hidx
          have h0_in : (a + (n - a)) % n ∈ xs := by
            rw [hxs_eq]
            exact List.mem_map.mpr ⟨n - a, hmem_range, rfl⟩
          have hzero : (a + (n - a)) % n = 0 := by
            have : a + (n - a) = n := by omega
            rw [this, Nat.mod_self]
          rw [hzero] at h0_in
          exact h0_not_in_xs h0_in
      -- Combine `(0 :: post).length ≤ a`, `a + xs.length ≤ n`, and `(0 :: post).length + xs.length = n`!
      have ha_eq : a = (0 :: post).length := by omega
      -- And `(0 :: post).getLast = post.length`, so `cycNext n ((0 :: post).getLast) = a`!
      have h0p_last : (0 :: post).getLast (List.cons_ne_nil 0 post) = post.length := by
        have hrange_last : (List.range (post.length + 1)).getLast (by simp) = post.length := by
          simp [List.range_succ]
        have heq_r : 0 :: post = List.range (post.length + 1) := by
          simpa [List.length_cons] using h0p_vals
        have hopt : (0 :: post).getLast? = (List.range (post.length + 1)).getLast? :=
          congrArg List.getLast? heq_r
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil 0 post),
            List.getLast?_eq_some_getLast (by simp), hrange_last] at hopt
        exact Option.some.inj hopt
      apply isStepRun_append h0p_run hxs_run
      rw [h0p_last]
      simp only [cycStep, ↓reduceIte]
      have hpost_lt : post.length < n := by
        simp only [List.length_cons] at hlen_sum
        omega
      rw [cycNext_eq_ite hpost_lt]
      have hlt_a : post.length + 1 < n := by
        simp only [List.length_cons] at hlen_sum
        omega
      simp only [hlt_a, ↓reduceIte]
      show a = post.length + 1
      simp only [List.length_cons] at ha_eq
      exact ha_eq
  have heq := isStepRun_true_eq_map_range hstep_rot rfl
  rw [heq, hlen]
  have hmap : List.map (fun i => (0 + i) % n) (List.range n) = List.map id (List.range n) := by
    apply List.map_congr_left
    intro i hi
    have hi_lt : i < n := List.mem_range.mp hi
    simp [Nat.mod_eq_of_lt hi_lt]
  simpa using hmap

/-- Any single forward run (`IsStepRun n true pi`) sorts to `List.range n` in 3 flips. -/
theorem single_forward_run_three_flips {n : Nat} {pi : List Nat}
    (hn : 1 ≤ n) (hperm : IsPerm n pi) (hrun : IsStepRun n true pi) :
    ∃ flips : List Nat, flips.length ≤ 3 ∧ applyFlips flips pi = List.range n := by
  rcases forward_single_run_rotation hn hperm hrun with ⟨xs, ys, hpi, hrot⟩
  refine ⟨[xs.length, xs.length + ys.length, ys.length], by simp, ?_⟩
  rw [hpi]
  simpa [applyFlips, hrot] using forward_rotation_three_flips xs ys

/-- Any single cyclic run (`IsCycRun n pi`) sorts to `List.range n` in at most 4 flips. -/
theorem single_run_canonicalize {n : Nat} {pi : List Nat}
    (hn : 1 ≤ n) (hperm : IsPerm n pi) (hrun : IsCycRun n pi) :
    ∃ flips : List Nat, flips.length ≤ 4 ∧ applyFlips flips pi = List.range n := by
  rcases hrun with ⟨fwd, hf⟩
  cases fwd
  · -- Reverse run: `pi.reverse` is a forward step-run!
    have hrev_perm : IsPerm n pi.reverse := (List.reverse_perm pi).trans hperm
    have hrev_run : IsStepRun n true pi.reverse := by
      simpa using isStepRun_reverse hf
    rcases forward_single_run_rotation hn hrev_perm hrev_run with ⟨xs, ys, hrev_eq, hrot⟩
    have hpi : pi = ys.reverse ++ xs.reverse := by
      have := congrArg List.reverse hrev_eq
      simpa using this
    refine ⟨[ys.length, ys.length + xs.length, xs.length, ys.length + xs.length], by simp, ?_⟩
    rw [hpi]
    simpa [applyFlips, hrot] using reverse_split_rotation_four_flips ys xs
  · rcases single_forward_run_three_flips hn hperm hf with ⟨fl, hlen, hres⟩
    exact ⟨fl, by omega, hres⟩

/-- If `(maximalRuns n pi).length = 1`, `pi` sorts to `List.range n` in ≤ 4 flips. -/
theorem one_maximalRun_canonicalize {n : Nat} {pi : List Nat}
    (hn : 1 ≤ n) (hperm : IsPerm n pi) (h1 : (maximalRuns n pi).length = 1) :
    ∃ flips : List Nat, flips.length ≤ 4 ∧ applyFlips flips pi = List.range n := by
  cases hmr : maximalRuns n pi with
  | nil => rw [hmr] at h1; simp at h1
  | cons r rest =>
    cases rest with
    | cons _ _ => rw [hmr] at h1; simp at h1
    | nil =>
      have hflat : r = pi := by
        have := maximalRuns_flatten n pi
        rw [hmr] at this
        simpa using this
      have hrun : IsCycRun n pi := by
        rw [← hflat]
        exact maximalRuns_valid hperm r (by rw [hmr]; simp)
      exact single_run_canonicalize hn hperm hrun

/-- For `n = 2` or `n = 3`, EVERY permutation has exactly 1 maximal cyclic run!
    Equivalently, `(maximalRuns n pi).length ≥ 2` forces `4 ≤ n`. -/
theorem ge_four_of_two_runs {n : Nat} {pi : List Nat}
    (hn : 2 ≤ n) (hperm : IsPerm n pi) (h2 : 2 ≤ (maximalRuns n pi).length) :
    4 ≤ n := by
  by_cases hge4 : 4 ≤ n
  · exact hge4
  · exfalso
    have hcases : n = 2 ∨ n = 3 := by omega
    -- In both `n = 2` and `n = 3`, any two distinct elements `< n` are cyclically adjacent!
    have hall_adj : ∀ u v, u < n → v < n → u ≠ v → cycAdj n u v := by
      intro u v hu hv hne
      rcases hcases with rfl | rfl <;> unfold cycAdj cycNext <;> omega
    cases hmr : maximalRuns n pi with
    | nil => rw [hmr] at h2; simp at h2
    | cons r1 rest =>
      cases rest with
      | nil => rw [hmr] at h2; simp at h2
      | cons r2 tl =>
        have hval := maximalRuns_valid hperm
        have hr1 : IsCycRun n r1 := hval r1 (by rw [hmr]; simp)
        have hr2 : IsCycRun n r2 := hval r2 (by rw [hmr]; simp)
        have hne1 : r1 ≠ [] := isCycRun_ne_nil hr1
        have hne2 : r2 ≠ [] := isCycRun_ne_nil hr2
        have hnd : (r1 ++ r2 ++ tl.flatten).Nodup := by
          have hf := maximalRuns_flatten n pi
          rw [hmr] at hf
          have hnd0 := isPerm_nodup hperm
          rw [← hf] at hnd0
          simpa [List.append_assoc] using hnd0
        have hnd12 : (r1 ++ r2).Nodup := (List.nodup_append.mp hnd).1
        have hdisj := (List.nodup_append.mp hnd12).2.2
        have hne_end : r1.getLast hne1 ≠ r2.head hne2 :=
          hdisj _ (List.getLast_mem hne1) _ (List.head_mem hne2)
        have ha_lt : r1.getLast hne1 < n := isCycRun_mem_lt hr1 _ (List.getLast_mem hne1)
        have hb_lt : r2.head hne2 < n := isCycRun_mem_lt hr2 _ (List.head_mem hne2)
        have hadj := hall_adj _ _ ha_lt hb_lt hne_end
        have hna := maximalRuns_noAdj n pi
        rw [hmr] at hna
        exact hna.1 hne1 hne2 hadj

/-- **3-Run Case-3 Empty-Y Terminalization**:
    For any permutation `pi` of size `n ≥ 4` whose maximal runs are `[[b], u, v]`
    with `u, v` blocks (`length ≥ 2`) and edges `b ~ u.last`, `b ~ v.last`, `u.head ~ v.head`,
    `pi` sorts to `List.range n` in at most `7` flips! -/
theorem terminal_3run_case3_sort {n b : Nat} {u v pi : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi)
    (hmr : maximalRuns n pi = [[b], u, v])
    (hu_blk : 2 ≤ u.length) (hv_blk : 2 ≤ v.length)
    (hbu : cycAdj n b (u.getLast (by cases u with | nil => simp at hu_blk | cons _ _ => exact List.cons_ne_nil _ _)))
    (hbv : cycAdj n b (v.getLast (by cases v with | nil => simp at hv_blk | cons _ _ => exact List.cons_ne_nil _ _)))
    (huv : cycAdj n (u.head (by cases u with | nil => simp at hu_blk | cons _ _ => exact List.cons_ne_nil _ _))
                    (v.head (by cases v with | nil => simp at hv_blk | cons _ _ => exact List.cons_ne_nil _ _))) :
    ∃ flips : List Nat, flips.length ≤ 7 ∧ applyFlips flips pi = List.range n := by
  have hpi_eq : pi = [b] ++ u ++ v := by
    have hf := maximalRuns_flatten n pi
    rw [hmr] at hf
    simpa [List.append_assoc] using hf.symm
  have hval := maximalRuns_valid hperm
  have hb_run : IsCycRun n [b] := hval [b] (by rw [hmr]; simp)
  have hu_run : IsCycRun n u := hval u (by rw [hmr]; simp)
  have hv_run : IsCycRun n v := hval v (by rw [hmr]; simp)
  have hu_ne : u ≠ [] := isCycRun_ne_nil hu_run
  have hv_ne : v ≠ [] := isCycRun_ne_nil hv_run
  have hnd : ([b] ++ u ++ v).Nodup := hpi_eq ▸ isPerm_nodup hperm
  -- Notice: `[b] ++ u ++ v` has 3 runs; by `case3_emptyY_3run_fwd_four_flips` (4 flips -> `[b] ++ v.reverse ++ u`
  -- which is a single cyclic run, then ≤ 3 flips if forward? Wait: check direction!)
  -- Let `fu` be `u`'s direction (`IsStepRun n fu u`).
  -- If `fu = true` (forward): `u` has step `+1`. Since `b ~ u.last` and `b ∉ u`, `b = cycNext n u.last`.
  --   Since `u.head ~ v.head` and `v.head ∉ u`, `v.head = cycPrev n u.head`.
  --   And `v` must have step `-1` (so `v.reverse` has step `+1`!): wait, we don't even have to prove `v`'s
  --   step by hand — `isCycRun_merge` proves `[b] ++ v.reverse ++ u` is a forward `IsStepRun n true` (if `fu = true`)
  --   OR `[b] ++ u.reverse ++ v` is a forward `IsStepRun n true` (if `fu = false`)!
  rcases hu_run with ⟨fu, hfu⟩
  cases fu
  · -- `u` has step `-1` (`IsStepRun n false u`), so `u.reverse` has step `+1`!
    -- Apply 3 flips (`[1 + u.length, u.length, 1 + u.length]`) to reach `[b] ++ u.reverse ++ v`!
    let fl3 := [1 + u.length, u.length, 1 + u.length]
    have hfl3 : applyFlips fl3 pi = [b] ++ u.reverse ++ v := by
      have hid := case3_emptyY_3run_rev_three_flips b u.reverse v
      rw [hpi_eq]
      simpa [fl3, applyFlips, List.reverse_reverse, List.length_reverse] using hid
    have hp3 : IsPerm n ([b] ++ u.reverse ++ v) := hfl3 ▸ isPerm_applyFlips fl3 hperm
    have hnd3 : ([b] ++ u.reverse ++ v).Nodup := isPerm_nodup hp3
    have hur_run : IsStepRun n true u.reverse := by simpa using isStepRun_reverse hfu
    -- Merge `[b]` + `u.reverse`: `b ~ u.last = u.reverse.head`!
    have hnd_bu : ([b] ++ u.reverse).Nodup := (List.nodup_append.mp hnd3).1
    have hbu_rev : cycAdj n ([b].getLast (List.cons_ne_nil b []))
        (u.reverse.head (isStepRun_ne_nil hur_run)) := by
      simpa [List.head_reverse] using hbu
    have hbu_cyc : IsCycRun n ([b] ++ u.reverse) :=
      isCycRun_merge hnd_bu hb_run ⟨true, hur_run⟩ hbu_rev
    -- Merge `([b] ++ u.reverse)` + `v`: `([b] ++ u.reverse).last = u.head ~ v.head`!
    have huv_rev : cycAdj n (([b] ++ u.reverse).getLast (isCycRun_ne_nil hbu_cyc))
        (v.head hv_ne) := by
      have hlast : ([b] ++ u.reverse).getLast (isCycRun_ne_nil hbu_cyc) = u.head hu_ne := by
        rw [List.getLast_append_of_ne_nil _ (isStepRun_ne_nil hur_run)]
        simp [List.getLast_reverse]
      rw [hlast]
      exact huv
    have hall_cyc : IsCycRun n ([b] ++ u.reverse ++ v) :=
      isCycRun_merge hnd3 hbu_cyc hv_run huv_rev
    -- Canonicalize in ≤ 4 flips (actually ≤ 3 since forward, and `3 + 4 = 7` already suffices!)
    rcases single_run_canonicalize (by omega) hp3 hall_cyc with ⟨fl4, hlen4, hsort⟩
    refine ⟨fl3 ++ fl4, by simp [fl3]; omega, ?_⟩
    rw [applyFlips_append, hfl3, hsort]
  · -- `u` has step `+1` (`IsStepRun n true u`)!
    -- Apply 4 flips (`[1 + u.length, 1 + u.length + v.length, v.length, v.length + 1]`)
    -- to reach `[b] ++ v.reverse ++ u`, which is a FORWARD step-run (`IsStepRun n true`)!
    let fl4 := [1 + u.length, 1 + u.length + v.length, v.length, v.length + 1]
    have hfl4 : applyFlips fl4 pi = [b] ++ v.reverse ++ u := by
      have hid := case3_emptyY_3run_fwd_four_flips b u v.reverse
      rw [hpi_eq]
      simpa [fl4, applyFlips, List.reverse_reverse, List.length_reverse] using hid
    have hp4 : IsPerm n ([b] ++ v.reverse ++ u) := hfl4 ▸ isPerm_applyFlips fl4 hperm
    have hnd4 : ([b] ++ v.reverse ++ u).Nodup := isPerm_nodup hp4
    -- Merge `[b]` + `v.reverse` + `u` into a single cyclic run, AND show its direction is `true`!
    have hvr_cyc : IsCycRun n v.reverse := isCycRun_reverse hv_run
    have hvr_ne : v.reverse ≠ [] := isCycRun_ne_nil hvr_cyc
    have hnd_bv : ([b] ++ v.reverse).Nodup := (List.nodup_append.mp hnd4).1
    have hbv_rev : cycAdj n ([b].getLast (List.cons_ne_nil b [])) (v.reverse.head hvr_ne) := by
      simpa [List.head_reverse] using hbv
    have hbv_cyc : IsCycRun n ([b] ++ v.reverse) :=
      isCycRun_merge hnd_bv hb_run hvr_cyc hbv_rev
    have hvu_rev : cycAdj n (([b] ++ v.reverse).getLast (isCycRun_ne_nil hbv_cyc)) (u.head hu_ne) := by
      have hlast : ([b] ++ v.reverse).getLast (isCycRun_ne_nil hbv_cyc) = v.head hv_ne := by
        rw [List.getLast_append_of_ne_nil _ hvr_ne]
        simp [List.getLast_reverse]
      rw [hlast]
      exact cycAdj_symm huv
    have hall_cyc : IsCycRun n ([b] ++ v.reverse ++ u) :=
      isCycRun_merge hnd4 hbv_cyc ⟨true, hfu⟩ hvu_rev
    -- Show `hall_cyc` has direction `true` (because its suffix `u` has length ≥ 2 and direction `true`!)
    have hall_fwd : IsStepRun n true ([b] ++ v.reverse ++ u) := by
      rcases hall_cyc with ⟨fall, hfall⟩
      cases fall
      · -- Contradiction: `u` would satisfy both `IsStepRun n false u` and `IsStepRun n true u`,
        -- impossible for `u.length ≥ 2` and `n ≥ 4`!
        exfalso
        have ⟨_, hfu_false, _⟩ := isStepRun_split hfall (by simp) hu_ne
        cases u with
        | nil => simp at hu_blk
        | cons x rest =>
          cases rest with
          | nil => simp at hu_blk
          | cons y bs =>
            rcases hfu with ⟨hx, hxy_t, _⟩
            rcases hfu_false with ⟨_, hxy_f, _⟩
            have hneq := cycNext_ne_cycPrev (by omega) hx
            simp only [cycStep, ↓reduceIte, Bool.false_eq_true] at hxy_t hxy_f
            exact hneq (hxy_t.symm.trans hxy_f)
      · exact hfall
    -- Forward single run canonicalizes in ≤ 3 flips, so total ≤ 4 + 3 = 7 flips!
    rcases single_forward_run_three_flips (by omega) hp4 hall_fwd with ⟨fl3, hlen3, hsort⟩
    refine ⟨fl4 ++ fl3, by simp [fl4]; omega, ?_⟩
    rw [applyFlips_append, hfl4, hsort]

end Pancake.Proof
