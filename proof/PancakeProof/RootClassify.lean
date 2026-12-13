import PancakeProof.RootStates

/-!
Gates–Papadimitriou 9-case root classification (`classify_root`) for any concrete
permutation `pi` of size `n ≥ 4` with `(maximalRuns n pi).length ≥ 2`, together with
exact direct payment proofs for Cases 1, 2, 4, 5, 6, and 7 (including the strict
+13 and +17 surplus drops reused by the post-4-flip probe).
-/

namespace Pancake.Proof

open Pancake.Standalone13_8

/-! ### Helper: `maximalRuns n pi = rs` when no extra merge occurs -/

theorem mergeStep_length_le (n : Nat) (rs : List (List Nat)) :
    (mergeStep n rs).length ≤ rs.length := by
  match rs with
  | [] => simp [mergeStep]
  | [r] => simp [mergeStep]
  | r1 :: r2 :: rest =>
    rw [mergeStep]
    cases r1.getLast? with
    | none =>
      have := mergeStep_length_le n (r2 :: rest)
      simp only [List.length_cons] at this ⊢
      omega
    | some a =>
      cases r2.head? with
      | none =>
        have := mergeStep_length_le n (r2 :: rest)
        simp only [List.length_cons] at this ⊢
        omega
      | some b =>
        by_cases hadj : cycAdjB n a b = true
        · simp only [hadj, ↓reduceIte]
          have := mergeStep_length_le n ((r1 ++ r2) :: rest)
          simp only [List.length_cons] at this ⊢
          omega
        · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
          have := mergeStep_length_le n (r2 :: rest)
          simp only [List.length_cons] at this ⊢
          omega
termination_by rs.length

theorem mergeStep_eq_self_of_length_eq (n : Nat) (rs : List (List Nat))
    (hlen : (mergeStep n rs).length = rs.length) :
    mergeStep n rs = rs := by
  match rs with
  | [] => simp [mergeStep]
  | [r] => simp [mergeStep]
  | r1 :: r2 :: rest =>
    rw [mergeStep] at hlen ⊢
    cases h1 : r1.getLast? with
    | none =>
      rw [h1] at hlen
      dsimp only at hlen ⊢
      simp only [List.length_cons] at hlen
      congr 1
      exact mergeStep_eq_self_of_length_eq n (r2 :: rest) (by simp only [List.length_cons]; omega)
    | some a =>
      rw [h1] at hlen
      cases h2 : r2.head? with
      | none =>
        rw [h2] at hlen
        dsimp only at hlen ⊢
        simp only [List.length_cons] at hlen
        congr 1
        exact mergeStep_eq_self_of_length_eq n (r2 :: rest) (by simp only [List.length_cons]; omega)
      | some b =>
        rw [h2] at hlen
        by_cases hadj : cycAdjB n a b = true
        · exfalso
          simp only [hadj, ↓reduceIte] at hlen
          have hle := mergeStep_length_le n ((r1 ++ r2) :: rest)
          simp only [List.length_cons] at hle hlen
          omega
        · simp only [hadj, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlen ⊢
          congr 1
          exact mergeStep_eq_self_of_length_eq n (r2 :: rest) (by simp only [List.length_cons]; omega)
termination_by rs.length

theorem maximalRuns_eq_of_length_eq {n : Nat} {pi : List Nat} {rs : List (List Nat)}
    (hperm : IsPerm n pi) (hflat : rs.flatten = pi) (hval : ∀ r ∈ rs, IsCycRun n r)
    (hlen : (maximalRuns n pi).length = rs.length) :
    maximalRuns n pi = rs := by
  have heq := mergeStep_eq_maximalRuns hperm hflat hval
  rw [← heq] at hlen ⊢
  exact mergeStep_eq_self_of_length_eq n rs hlen

/-! ### Locating outside cyclic neighbors in `rest` -/

theorem getLast?_cons_append_singleton (x y : α) (mid : List α) :
    (x :: mid ++ [y]).getLast? = some y := by
  have h : ((x :: mid) ++ [y]).getLast? = some y := by
    rw [List.getLast?_eq_some_getLast (by simp), getLast_append_singleton]
  exact h

theorem countS_revSeg (rs : List (List Nat)) : countS (revSeg rs) = countS rs :=
  countS_reverse_runs rs

theorem countB_revSeg (rs : List (List Nat)) : countB (revSeg rs) = countB rs :=
  countB_reverse_runs rs

theorem list_head_mid_last {α : Type u} {r : List α} (hlen : 2 ≤ r.length) :
    ∃ a mid b, r = a :: mid ++ [b] := by
  rcases list_eq_append_two hlen with ⟨p, z, b, hp⟩
  cases p with
  | nil => exact ⟨z, [], b, hp⟩
  | cons a as => exact ⟨a, as ++ [z], b, by simpa [List.append_assoc] using hp⟩

/-- Position & endpoint role of an outside cyclic neighbor `w` inside `rest`. -/
inductive TargetLoc (rest : List (List Nat)) (w : Nat) : Prop where
  | sing (pre post : List (List Nat)) :
      rest = pre ++ [w] :: post → TargetLoc rest w
  | blkL (pre post : List (List Nat)) (mid : List Nat) (q : Nat) :
      rest = pre ++ (w :: mid ++ [q]) :: post → TargetLoc rest w
  | blkR (pre post : List (List Nat)) (q : Nat) (mid : List Nat) :
      rest = pre ++ (q :: mid ++ [w]) :: post → TargetLoc rest w

theorem findTargetRun {n : Nat} {pi : List Nat} {r0 : List Nat} {rest : List (List Nat)}
    (hperm : IsPerm n pi) (hmr : maximalRuns n pi = r0 :: rest)
    {u w : Nat} (hu : u ∈ r0) (hw_lt : w < n) (hw_not : w ∉ r0) (hadj : cycAdj n u w) :
    TargetLoc rest w := by
  have hflat : r0 ++ rest.flatten = pi := by
    have h := maximalRuns_flatten n pi
    rw [hmr, List.flatten_cons] at h
    exact h
  have hw_in_pi : w ∈ pi := (isPerm_mem_iff hperm w).mpr hw_lt
  have hw_in_rest : w ∈ rest.flatten := by
    rw [← hflat, List.mem_append] at hw_in_pi
    rcases hw_in_pi with h1 | h2
    · exact False.elim (hw_not h1)
    · exact h2
  rcases List.mem_flatten.mp hw_in_rest with ⟨run, hrun_in, hw_in_run⟩
  rcases List.append_of_mem hrun_in with ⟨pre, post, hrest_eq⟩
  have hrun_cyc : IsCycRun n run := maximalRuns_valid hperm run (by rw [hmr]; exact List.mem_cons_of_mem _ hrun_in)
  rcases hrun_cyc with ⟨fwd, hfwd⟩
  -- `u ∉ run` by `pi.Nodup`!
  have hnd : (r0 ++ rest.flatten).Nodup := hflat ▸ isPerm_nodup hperm
  have hu_not_run : u ∉ run := fun hbad =>
    (List.nodup_append.mp hnd).2.2 u hu u (List.mem_flatten.mpr ⟨run, hrun_in, hbad⟩) rfl
  have hu_lt : u < n := (isPerm_mem_iff hperm u).mp (hflat ▸ List.mem_append_left _ hu)
  have hwend := isStepRun_outside_nb_endpoint hfwd hw_in_run hu_lt hu_not_run (cycAdj_symm hadj)
  by_cases hlen1 : run.length = 1
  · cases run with
    | nil => simp at hlen1
    | cons x tl =>
      cases tl with
      | cons _ _ => simp at hlen1
      | nil =>
        have hx : x = w := (List.mem_singleton.mp hw_in_run).symm
        subst hx
        exact TargetLoc.sing pre post hrest_eq
  · have hne : run ≠ [] := isStepRun_ne_nil hfwd
    have hlen2 : 2 ≤ run.length := by
      cases run with | nil => exact False.elim (hne rfl) | cons _ tl => cases tl with | nil => simp at hlen1 | cons _ _ => simp
    rcases list_head_mid_last hlen2 with ⟨a, mid, b, hrun_eq⟩
    rcases hwend with hwh | hwl
    · have ha : w = a := by simpa [hrun_eq] using hwh
      subst ha
      exact TargetLoc.blkL pre post mid b (hrun_eq ▸ hrest_eq)
    · have hb : w = b := by
        have hopt := congrArg List.getLast? hrun_eq
        have hl1 := List.getLast?_eq_some_getLast hne
        rw [hl1, getLast?_cons_append_singleton] at hopt
        exact hwl.trans (Option.some.inj hopt)
      subst hb
      exact TargetLoc.blkR pre post a mid (hrun_eq ▸ hrest_eq)

/-- Split `rest` around two runs at distinct indices `pre1.length ≠ pre2.length`. -/
theorem two_distinct_runs_split {α : Type u} {rest : List α}
    {pre1 post1 pre2 post2 : List α} {r1 r2 : α}
    (h1 : rest = pre1 ++ r1 :: post1) (h2 : rest = pre2 ++ r2 :: post2)
    (hne : pre1.length ≠ pre2.length) :
    (∃ X Y Z, rest = X ++ r1 :: (Y ++ r2 :: Z) ∧ pre1 = X ∧ post2 = Z) ∨
    (∃ X Y Z, rest = X ++ r2 :: (Y ++ r1 :: Z) ∧ pre2 = X ∧ post1 = Z) := by
  by_cases hlt : pre1.length < pre2.length
  · left
    have heq := h1.symm.trans h2
    -- `pre2 = pre1 ++ r1 :: Y` where `Y = pre2.drop (pre1.length + 1)`!
    let Y := pre2.drop (pre1.length + 1)
    have hpre2_take : pre2.take pre1.length = pre1 := by
      have ht := congrArg (List.take pre1.length) heq
      rw [List.take_left, List.take_append_of_le_length (by omega)] at ht
      exact ht.symm
    have hdrop1 : (pre1 ++ r1 :: post1).drop pre1.length = r1 :: post1 := by
      rw [List.drop_left]
    have hdrop2 : (pre2 ++ r2 :: post2).drop pre1.length = pre2.drop pre1.length ++ r2 :: post2 := by
      rw [List.drop_append_of_le_length (by omega)]
    have hrem : r1 :: post1 = pre2.drop pre1.length ++ r2 :: post2 := by
      have hd := congrArg (List.drop pre1.length) heq
      rwa [hdrop1, hdrop2] at hd
    have hpre2_drop_ne : pre2.drop pre1.length ≠ [] := by
      intro hnil
      have := List.length_drop (l := pre2) (i := pre1.length)
      rw [hnil] at this; simp at this; omega
    cases hpd : pre2.drop pre1.length with
    | nil => exact False.elim (hpre2_drop_ne hpd)
    | cons x xs =>
      rw [hpd, List.cons_append] at hrem
      cases hrem
      have hpre2_eq : pre2 = pre1 ++ r1 :: xs := by
        have htd := List.take_append_drop pre1.length pre2
        rw [hpre2_take, hpd] at htd
        exact htd.symm
      refine ⟨pre1, xs, post2, ?_, rfl, rfl⟩
      rw [h2, hpre2_eq, List.append_assoc, List.cons_append]
  · right
    have hlt2 : pre2.length < pre1.length := by omega
    have heq := h2.symm.trans h1
    have hpre1_take : pre1.take pre2.length = pre2 := by
      have ht := congrArg (List.take pre2.length) heq
      rw [List.take_left, List.take_append_of_le_length (by omega)] at ht
      exact ht.symm
    have hrem : r2 :: post2 = pre1.drop pre2.length ++ r1 :: post1 := by
      have hd := congrArg (List.drop pre2.length) heq
      rw [List.drop_left, List.drop_append_of_le_length (by omega)] at hd
      exact hd
    have hpre1_drop_ne : pre1.drop pre2.length ≠ [] := by
      intro hnil
      have := List.length_drop (l := pre1) (i := pre2.length)
      rw [hnil] at this; simp at this; omega
    cases hpd : pre1.drop pre2.length with
    | nil => exact False.elim (hpre1_drop_ne hpd)
    | cons x xs =>
      rw [hpd, List.cons_append] at hrem
      cases hrem
      have hpre1_eq : pre1 = pre2 ++ r2 :: xs := by
        have htd := List.take_append_drop pre2.length pre1
        rw [hpre1_take, hpd] at htd
        exact htd.symm
      refine ⟨pre2, xs, post1, ?_, rfl, rfl⟩
      rw [h1, hpre1_eq, List.append_assoc, List.cons_append]

/-! ### Gates–Papadimitriou 9-case classification (`RootClass` & `classify_root`) -/

inductive RootClass (n : Nat) (pi : List Nat) : Prop where
  | c1 (b w : Nat) (pre post : List (List Nat)) :
      maximalRuns n pi = [b] :: (pre ++ [w] :: post) → cycAdj n b w → RootClass n pi
  | c2 (b w q : Nat) (mid : List Nat) (pre post : List (List Nat)) :
      maximalRuns n pi = [b] :: (pre ++ (w :: mid ++ [q]) :: post) → cycAdj n b w → RootClass n pi
  | c3 (b a1 a2 c1 c2 : Nat) (midA midC : List Nat) (X Y Z : List (List Nat)) :
      maximalRuns n pi = [b] :: (X ++ (a1 :: midA ++ [a2]) :: (Y ++ (c1 :: midC ++ [c2]) :: Z)) →
      cycAdj n b a2 → cycAdj n b c2 → RootClass n pi
  | c4 (b c w : Nat) (mid0 : List Nat) (pre post : List (List Nat)) :
      maximalRuns n pi = (b :: mid0 ++ [c]) :: (pre ++ [w] :: post) → cycAdj n b w → RootClass n pi
  | c5 (b c w q : Nat) (mid0 mid1 : List Nat) (pre post : List (List Nat)) :
      maximalRuns n pi = (b :: mid0 ++ [c]) :: (pre ++ (w :: mid1 ++ [q]) :: post) →
      cycAdj n b w → RootClass n pi
  | c6 (b c h1 h2 k1 k2 : Nat) (mid0 midH midK : List Nat)
      (preH postH preK postK : List (List Nat)) :
      maximalRuns n pi = (b :: mid0 ++ [c]) :: (preH ++ (h1 :: midH ++ [h2]) :: postH) →
      maximalRuns n pi = (b :: mid0 ++ [c]) :: (preK ++ (k1 :: midK ++ [k2]) :: postK) →
      cycAdj n b h2 → cycAdj n c k1 → RootClass n pi
  | c7 (b c h1 h2 k1 k2 : Nat) (mid0 midH midK : List Nat)
      (preH postH preK postK : List (List Nat)) :
      maximalRuns n pi = (b :: mid0 ++ [c]) :: (preH ++ (h1 :: midH ++ [h2]) :: postH) →
      maximalRuns n pi = (b :: mid0 ++ [c]) :: (preK ++ (k1 :: midK ++ [k2]) :: postK) →
      preH.length ≠ preK.length →
      cycAdj n b h2 → cycAdj n c k2 → RootClass n pi
  | c8 (b c a1 a2 d : Nat) (mid0 midA : List Nat) (X Y Z : List (List Nat)) :
      maximalRuns n pi = (b :: mid0 ++ [c]) :: (X ++ (a1 :: midA ++ [a2]) :: (Y ++ [d] :: Z)) →
      cycAdj n b a2 → cycAdj n c d → RootClass n pi
  | c9 (b c d a1 a2 : Nat) (mid0 midA : List Nat) (X Y Z : List (List Nat)) :
      maximalRuns n pi = (b :: mid0 ++ [c]) :: (X ++ [d] :: (Y ++ (a1 :: midA ++ [a2]) :: Z)) →
      cycAdj n b a2 → cycAdj n c d → RootClass n pi

/-- **Gates–Papadimitriou 9-Case Exhaustive Classification Theorem**:
    Every concrete permutation `pi` of size `n ≥ 4` with `≥ 2` maximal runs falls
    into one of the 9 exact root cases `RootClass n pi`. -/
theorem classify_root {n : Nat} {pi : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (h2 : 2 ≤ (maximalRuns n pi).length) :
    RootClass n pi := by
  cases hmr : maximalRuns n pi with
  | nil => rw [hmr] at h2; simp at h2
  | cons r0 rest =>
    have hrest_ne : rest ≠ [] := by
      intro hnil; subst hnil; rw [hmr] at h2; simp at h2
    have hr0_cyc : IsCycRun n r0 := maximalRuns_valid hperm r0 (by rw [hmr]; simp)
    rcases hr0_cyc with ⟨f0, hf0⟩
    have hr0_ne : r0 ≠ [] := isStepRun_ne_nil hf0
    have hflat : r0 ++ rest.flatten = pi := by
      have h := maximalRuns_flatten n pi; rw [hmr, List.flatten_cons] at h; exact h
    have hr0_lt_n : r0.length < n := by
      cases hrest_eq : rest with
      | nil => exact False.elim (hrest_ne hrest_eq)
      | cons r1 tl =>
        have hr1_ne : r1 ≠ [] := isCycRun_ne_nil (maximalRuns_valid hperm r1 (by rw [hmr, hrest_eq]; simp))
        have hlen1 : 1 ≤ r1.length := by cases r1 with | nil => exact False.elim (hr1_ne rfl) | cons _ _ => simp
        have htot : r0.length + (r1 ++ tl.flatten).length = n := by
          have := isPerm_length hperm
          rw [← hflat, hrest_eq, List.flatten_cons, List.length_append] at this
          exact this
        simp only [List.length_append] at htot
        omega
    by_cases hlen1 : r0.length = 1
    · -- Top run is a singleton `[b]`!
      cases r0 with
      | nil => simp at hlen1
      | cons b tl =>
        cases tl with
        | cons _ _ => simp at hlen1
        | nil =>
          have hb_lt : b < n := isStepRun_mem_lt hf0 b (by simp)
          let w1 := cycNext n b
          let w2 := cycPrev n b
          have hw1_not : w1 ∉ [b] := by simp [w1, cycNext_ne_self (by omega) hb_lt]
          have hw2_not : w2 ∉ [b] := by simp [w2, cycPrev_ne_self (by omega) hb_lt]
          have hloc1 := findTargetRun hperm hmr (u := b) (by simp) (cycNext_lt (by omega)) hw1_not cycAdj_cycNext
          have hloc2 := findTargetRun hperm hmr (u := b) (by simp) (cycPrev_lt (by omega)) hw2_not (cycAdj_cycPrev hb_lt)
          cases hloc1 with
          | sing pre post heq => exact RootClass.c1 b w1 pre post (by rw [hmr, heq]) cycAdj_cycNext
          | blkL pre post mid q heq =>
            cases hloc2 with
            | sing pre2 post2 heq2 => exact RootClass.c1 b w2 pre2 post2 (by rw [hmr, heq2]) (cycAdj_cycPrev hb_lt)
            | _ => exact RootClass.c2 b w1 q mid pre post (by rw [hmr, heq]) cycAdj_cycNext
          | blkR pre1 post1 q1 mid1 heq1 =>
            cases hloc2 with
            | sing pre2 post2 heq2 => exact RootClass.c1 b w2 pre2 post2 (by rw [hmr, heq2]) (cycAdj_cycPrev hb_lt)
            | blkL pre2 post2 mid2 q2 heq2 => exact RootClass.c2 b w2 q2 mid2 pre2 post2 (by rw [hmr, heq2]) (cycAdj_cycPrev hb_lt)
            | blkR pre2 post2 q2 mid2 heq2 =>
              -- Both `w1` and `w2` are `R` of blocks! Since `w1 ≠ w2`, `pre1.length ≠ pre2.length`!
              have hne_idx : pre1.length ≠ pre2.length := by
                intro hlen_eq
                have ⟨_, htail⟩ := List.append_inj (heq1.symm.trans heq2) hlen_eq
                have hblk_eq : q1 :: mid1 ++ [w1] = q2 :: mid2 ++ [w2] := (List.cons.inj htail).1
                have hlast := congrArg List.getLast? hblk_eq
                rw [getLast?_cons_append_singleton, getLast?_cons_append_singleton] at hlast
                exact cycNext_ne_cycPrev (by omega) hb_lt (Option.some.inj hlast)
              rcases two_distinct_runs_split heq1 heq2 hne_idx with
                ⟨X, Y, Z, hsplit, _, _⟩ | ⟨X, Y, Z, hsplit, _, _⟩
              · exact RootClass.c3 b q1 w1 q2 w2 mid1 mid2 X Y Z
                  (by rw [hmr, hsplit]) cycAdj_cycNext (cycAdj_cycPrev hb_lt)
              · exact RootClass.c3 b q2 w2 q1 w1 mid2 mid1 X Y Z
                  (by rw [hmr, hsplit]) (cycAdj_cycPrev hb_lt) cycAdj_cycNext
    · -- Top run is a block `b :: mid0 ++ [c]` (`r0.length ≥ 2`)!
      have hlen2 : 2 ≤ r0.length := by
        cases r0 with | nil => exact False.elim (hr0_ne rfl) | cons _ tl => cases tl with | nil => simp at hlen1 | cons _ _ => simp
      rcases list_head_mid_last hlen2 with ⟨b, mid0, c, hr0_eq⟩
      subst hr0_eq
      have ⟨hout_h, hout_l⟩ := isStepRun_block_outside_nbs (by omega) hf0 hr0_lt_n
      have hlast0 : (b :: mid0 ++ [c]).getLast (isStepRun_ne_nil hf0) = c := getLast_cons_append_singleton ..
      rw [hlast0] at hout_l
      let wb := cycStep n (!f0) b
      let wc := cycStep n f0 c
      have hout_h' : wb ∉ b :: mid0 ++ [c] := hout_h
      have hout_l' : wc ∉ b :: mid0 ++ [c] := hout_l
      have hb_lt : b < n := isStepRun_mem_lt hf0 b (by simp)
      have hc_lt : c < n := isStepRun_mem_lt hf0 c (by simp)
      have hloc_b := findTargetRun hperm hmr (u := b) (w := wb) (by simp) (cycStep_lt (!f0) (by omega))
        hout_h' (cycAdj_cycStep (!f0) hb_lt)
      cases hloc_b with
      | sing pre post heq =>
        exact RootClass.c4 b c wb mid0 pre post (by rw [hmr, heq]) (cycAdj_cycStep (!f0) hb_lt)
      | blkL pre post mid1 q heq =>
        exact RootClass.c5 b c wb q mid0 mid1 pre post (by rw [hmr, heq]) (cycAdj_cycStep (!f0) hb_lt)
      | blkR preH postH h1 midH heqH =>
        have hloc_c := findTargetRun hperm hmr (u := c) (w := wc) (by simp) (cycStep_lt f0 (by omega))
          hout_l' (cycAdj_cycStep f0 hc_lt)
        cases hloc_c with
        | blkL preK postK midK k2 heqK =>
          exact RootClass.c6 b c h1 wb wc k2 mid0 midH midK preH postH preK postK
            (by rw [hmr, heqH]) (by rw [hmr, heqK])
            (cycAdj_cycStep (!f0) hb_lt) (cycAdj_cycStep f0 hc_lt)
        | blkR preK postK k1 midK heqK =>
          -- Show `preH.length ≠ preK.length` (same block `H = K` would force `wb = wc` as `R(H)`
          -- having THREE cyclic neighbors: inside of `H`, `b`, and `c`!)
          have hne_idx : preH.length ≠ preK.length := by
            intro hlen_eq
            have ⟨_, htail⟩ := List.append_inj (heqH.symm.trans heqK) hlen_eq
            have hblk_eq : h1 :: midH ++ [wb] = k1 :: midK ++ [wc] := (List.cons.inj htail).1
            have hlast := congrArg List.getLast? hblk_eq
            rw [getLast?_cons_append_singleton, getLast?_cons_append_singleton] at hlast
            have hwb_eq_wc : wb = wc := Option.some.inj hlast
            have hH_cyc : IsCycRun n (h1 :: midH ++ [wb]) :=
              maximalRuns_valid hperm _ (by rw [hmr, heqH]; simp)
            rcases hH_cyc with ⟨fH, hfH⟩
            have hin_H : cycStep n (!fH) wb ∈ h1 :: midH ++ [wb] := by
              have := isStepRun_last_inside hfH (by simp)
              rwa [getLast_cons_append_singleton] at this
            have hnd := isPerm_nodup hperm
            rw [← hflat, heqH] at hnd
            have hdisj := (List.nodup_append.mp hnd).2.2
            have hnd0 := (List.nodup_append.mp hnd).1
            have hbc_ne : b ≠ c := fun h => (List.nodup_cons.mp hnd0).1 (by simp [h])
            have hin_in_rest : cycStep n (!fH) wb ∈ (preH ++ (h1 :: midH ++ [wb]) :: postH).flatten :=
              List.mem_flatten.mpr ⟨h1 :: midH ++ [wb], by simp, hin_H⟩
            have hne_bi : b ≠ cycStep n (!fH) wb := fun h => hdisj b (by simp) _ hin_in_rest h
            have hne_ci : c ≠ cycStep n (!fH) wb := fun h => hdisj c (by simp) _ hin_in_rest h
            have hwb_lt : wb < n := cycStep_lt (!f0) (by omega)
            have hadj1 := (cycAdj_iff hwb_lt hb_lt).mp (cycAdj_symm (cycAdj_cycStep (!f0) hb_lt))
            have hadj2 := (cycAdj_iff hwb_lt hc_lt).mp (hwb_eq_wc ▸ cycAdj_symm (cycAdj_cycStep f0 hc_lt))
            have hadj3 := (cycAdj_iff hwb_lt (cycStep_lt (!fH) (by omega))).mp (cycAdj_cycStep (!fH) hwb_lt)
            rcases hadj1 with h1' | h1' <;> rcases hadj2 with h2' | h2'
            · exact hbc_ne (h1'.trans h2'.symm)
            · rcases hadj3 with h3' | h3'
              · exact hne_bi (h1'.trans h3'.symm)
              · exact hne_ci (h2'.trans h3'.symm)
            · rcases hadj3 with h3' | h3'
              · exact hne_ci (h2'.trans h3'.symm)
              · exact hne_bi (h1'.trans h3'.symm)
            · exact hbc_ne (h1'.trans h2'.symm)
          exact RootClass.c7 b c h1 wb k1 wc mid0 midH midK preH postH preK postK
            (by rw [hmr, heqH]) (by rw [hmr, heqK]) hne_idx
            (cycAdj_cycStep (!f0) hb_lt) (cycAdj_cycStep f0 hc_lt)
        | sing preD postD heqD =>
          have hne_idx : preH.length ≠ preD.length := by
            intro hlen_eq
            have ⟨_, htail⟩ := List.append_inj (heqH.symm.trans heqD) hlen_eq
            have heq_r : h1 :: midH ++ [wb] = [wc] := (List.cons.inj htail).1
            have := congrArg List.length heq_r
            simp at this
          rcases two_distinct_runs_split heqH heqD hne_idx with
            ⟨X, Y, Z, hsplit, _, _⟩ | ⟨X, Y, Z, hsplit, _, _⟩
          · exact RootClass.c8 b c h1 wb wc mid0 midH X Y Z
              (by rw [hmr, hsplit]) (cycAdj_cycStep (!f0) hb_lt) (cycAdj_cycStep f0 hc_lt)
          · exact RootClass.c9 b c wc h1 wb mid0 midH X Y Z
              (by rw [hmr, hsplit]) (cycAdj_cycStep (!f0) hb_lt) (cycAdj_cycStep f0 hc_lt)

/-! ### Direct payment lemmas for Cases 1, 2, 4, 5, 6, and 7 -/

/-- Helper: 1-flip prefix merge `[r0] ++ pre ++ [t] ++ post` → `revSeg pre ++ [r0.reverse ++ t] ++ post`. -/
theorem one_flip_merge_decomp {n : Nat} {pi r0 t : List Nat} {pre post : List (List Nat)}
    (hperm : IsPerm n pi) (hmr : maximalRuns n pi = r0 :: (pre ++ t :: post))
    (hr0_ne : r0 ≠ []) (ht_ne : t ≠ [])
    (hadj : cycAdj n (r0.head hr0_ne) (t.head ht_ne)) :
    let k := (r0 ++ pre.flatten).length
    let pi' := flipPrefix k pi
    let rs' := revSeg pre ++ (r0.reverse ++ t) :: post
    rs'.flatten = pi' ∧ (∀ r ∈ rs', IsCycRun n r) ∧
    (maximalRuns n pi').length < (maximalRuns n pi).length ∧
    phiPerm n pi' ≤ phiRuns rs' := by
  have hpi : pi = (r0 ++ pre.flatten) ++ (t ++ post.flatten) := by
    have h := maximalRuns_flatten n pi
    rw [hmr] at h
    simp only [List.flatten_cons, List.flatten_append] at h
    simpa [List.append_assoc] using h.symm
  let k := (r0 ++ pre.flatten).length
  let pi' := flipPrefix k pi
  let rs' := revSeg pre ++ (r0.reverse ++ t) :: post
  have hflat' : rs'.flatten = pi' := by
    dsimp only [rs', pi', k]
    rw [hpi, flipPrefix_append_left]
    simp [List.flatten_append, List.flatten_cons, revSeg_flatten, List.reverse_append, List.append_assoc]
  have hperm' : IsPerm n pi' := isPerm_flipPrefix k hperm
  have hnd' : rs'.flatten.Nodup := hflat' ▸ isPerm_nodup hperm'
  have hval0 := maximalRuns_valid hperm
  have hr0_cyc : IsCycRun n r0 := hval0 r0 (by rw [hmr]; simp)
  have ht_cyc : IsCycRun n t := hval0 t (by rw [hmr]; simp)
  have hpre_cyc : ∀ r ∈ pre, IsCycRun n r := fun r hr => hval0 r (by rw [hmr]; simp [hr])
  have hpost_cyc : ∀ r ∈ post, IsCycRun n r := fun r hr => hval0 r (by rw [hmr]; simp [hr])
  have hnd_merge : (r0.reverse ++ t).Nodup := by
    rw [List.flatten_append, List.flatten_cons] at hnd'
    exact (List.nodup_append.mp (List.nodup_append.mp hnd').2.1).1
  have hr0r_cyc : IsCycRun n r0.reverse := isCycRun_reverse hr0_cyc
  have hadj_rev : cycAdj n (r0.reverse.getLast (isCycRun_ne_nil hr0r_cyc)) (t.head (isCycRun_ne_nil ht_cyc)) := by
    simpa [List.getLast_reverse] using hadj
  have hmerged_cyc : IsCycRun n (r0.reverse ++ t) := isCycRun_merge hnd_merge hr0r_cyc ht_cyc hadj_rev
  have hval' : ∀ r ∈ rs', IsCycRun n r := by
    intro r hr
    dsimp only [rs'] at hr
    rw [List.mem_append, List.mem_cons] at hr
    rcases hr with h1 | rfl | h2
    · exact revSeg_valid hpre_cyc r h1
    · exact hmerged_cyc
    · exact hpost_cyc r h2
  have ⟨hphi_le, hlen_le⟩ := coarsening_bridge_phi hperm' hflat' hval'
  have hlen_rs' : rs'.length < (maximalRuns n pi).length := by
    dsimp only [rs']; rw [hmr]
    simp only [List.length_append, List.length_cons, revSeg, List.length_map, List.length_reverse]
    omega
  exact ⟨hflat', hval', Nat.lt_of_le_of_lt hlen_le hlen_rs', hphi_le⟩

theorem direct_c1_pays {n b w : Nat} {pi : List Nat} {pre post : List (List Nat)}
    (hperm : IsPerm n pi) (hmr : maximalRuns n pi = [b] :: (pre ++ [w] :: post))
    (hadj : cycAdj n b w) :
    PayingStep n pi := by
  have ⟨_, _, hdesc, hphi_le⟩ := one_flip_merge_decomp hperm hmr (List.cons_ne_nil b []) (List.cons_ne_nil w []) hadj
  refine ⟨[([b] ++ pre.flatten).length], ?_, ?_⟩
  · simpa [applyFlips] using hdesc
  · have hphi_eq : phiRuns (revSeg pre ++ ([b].reverse ++ [w]) :: post) + 9 = phiPerm n pi := by
      unfold phiPerm phiRuns potential A B
      rw [hmr]
      have hne : ([b].reverse ++ [w]).length ≠ 1 := by simp
      simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                 List.length_singleton, ↓reduceIte, hne]
      omega
    have hstep : C * 1 + phiPerm n (flipPrefix ([b] ++ pre.flatten).length pi) ≤ phiPerm n pi := by
      unfold C; omega
    simpa [applyFlips] using hstep

theorem direct_c2_drop13 {n b w q : Nat} {pi : List Nat} {mid : List Nat} {pre post : List (List Nat)}
    (hperm : IsPerm n pi) (hmr : maximalRuns n pi = [b] :: (pre ++ (w :: mid ++ [q]) :: post))
    (hadj : cycAdj n b w) :
    ∃ k : Nat,
      (maximalRuns n (flipPrefix k pi)).length < (maximalRuns n pi).length ∧
      phiPerm n (flipPrefix k pi) + 13 ≤ phiPerm n pi := by
  have ⟨_, _, hdesc, hphi_le⟩ := one_flip_merge_decomp hperm hmr
    (List.cons_ne_nil b []) (List.cons_ne_nil w (mid ++ [q])) hadj
  refine ⟨([b] ++ pre.flatten).length, hdesc, ?_⟩
  have hphi_eq : phiRuns (revSeg pre ++ ([b].reverse ++ (w :: mid ++ [q])) :: post) + 13 = phiPerm n pi := by
    unfold phiPerm phiRuns potential A B
    rw [hmr]
    have hne1 : (w :: mid ++ [q]).length ≠ 1 := by simp
    have hne2 : ([b].reverse ++ (w :: mid ++ [q])).length ≠ 1 := by simp
    simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
               List.length_singleton, ↓reduceIte, hne1, hne2]
    omega
  omega

theorem direct_c4_drop13 {n b c w : Nat} {pi : List Nat} {mid0 : List Nat} {pre post : List (List Nat)}
    (hperm : IsPerm n pi) (hmr : maximalRuns n pi = (b :: mid0 ++ [c]) :: (pre ++ [w] :: post))
    (hadj : cycAdj n b w) :
    ∃ k : Nat,
      (maximalRuns n (flipPrefix k pi)).length < (maximalRuns n pi).length ∧
      phiPerm n (flipPrefix k pi) + 13 ≤ phiPerm n pi := by
  have ⟨_, _, hdesc, hphi_le⟩ := one_flip_merge_decomp hperm hmr
    (List.cons_ne_nil b (mid0 ++ [c])) (List.cons_ne_nil w []) hadj
  refine ⟨((b :: mid0 ++ [c]) ++ pre.flatten).length, hdesc, ?_⟩
  have hphi_eq : phiRuns (revSeg pre ++ ((b :: mid0 ++ [c]).reverse ++ [w]) :: post) + 13 = phiPerm n pi := by
    unfold phiPerm phiRuns potential A B
    rw [hmr]
    have hne1 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
    have hne2 : ((b :: mid0 ++ [c]).reverse ++ [w]).length ≠ 1 := by simp
    simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
               List.length_singleton, ↓reduceIte, hne1, hne2]
    omega
  omega

theorem direct_c5_drop17 {n b c w q : Nat} {pi : List Nat} {mid0 mid1 : List Nat} {pre post : List (List Nat)}
    (hperm : IsPerm n pi) (hmr : maximalRuns n pi = (b :: mid0 ++ [c]) :: (pre ++ (w :: mid1 ++ [q]) :: post))
    (hadj : cycAdj n b w) :
    ∃ k : Nat,
      (maximalRuns n (flipPrefix k pi)).length < (maximalRuns n pi).length ∧
      phiPerm n (flipPrefix k pi) + 17 ≤ phiPerm n pi := by
  have ⟨_, _, hdesc, hphi_le⟩ := one_flip_merge_decomp hperm hmr
    (List.cons_ne_nil b (mid0 ++ [c])) (List.cons_ne_nil w (mid1 ++ [q])) hadj
  refine ⟨((b :: mid0 ++ [c]) ++ pre.flatten).length, hdesc, ?_⟩
  have hphi_eq : phiRuns (revSeg pre ++ ((b :: mid0 ++ [c]).reverse ++ (w :: mid1 ++ [q])) :: post) + 17 = phiPerm n pi := by
    unfold phiPerm phiRuns potential A B
    rw [hmr]
    have hne1 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
    have hne2 : (w :: mid1 ++ [q]).length ≠ 1 := by simp
    have hne3 : ((b :: mid0 ++ [c]).reverse ++ (w :: mid1 ++ [q])).length ≠ 1 := by simp
    simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
               hne1, hne2, hne3, ↓reduceIte]
    omega
  omega

theorem direct_c6_two {n b c k1 k2 : Nat} {pi : List Nat} {mid0 midK : List Nat}
    {preK postK : List (List Nat)}
    (hperm : IsPerm n pi)
    (hmr : maximalRuns n pi = (b :: mid0 ++ [c]) :: (preK ++ (k1 :: midK ++ [k2]) :: postK))
    (hadj : cycAdj n c k1) :
    ∃ fl : List Nat,
      fl.length = 2 ∧
      (maximalRuns n (applyFlips fl pi)).length < (maximalRuns n pi).length ∧
      C * fl.length + phiPerm n (applyFlips fl pi) ≤ phiPerm n pi := by
  let r0 := b :: mid0 ++ [c]
  let bK := k1 :: midK ++ [k2]
  have hpi : pi = r0 ++ preK.flatten ++ bK ++ postK.flatten := by
    have h := maximalRuns_flatten n pi
    rw [hmr] at h
    simp only [List.flatten_cons, List.flatten_append] at h
    simpa [r0, bK, List.append_assoc] using h.symm
  let fl := [r0.length, (r0 ++ preK.flatten).length]
  let pi' := applyFlips fl pi
  let rs' := revSeg preK ++ (r0 ++ bK) :: postK
  have hflat' : rs'.flatten = pi' := by
    dsimp only [rs', pi', fl, applyFlips]
    rw [hpi]
    have h1 : flipPrefix r0.length (r0 ++ preK.flatten ++ bK ++ postK.flatten) =
        (r0.reverse ++ preK.flatten) ++ (bK ++ postK.flatten) := by
      have hassoc : r0 ++ preK.flatten ++ bK ++ postK.flatten = r0 ++ (preK.flatten ++ bK ++ postK.flatten) := by
        simp [List.append_assoc]
      rw [hassoc, flipPrefix_append_left]
      simp [List.append_assoc]
    rw [h1]
    have hlen : (r0.reverse ++ preK.flatten).length = (r0 ++ preK.flatten).length := by simp
    rw [← hlen, flipPrefix_append_left]
    simp [List.flatten_append, List.flatten_cons, revSeg_flatten, List.reverse_append, List.append_assoc]
  have hperm' : IsPerm n pi' := isPerm_applyFlips fl hperm
  have hnd' : rs'.flatten.Nodup := hflat' ▸ isPerm_nodup hperm'
  have hval0 := maximalRuns_valid hperm
  have hr0_cyc : IsCycRun n r0 := hval0 r0 (by rw [hmr]; simp [r0])
  have hbK_cyc : IsCycRun n bK := hval0 bK (by rw [hmr]; simp [bK])
  have hnd_m : (r0 ++ bK).Nodup := by
    rw [List.flatten_append, List.flatten_cons] at hnd'
    exact (List.nodup_append.mp (List.nodup_append.mp hnd').2.1).1
  have hadj_m : cycAdj n (r0.getLast (isCycRun_ne_nil hr0_cyc)) (bK.head (isCycRun_ne_nil hbK_cyc)) := by
    have hl : r0.getLast (isCycRun_ne_nil hr0_cyc) = c := getLast_cons_append_singleton ..
    rw [hl]; exact hadj
  have hval' : ∀ r ∈ rs', IsCycRun n r := by
    intro r hr
    dsimp only [rs'] at hr
    rw [List.mem_append, List.mem_cons] at hr
    rcases hr with h1 | rfl | h2
    · exact revSeg_valid (fun x hx => hval0 x (by rw [hmr]; simp [hx])) r h1
    · exact isCycRun_merge hnd_m hr0_cyc hbK_cyc hadj_m
    · exact hval0 r (by rw [hmr]; simp [h2])
  have ⟨hphi_le, hlen_le⟩ := coarsening_bridge_phi hperm' hflat' hval'
  have hphi_eq : phiRuns rs' + 17 = phiPerm n pi := by
    unfold phiPerm phiRuns potential A B
    dsimp only [rs']
    rw [hmr]
    have hne1 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
    have hne2 : (k1 :: midK ++ [k2]).length ≠ 1 := by simp
    have hne3 : (r0 ++ bK).length ≠ 1 := by simp [r0, bK]
    simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
               hne1, hne2, hne3, ↓reduceIte]
    omega
  refine ⟨fl, rfl, ?_, ?_⟩
  · have : rs'.length < (maximalRuns n pi).length := by
      dsimp only [rs']; rw [hmr]
      simp only [List.length_append, List.length_cons, revSeg, List.length_map, List.length_reverse]
      omega
    change (maximalRuns n pi').length < (maximalRuns n pi).length
    omega
  · change C * fl.length + phiPerm n pi' ≤ phiPerm n pi
    simp only [fl, List.length_cons, List.length_nil, C]
    omega

theorem direct_c6_pays {n b c k1 k2 : Nat} {pi : List Nat} {mid0 midK : List Nat}
    {preK postK : List (List Nat)}
    (hperm : IsPerm n pi)
    (hmr : maximalRuns n pi = (b :: mid0 ++ [c]) :: (preK ++ (k1 :: midK ++ [k2]) :: postK))
    (hadj : cycAdj n c k1) :
    PayingStep n pi := by
  rcases direct_c6_two hperm hmr hadj with ⟨fl, _, h1, h2⟩
  exact ⟨fl, h1, h2⟩

theorem direct_c7_two {n b c k1 k2 : Nat} {pi : List Nat} {mid0 midK : List Nat}
    {preK postK : List (List Nat)}
    (hperm : IsPerm n pi)
    (hmr : maximalRuns n pi = (b :: mid0 ++ [c]) :: (preK ++ (k1 :: midK ++ [k2]) :: postK))
    (hadj : cycAdj n c k2) :
    ∃ fl : List Nat,
      fl.length = 2 ∧
      (maximalRuns n (applyFlips fl pi)).length < (maximalRuns n pi).length ∧
      C * fl.length + phiPerm n (applyFlips fl pi) ≤ phiPerm n pi := by
  let r0 := b :: mid0 ++ [c]
  let bK := k1 :: midK ++ [k2]
  have hpi : pi = (r0 ++ preK.flatten ++ bK) ++ postK.flatten := by
    have h := maximalRuns_flatten n pi
    rw [hmr] at h
    simp only [List.flatten_cons, List.flatten_append] at h
    simpa [r0, bK, List.append_assoc] using h.symm
  let fl := [(r0 ++ preK.flatten ++ bK).length, (preK.flatten ++ bK).length]
  let pi' := applyFlips fl pi
  let rs' := preK ++ (bK ++ r0.reverse) :: postK
  have hflat' : rs'.flatten = pi' := by
    dsimp only [rs', pi', fl, applyFlips]
    rw [hpi, flipPrefix_append_left]
    have hrev1 : (r0 ++ preK.flatten ++ bK).reverse ++ postK.flatten =
        (bK.reverse ++ preK.flatten.reverse) ++ (r0.reverse ++ postK.flatten) := by
      simp [List.reverse_append, List.append_assoc]
    rw [hrev1]
    have hlen : (bK.reverse ++ preK.flatten.reverse).length = (preK.flatten ++ bK).length := by
      simp [Nat.add_comm]
    rw [← hlen, flipPrefix_append_left]
    simp [List.flatten_append, List.flatten_cons, List.reverse_append, List.append_assoc]
  have hperm' : IsPerm n pi' := isPerm_applyFlips fl hperm
  have hnd' : rs'.flatten.Nodup := hflat' ▸ isPerm_nodup hperm'
  have hval0 := maximalRuns_valid hperm
  have hr0_cyc : IsCycRun n r0 := hval0 r0 (by rw [hmr]; simp [r0])
  have hbK_cyc : IsCycRun n bK := hval0 bK (by rw [hmr]; simp [bK])
  have hr0r_cyc : IsCycRun n r0.reverse := isCycRun_reverse hr0_cyc
  have hnd_m : (bK ++ r0.reverse).Nodup := by
    rw [List.flatten_append, List.flatten_cons] at hnd'
    exact (List.nodup_append.mp (List.nodup_append.mp hnd').2.1).1
  have hadj_m : cycAdj n (bK.getLast (isCycRun_ne_nil hbK_cyc)) (r0.reverse.head (isCycRun_ne_nil hr0r_cyc)) := by
    have hl1 : bK.getLast (isCycRun_ne_nil hbK_cyc) = k2 := getLast_cons_append_singleton ..
    have hl2 : r0.reverse.head (isCycRun_ne_nil hr0r_cyc) = c := by
      rw [List.head_reverse]; exact getLast_cons_append_singleton ..
    rw [hl1, hl2]; exact cycAdj_symm hadj
  have hval' : ∀ r ∈ rs', IsCycRun n r := by
    intro r hr
    dsimp only [rs'] at hr
    rw [List.mem_append, List.mem_cons] at hr
    rcases hr with h1 | rfl | h2
    · exact hval0 r (by rw [hmr]; simp [h1])
    · exact isCycRun_merge hnd_m hbK_cyc hr0r_cyc hadj_m
    · exact hval0 r (by rw [hmr]; simp [h2])
  have ⟨hphi_le, hlen_le⟩ := coarsening_bridge_phi hperm' hflat' hval'
  have hphi_eq : phiRuns rs' + 17 = phiPerm n pi := by
    unfold phiPerm phiRuns potential A B
    dsimp only [rs']
    rw [hmr]
    have hne1 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
    have hne2 : (k1 :: midK ++ [k2]).length ≠ 1 := by simp
    have hne3 : (bK ++ r0.reverse).length ≠ 1 := by simp [r0, bK]
    simp only [countS, countB, countS_append, countB_append, hne1, hne2, hne3, ↓reduceIte]
    omega
  refine ⟨fl, rfl, ?_, ?_⟩
  · have : rs'.length < (maximalRuns n pi).length := by
      dsimp only [rs']; rw [hmr]
      simp only [List.length_append, List.length_cons]
      omega
    change (maximalRuns n pi').length < (maximalRuns n pi).length
    omega
  · change C * fl.length + phiPerm n pi' ≤ phiPerm n pi
    simp only [fl, List.length_cons, List.length_nil, C]
    omega

theorem direct_c7_pays {n b c k1 k2 : Nat} {pi : List Nat} {mid0 midK : List Nat}
    {preK postK : List (List Nat)}
    (hperm : IsPerm n pi)
    (hmr : maximalRuns n pi = (b :: mid0 ++ [c]) :: (preK ++ (k1 :: midK ++ [k2]) :: postK))
    (hadj : cycAdj n c k2) :
    PayingStep n pi := by
  rcases direct_c7_two hperm hmr hadj with ⟨fl, _, h1, h2⟩
  exact ⟨fl, h1, h2⟩

end Pancake.Proof
