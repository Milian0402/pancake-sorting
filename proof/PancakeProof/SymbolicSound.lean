import PancakeProof.FinishLift

/-!
Soundness of the lossless observation primitives (`gapPeek`, `observe`) and the
master decision-tree soundness theorem `checkTree_sound`:
  `wellFormed st = true → Realizes n pi st → checkTree st tree = true → TightEpisodeOutcome n pi`.
-/

namespace Pancake.Proof

open Pancake.Standalone13_8

/-! ### Helper utilities for `env` updates and token/segment splits -/

def updateEnv (env : Nat → Nat) (k v : Nat) : Nat → Nat :=
  fun x => if x = k then v else env x

theorem updateEnv_self (env : Nat → Nat) (k v : Nat) : updateEnv env k v k = v := by
  simp [updateEnv]

theorem updateEnv_ne (env : Nat → Nat) {k x : Nat} (v : Nat) (h : x ≠ k) :
    updateEnv env k v x = env x := by
  simp [updateEnv, h]

theorem tokenIds_append (ts1 ts2 : List SymTok) :
    tokenIds (ts1 ++ ts2) = tokenIds ts1 ++ tokenIds ts2 := by
  induction ts1 with
  | nil => rfl
  | cons t rest ih => cases t <;> simp [tokenIds, ih]

theorem numTracked_append (ts1 ts2 : List SymTok) :
    numTracked (ts1 ++ ts2) = numTracked ts1 + numTracked ts2 := by
  induction ts1 with
  | nil => simp [numTracked]
  | cons t rest ih => cases t <;> simp [numTracked, ih, Nat.add_assoc]

theorem initCap_append_left {ts1 ts2 : List SymTok} {ep : Nat}
    (hmem : ep ∈ tokenIds ts1) :
    initCap (ts1 ++ ts2) ep = initCap ts1 ep := by
  induction ts1 with
  | nil => cases hmem
  | cons t rest ih =>
    cases t with
    | gap => exact ih hmem
    | sing a =>
      simp only [tokenIds, List.mem_cons] at hmem
      simp only [List.cons_append, initCap]
      by_cases h : a = ep
      · subst h; simp
      · have hbf : Nat.beq a ep = false := (natBeq_false_iff a ep).mpr h
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        rcases hmem with rfl | hm
        · exact False.elim (h rfl)
        · exact ih hm
    | blk l r =>
      simp only [tokenIds, List.mem_cons] at hmem
      simp only [List.cons_append, initCap]
      by_cases h : l = ep ∨ r = ep
      · rcases h with rfl | rfl <;> simp
      · have hfl : Nat.beq l ep = false := (natBeq_false_iff l ep).mpr (fun heq => h (Or.inl heq))
        have hfr : Nat.beq r ep = false := (natBeq_false_iff r ep).mpr (fun heq => h (Or.inr heq))
        simp only [hfl, hfr, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rcases hmem with rfl | rfl | hm
        · exact False.elim (h (Or.inl rfl))
        · exact False.elim (h (Or.inr rfl))
        · exact ih hm

theorem initCap_append_right {ts1 ts2 : List SymTok} {ep : Nat}
    (hnot : ep ∉ tokenIds ts1) :
    initCap (ts1 ++ ts2) ep = initCap ts2 ep := by
  induction ts1 with
  | nil => rfl
  | cons t rest ih =>
    cases t with
    | gap => exact ih hnot
    | sing a =>
      simp only [tokenIds, List.mem_cons, not_or] at hnot
      have hbf : Nat.beq a ep = false := (natBeq_false_iff a ep).mpr (Ne.symm hnot.1)
      simp [initCap, hbf, ih hnot.2]
    | blk l r =>
      simp only [tokenIds, List.mem_cons, not_or] at hnot
      have hfl : Nat.beq l ep = false := (natBeq_false_iff l ep).mpr (Ne.symm hnot.1)
      have hfr : Nat.beq r ep = false := (natBeq_false_iff r ep).mpr (Ne.symm hnot.2.1)
      simp [initCap, hfl, hfr, ih hnot.2.2]

theorem initCap_eq_zero_of_not_mem {ts : List SymTok} {ep : Nat} (h : ep ∉ tokenIds ts) :
    initCap ts ep = 0 := by
  have := initCap_append_right (ts2 := []) h
  simpa using this

theorem edgeDeg_eq_zero_of_not_mem {es : List (Nat × Nat)} {ep : Nat}
    (h : ∀ e ∈ es, e.1 ≠ ep ∧ e.2 ≠ ep) : edgeDeg es ep = 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    have huv := h (u, v) (List.mem_cons_self ..)
    have hfu : Nat.beq u ep = false := (natBeq_false_iff u ep).mpr huv.1
    have hfv : Nat.beq v ep = false := (natBeq_false_iff v ep).mpr huv.2
    simp [edgeDeg, hfu, hfv, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem edgeDeg_cons_normEdge {u v : Nat} (hne : u ≠ v) (es : List (Nat × Nat)) (x : Nat) :
    edgeDeg (normEdge u v :: es) x =
      (if x = u ∨ x = v then 1 else 0) + edgeDeg es x := by
  rw [normEdge_eq]
  split
  · simp only [edgeDeg]
    by_cases h1 : x = u
    · subst h1
      have hf : Nat.beq v x = false := (natBeq_false_iff v x).mpr (Ne.symm hne)
      simp [hf]
    · by_cases h2 : x = v
      · subst h2
        have hf : Nat.beq u x = false := (natBeq_false_iff u x).mpr hne
        simp [hf]
      · have hf1 : Nat.beq u x = false := (natBeq_false_iff u x).mpr (Ne.symm h1)
        have hf2 : Nat.beq v x = false := (natBeq_false_iff v x).mpr (Ne.symm h2)
        simp [hf1, hf2, h1, h2]
  · simp only [edgeDeg]
    by_cases h1 : x = u
    · subst h1
      have hf : Nat.beq v x = false := (natBeq_false_iff v x).mpr (Ne.symm hne)
      simp [hf]
    · by_cases h2 : x = v
      · subst h2
        have hf : Nat.beq u x = false := (natBeq_false_iff u x).mpr hne
        simp [hf]
      · have hf1 : Nat.beq u x = false := (natBeq_false_iff u x).mpr (Ne.symm h1)
        have hf2 : Nat.beq v x = false := (natBeq_false_iff v x).mpr (Ne.symm h2)
        simp [hf1, hf2, h1, h2]

theorem edgeDeg_ge_one_of_mem {es : List (Nat × Nat)} {u v : Nat} (hne : u ≠ v)
    (hm : normEdge u v ∈ es) : 1 ≤ edgeDeg es u := by
  induction es with
  | nil => cases hm
  | cons e rest ih =>
    cases hm with
    | head =>
      rw [edgeDeg_cons_normEdge hne]
      simp
    | tail _ h' =>
      rcases e with ⟨a, b⟩
      simp only [edgeDeg]
      have := ih h'
      omega

theorem edgeDeg_ge_two_of_two_mem {es : List (Nat × Nat)} {u v1 v2 : Nat}
    (hnd : es.Nodup) (h1 : u ≠ v1) (h2 : u ≠ v2) (h12 : v1 ≠ v2)
    (hm1 : normEdge u v1 ∈ es) (hm2 : normEdge u v2 ∈ es) :
    2 ≤ edgeDeg es u := by
  have hne_edges : normEdge u v1 ≠ normEdge u v2 := by
    intro heq
    rw [normEdge_eq, normEdge_eq] at heq
    by_cases hlt1 : u < v1 <;> by_cases hlt2 : u < v2
    · simp only [hlt1, hlt2, ↓reduceIte, Prod.mk.injEq] at heq; exact h12 heq.2
    · simp only [hlt1, hlt2, ↓reduceIte, Prod.mk.injEq] at heq; omega
    · simp only [hlt1, hlt2, ↓reduceIte, Prod.mk.injEq] at heq; omega
    · simp only [hlt1, hlt2, ↓reduceIte, Prod.mk.injEq] at heq; exact h12 heq.1
  induction es with
  | nil => cases hm1
  | cons e rest ih =>
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    rcases List.mem_cons.mp hm1 with h1eq | hm1'
    · rcases List.mem_cons.mp hm2 with h2eq | hm2'
      · exact False.elim (hne_edges (h1eq.trans h2eq.symm))
      · rw [← h1eq, edgeDeg_cons_normEdge h1]
        have := edgeDeg_ge_one_of_mem h2 hm2'
        simp; omega
    · rcases List.mem_cons.mp hm2 with h2eq | hm2'
      · rw [← h2eq, edgeDeg_cons_normEdge h2]
        have := edgeDeg_ge_one_of_mem h1 hm1'
        simp; omega
      · rcases e with ⟨a, b⟩
        simp only [edgeDeg]
        have := ih hnd_r hm1' hm2'
        omega

theorem sameToken_append_iff (ts1 ts2 : List SymTok) (u v : Nat) :
    sameToken (ts1 ++ ts2) u v = true ↔
      sameToken ts1 u v = true ∨ sameToken ts2 u v = true := by
  simp only [sameToken_eq_true_iff, List.mem_append]
  constructor
  · rintro ⟨t, h1 | h2, hu, hv⟩
    · exact Or.inl ⟨t, h1, hu, hv⟩
    · exact Or.inr ⟨t, h2, hu, hv⟩
  · rintro (⟨t, h1, hu, hv⟩ | ⟨t, h2, hu, hv⟩)
    · exact ⟨t, Or.inl h1, hu, hv⟩
    · exact ⟨t, Or.inr h2, hu, hv⟩

/-! ### Well-formedness preservation for `gapPeek` and `expandEndpoint` -/

theorem replaceNthGap_split {rep : List SymTok} {k : Nat} {ts ts' : List SymTok}
    (h : replaceNthGap rep k ts = some ts') :
    ∃ pre post, ts = pre ++ .gap :: post ∧ ts' = pre ++ rep ++ post := by
  induction ts generalizing k ts' with
  | nil => simp [replaceNthGap] at h
  | cons t rest ih =>
    cases t with
    | gap =>
      cases k with
      | zero =>
        simp only [replaceNthGap, Option.some.injEq] at h
        exact ⟨[], rest, rfl, by simpa using h.symm⟩
      | succ k' =>
        simp only [replaceNthGap, Option.map_eq_some_iff] at h
        rcases h with ⟨r', hr', rfl⟩
        rcases ih hr' with ⟨pre, post, rfl, rfl⟩
        exact ⟨.gap :: pre, post, rfl, by simp [List.append_assoc]⟩
    | sing a =>
      simp only [replaceNthGap, Option.map_eq_some_iff] at h
      rcases h with ⟨r', hr', rfl⟩
      rcases ih hr' with ⟨pre, post, rfl, rfl⟩
      exact ⟨.sing a :: pre, post, rfl, by simp [List.append_assoc]⟩
    | blk l r =>
      simp only [replaceNthGap, Option.map_eq_some_iff] at h
      rcases h with ⟨r', hr', rfl⟩
      rcases ih hr' with ⟨pre, post, rfl, rfl⟩
      exact ⟨.blk l r :: pre, post, rfl, by simp [List.append_assoc]⟩

/-- Helper: inserting fresh tokens (with IDs ≥ `st.nextId`, nodup, all `< nextId'`)
    into a gap preserves `WFState` (and optionally adding a valid edge from `ep` to `f`). -/
theorem wf_replace_gap {st : SymState} (hwf : WFState st)
    {pre post rep : List SymTok} (htoks : st.tokens = pre ++ .gap :: post)
    {newNext : Nat} (hnext_le : st.nextId ≤ newNext)
    (hrep_nd : (tokenIds rep).Nodup)
    (hrep_ge : ∀ id ∈ tokenIds rep, st.nextId ≤ id ∧ id < newNext) :
    WFState { tokens := pre ++ rep ++ post, edges := st.edges, cycle := false, nextId := newNext } := by
  have hids_old : tokenIds st.tokens = tokenIds pre ++ tokenIds post := by
    rw [htoks, tokenIds_append]; rfl
  have hids_new : tokenIds (pre ++ rep ++ post) = tokenIds pre ++ tokenIds rep ++ tokenIds post := by
    rw [tokenIds_append, tokenIds_append]
  have hdisj_rep_old : ∀ x ∈ tokenIds rep, x ∉ tokenIds st.tokens := by
    intro x hx hm
    have hlt := hwf.ids_lt x hm
    have hge := (hrep_ge x hx).1
    omega
  have hnd_pre_post : (tokenIds pre ++ tokenIds post).Nodup := hids_old ▸ hwf.ids_nd
  have hnd_new : (tokenIds (pre ++ rep ++ post)).Nodup := by
    rw [hids_new]
    have hnd_pre := (List.nodup_append.mp hnd_pre_post).1
    have hnd_post := (List.nodup_append.mp hnd_pre_post).2.1
    have hdisj_pp := (List.nodup_append.mp hnd_pre_post).2.2
    have h1 : (tokenIds pre ++ tokenIds rep).Nodup :=
      List.nodup_append.mpr ⟨hnd_pre, hrep_nd, fun a ha b hb heq =>
        hdisj_rep_old b hb (by rw [hids_old]; exact List.mem_append_left _ (heq ▸ ha))⟩
    refine List.nodup_append.mpr ⟨h1, hnd_post, fun a ha b hb heq => ?_⟩
    rcases List.mem_append.mp ha with ha1 | ha2
    · exact hdisj_pp a ha1 b hb heq
    · exact hdisj_rep_old a ha2 (by rw [hids_old]; exact List.mem_append_right _ (heq ▸ hb))
  refine ⟨?_, ?_, hnd_new, hwf.edges_nd, ?_, ?_⟩
  · have htr := hwf.ntracked
    rw [htoks, numTracked_append] at htr
    simp only [numTracked] at htr
    rw [numTracked_append, numTracked_append]
    omega
  · intro id hid
    dsimp only at hid ⊢
    rw [hids_new, List.mem_append, List.mem_append] at hid
    rcases hid with (h1 | h2) | h3
    · have := hwf.ids_lt id (by rw [hids_old]; exact List.mem_append_left _ h1); omega
    · exact (hrep_ge id h2).2
    · have := hwf.ids_lt id (by rw [hids_old]; exact List.mem_append_right _ h3); omega
  · intro e he
    have hok := hwf.edges_ok e he
    have he1 : e.1 ∈ tokenIds (pre ++ rep ++ post) := by
      rw [hids_new]; rw [hids_old] at hok
      rcases List.mem_append.mp hok.2.1 with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    have he2 : e.2 ∈ tokenIds (pre ++ rep ++ post) := by
      rw [hids_new]; rw [hids_old] at hok
      rcases List.mem_append.mp hok.2.2.1 with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    have hnot_same : sameToken (pre ++ rep ++ post) e.1 e.2 = false := by
      cases hs : sameToken (pre ++ rep ++ post) e.1 e.2
      · rfl
      · exfalso
        rcases (sameToken_eq_true_iff ..).mp hs with ⟨t, ht, htu, htv⟩
        rw [List.mem_append, List.mem_append] at ht
        rcases ht with (h1 | h2) | h3
        · have hbad := (sameToken_eq_true_iff st.tokens e.1 e.2).mpr
            ⟨t, by rw [htoks]; exact List.mem_append_left _ h1, htu, htv⟩
          rw [hok.2.2.2] at hbad; cases hbad
        · have he1_rep : e.1 ∈ tokenIds rep := (mem_tokenIds_iff rep e.1).mpr ⟨t, h2, htu⟩
          exact hdisj_rep_old e.1 he1_rep hok.2.1
        · have hbad := (sameToken_eq_true_iff st.tokens e.1 e.2).mpr
            ⟨t, by rw [htoks]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h3), htu, htv⟩
          rw [hok.2.2.2] at hbad; cases hbad
    exact ⟨hok.1, he1, he2, hnot_same⟩
  · intro id hid
    rw [hids_new, List.mem_append, List.mem_append] at hid
    rcases hid with (h1 | h2) | h3
    · have hcap_eq : initCap (pre ++ rep ++ post) id = initCap st.tokens id := by
        rw [List.append_assoc, initCap_append_left h1, htoks, initCap_append_left h1]
      rw [hcap_eq]
      exact hwf.deg_le id (by rw [hids_old]; exact List.mem_append_left _ h1)
    · have hdeg0 : edgeDeg st.edges id = 0 := by
        apply edgeDeg_eq_zero_of_not_mem
        intro e he
        have hok := hwf.edges_ok e he
        exact ⟨fun heq => hdisj_rep_old id h2 (heq ▸ hok.2.1),
               fun heq => hdisj_rep_old id h2 (heq ▸ hok.2.2.1)⟩
      rw [hdeg0]; exact Nat.zero_le _
    · have hnot_pre : id ∉ tokenIds pre := fun hp =>
        (List.nodup_append.mp hnd_pre_post).2.2 id hp id h3 rfl
      have hnot_rep : id ∉ tokenIds rep := fun hr =>
        hdisj_rep_old id hr (by rw [hids_old]; exact List.mem_append_right _ h3)
      have hcap_eq : initCap (pre ++ rep ++ post) id = initCap st.tokens id := by
        rw [List.append_assoc, initCap_append_right hnot_pre, initCap_append_right hnot_rep,
            htoks, initCap_append_right hnot_pre]
        rfl
      rw [hcap_eq]
      exact hwf.deg_le id (by rw [hids_old]; exact List.mem_append_right _ h3)

/-- Adding a valid edge between two distinct free endpoints in different tokens preserves `WFState`. -/
theorem wf_add_edge {st : SymState} (hwf : WFState st) {u v : Nat}
    (hu : u ∈ tokenIds st.tokens) (hv : v ∈ tokenIds st.tokens)
    (hne : u ≠ v) (hnsame : sameToken st.tokens u v = false)
    (hnoedge : hasEdge st.edges u v = false)
    (hcu : 0 < capOf st u) (hcv : 0 < capOf st v) :
    WFState { st with edges := normEdge u v :: st.edges } := by
  have hnot_mem : normEdge u v ∉ st.edges := fun hm => by
    have := (hasEdge_eq_true_iff st.edges u v).mpr hm
    rw [hnoedge] at this; cases this
  have hnd' : (normEdge u v :: st.edges).Nodup := List.nodup_cons.mpr ⟨hnot_mem, hwf.edges_nd⟩
  refine ⟨hwf.ntracked, hwf.ids_lt, hwf.ids_nd, hnd', ?_, ?_⟩
  · intro e he
    cases he with
    | head =>
      rw [normEdge_eq]
      split
      · rename_i hlt; exact ⟨hlt, hu, hv, hnsame⟩
      · rename_i hge
        have hns2 : sameToken st.tokens v u = false := by
          cases hs : sameToken st.tokens v u
          · rfl
          · exfalso
            rcases (sameToken_eq_true_iff st.tokens v u).mp hs with ⟨t, ht, htv, htu⟩
            have := (sameToken_eq_true_iff st.tokens u v).mpr ⟨t, ht, htu, htv⟩
            rw [hnsame] at this; cases this
        exact ⟨by omega, hv, hu, hns2⟩
    | tail _ hm => exact hwf.edges_ok e hm
  · intro id hid
    rw [edgeDeg_cons_normEdge hne]
    by_cases h1 : id = u
    · subst h1
      simp only [true_or, ↓reduceIte]
      unfold capOf at hcu; omega
    · by_cases h2 : id = v
      · subst h2
        simp only [or_true, ↓reduceIte]
        unfold capOf at hcv; omega
      · simp only [h1, h2, or_self, ↓reduceIte, Nat.zero_add]
        exact hwf.deg_le id hid

theorem wf_stripGaps {st : SymState} (hwf : WFState st) :
    WFState { st with tokens := stripGaps st.tokens, cycle := true } := by
  refine ⟨?_, ?_, ?_, hwf.edges_nd, ?_, ?_⟩
  · rw [numTracked_stripGaps]; exact hwf.ntracked
  · intro id hid; rw [tokenIds_stripGaps] at hid; exact hwf.ids_lt id hid
  · rw [tokenIds_stripGaps]; exact hwf.ids_nd
  · intro e he
    have hok := hwf.edges_ok e he
    rw [tokenIds_stripGaps, sameToken_stripGaps]
    exact hok
  · intro id hid
    rw [tokenIds_stripGaps] at hid
    rw [initCap_stripGaps]
    exact hwf.deg_le id hid

def gapPeekRepB (side : PeekSide) (nextId : Nat) : List SymTok :=
  match side with
  | .top => [.blk nextId (nextId + 1), .gap]
  | .bot => [.gap, .blk nextId (nextId + 1)]

def gapPeekRepS (side : PeekSide) (nextId : Nat) : List SymTok :=
  match side with
  | .top => [.sing nextId, .gap]
  | .bot => [.gap, .sing nextId]

theorem gapPeek_eq_some_iff {st stE stB stS : SymState} {gIdx : Nat} {side : PeekSide} :
    gapPeek st gIdx side = some (stE, stB, stS) ↔
      st.cycle = false ∧
      ∃ tE tB tS,
        replaceNthGap [] gIdx st.tokens = some tE ∧
        replaceNthGap (gapPeekRepB side st.nextId) gIdx st.tokens = some tB ∧
        replaceNthGap (gapPeekRepS side st.nextId) gIdx st.tokens = some tS ∧
        stE = { st with tokens := tE } ∧
        stB = { st with tokens := tB, nextId := st.nextId + 2 } ∧
        stS = { st with tokens := tS, nextId := st.nextId + 2 } := by
  unfold gapPeek gapPeekRepB gapPeekRepS
  cases hcyc : st.cycle
  · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    cases side <;> dsimp only
    · cases h1 : replaceNthGap [] gIdx st.tokens <;>
      cases h2 : replaceNthGap [.blk st.nextId (st.nextId + 1), .gap] gIdx st.tokens <;>
      cases h3 : replaceNthGap [.sing st.nextId, .gap] gIdx st.tokens <;>
      simp [eq_comm]
    · cases h1 : replaceNthGap [] gIdx st.tokens <;>
      cases h2 : replaceNthGap [.gap, .blk st.nextId (st.nextId + 1)] gIdx st.tokens <;>
      cases h3 : replaceNthGap [.gap, .sing st.nextId] gIdx st.tokens <;>
      simp [eq_comm]
  · simp

theorem gapPeek_wf {st stE stB stS : SymState} {gIdx : Nat} {side : PeekSide}
    (hwf : WFState st) (hp : gapPeek st gIdx side = some (stE, stB, stS)) :
    WFState stE ∧ WFState stB ∧ WFState stS := by
  rcases (gapPeek_eq_some_iff.mp hp) with ⟨hcyc, tE, tB, tS, h1, h2, h3, rfl, rfl, rfl⟩
  rcases replaceNthGap_split h1 with ⟨pE, qE, htE1, htE2⟩
  rcases replaceNthGap_split h2 with ⟨pB, qB, htB1, htB2⟩
  rcases replaceNthGap_split h3 with ⟨pS, qS, htS1, htS2⟩
  refine ⟨?_, ?_, ?_⟩
  · have hw := wf_replace_gap (rep := []) hwf htE1 (Nat.le_refl _) (by simp [tokenIds]) (by intro id hid; cases hid)
    simpa [htE2, hcyc] using hw
  · have hndB : (tokenIds (gapPeekRepB side st.nextId)).Nodup := by
      cases side <;> simp [gapPeekRepB, tokenIds]
    have hgeB : ∀ id ∈ tokenIds (gapPeekRepB side st.nextId), st.nextId ≤ id ∧ id < st.nextId + 2 := by
      cases side <;> intro id hid <;> simp [gapPeekRepB, tokenIds] at hid <;> rcases hid with rfl | rfl <;> omega
    have hw := wf_replace_gap hwf htB1 (by omega) hndB hgeB
    simpa [htB2, hcyc] using hw
  · have hndS : (tokenIds (gapPeekRepS side st.nextId)).Nodup := by
      cases side <;> simp [gapPeekRepS, tokenIds]
    have hgeS : ∀ id ∈ tokenIds (gapPeekRepS side st.nextId), st.nextId ≤ id ∧ id < st.nextId + 2 := by
      cases side <;> intro id hid <;> simp [gapPeekRepS, tokenIds] at hid <;> subst hid <;> omega
    have hw := wf_replace_gap hwf htS1 (by omega) hndS hgeS
    simpa [htS2, hcyc] using hw

theorem expandReconnectAux_wf {st : SymState} {ep epCap : Nat} {ids : List Nat}
    (hwf : WFState st) (hcap_ep : 0 < capOf st ep) (hsub : ∀ x ∈ ids, x ∈ tokenIds st.tokens) :
    ∀ st' ∈ expandReconnectAux st ep epCap ids, WFState st' := by
  have hep_in : ep ∈ tokenIds st.tokens := by
    by_cases hm : ep ∈ tokenIds st.tokens
    · exact hm
    · exfalso
      have h0 := initCap_eq_zero_of_not_mem hm
      unfold capOf at hcap_ep; omega
  induction ids with
  | nil => intro _ h; cases h
  | cons other rest ih =>
    intro st' hmem
    have hother_in : other ∈ tokenIds st.tokens := hsub other (List.mem_cons_self ..)
    have hrest_sub : ∀ x ∈ rest, x ∈ tokenIds st.tokens := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    simp only [expandReconnectAux] at hmem
    split at hmem
    · exact ih hrest_sub st' hmem
    · rename_i hcond
      simp only [Bool.or_eq_true, natBeq_true_iff, not_or] at hcond
      have hne : ep ≠ other := Ne.symm hcond.1.1.1
      have hocap : 0 < capOf st other := by have := hcond.1.1.2; omega
      have hnsame : sameToken st.tokens ep other = false := by
        cases h : sameToken st.tokens ep other
        · rfl
        · exact False.elim (hcond.1.2 h)
      have hnoedge : hasEdge st.edges ep other = false := by
        cases h : hasEdge st.edges ep other
        · rfl
        · exact False.elim (hcond.2 h)
      have hwf_add := wf_add_edge hwf hep_in hother_in hne hnsame hnoedge hcap_ep hocap
      split at hmem
      · split at hmem
        · split at hmem
          · cases hmem with
            | head => exact wf_stripGaps hwf_add
            | tail _ hm => exact ih hrest_sub st' hm
          · exact ih hrest_sub st' hmem
        · cases hmem with
          | head => exact ⟨hwf_add.ntracked, hwf_add.ids_lt, hwf_add.ids_nd, hwf_add.edges_nd, hwf_add.edges_ok, hwf_add.deg_le⟩
          | tail _ hm => exact ih hrest_sub st' hm
      · cases hmem with
        | head => exact ⟨hwf_add.ntracked, hwf_add.ids_lt, hwf_add.ids_nd, hwf_add.edges_nd, hwf_add.edges_ok, hwf_add.deg_le⟩
        | tail _ hm => exact ih hrest_sub st' hm

theorem expandGapsAux_wf {st : SymState} {ep : Nat}
    (hwf : WFState st) (hcap_ep : 0 < capOf st ep)
    (revPre rest : List SymTok) (htoks : st.tokens = revPre.reverse ++ rest) :
    ∀ st' ∈ expandGapsAux st ep revPre rest, WFState st' := by
  have hep_in : ep ∈ tokenIds st.tokens := by
    by_cases hm : ep ∈ tokenIds st.tokens
    · exact hm
    · exfalso
      have h0 := initCap_eq_zero_of_not_mem hm
      unfold capOf at hcap_ep; omega
  have hep_lt : ep < st.nextId := hwf.ids_lt ep hep_in
  induction rest generalizing revPre with
  | nil => intro _ h; cases h
  | cons t tl ih =>
    intro st' hmem
    cases t with
    | gap =>
      simp only [expandGapsAux, List.mem_cons] at hmem
      have mk_wf : ∀ (sh : SymTok), (tokenIds [sh]).Nodup →
          (∀ id ∈ tokenIds [sh], st.nextId ≤ id ∧ id < st.nextId + 2) →
          st.nextId ∈ tokenIds [sh] →
          0 < initCap [sh] st.nextId →
          WFState { tokens := revPre.reverse ++ (.gap :: sh :: .gap :: tl),
                    edges := normEdge ep st.nextId :: st.edges,
                    cycle := false, nextId := st.nextId + 2 } := by
        intro sh hnd_sh hge_sh hf_in hf_cap
        have hrep_eq : revPre.reverse ++ (.gap :: sh :: .gap :: tl) =
            revPre.reverse ++ [.gap, sh, .gap] ++ tl := by simp [List.append_assoc]
        have hrep_ids : tokenIds [.gap, sh, .gap] = tokenIds [sh] := by
          cases sh <;> simp [tokenIds]
        have hnd_rep : (tokenIds [.gap, sh, .gap]).Nodup := by rw [hrep_ids]; exact hnd_sh
        have hge_rep : ∀ id ∈ tokenIds [.gap, sh, .gap], st.nextId ≤ id ∧ id < st.nextId + 2 := by
          rw [hrep_ids]; exact hge_sh
        have hwf1 := wf_replace_gap hwf htoks (by omega) hnd_rep hge_rep
        rw [← hrep_eq] at hwf1
        let st1 : SymState := { tokens := revPre.reverse ++ (.gap :: sh :: .gap :: tl),
                                edges := st.edges, cycle := false, nextId := st.nextId + 2 }
        have hids_old : tokenIds st.tokens = tokenIds revPre.reverse ++ tokenIds tl := by
          rw [htoks, tokenIds_append]; rfl
        have hep_in1 : ep ∈ tokenIds st1.tokens := by
          dsimp only [st1]; rw [hrep_eq, tokenIds_append, tokenIds_append]
          rw [hids_old] at hep_in
          rcases List.mem_append.mp hep_in with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · exact List.mem_append_right _ h2
        have hf_in1 : st.nextId ∈ tokenIds st1.tokens := by
          dsimp only [st1]; rw [hrep_eq, tokenIds_append, tokenIds_append, hrep_ids]
          exact List.mem_append_left _ (List.mem_append_right _ hf_in)
        have hnsame1 : sameToken st1.tokens ep st.nextId = false := by
          cases hs : sameToken st1.tokens ep st.nextId
          · rfl
          · exfalso
            rcases (sameToken_eq_true_iff ..).mp hs with ⟨tok, htok, htep, htf⟩
            dsimp only [st1] at htok
            rw [hrep_eq, List.mem_append, List.mem_append] at htok
            rcases htok with (h1 | h2) | h3
            · have hf_old : st.nextId ∈ tokenIds st.tokens := by
                rw [hids_old]; exact List.mem_append_left _ ((mem_tokenIds_iff ..).mpr ⟨tok, h1, htf⟩)
              have := hwf.ids_lt _ hf_old; omega
            · have hep_sh : ep ∈ tokenIds [.gap, sh, .gap] := (mem_tokenIds_iff ..).mpr ⟨tok, h2, htep⟩
              have := (hge_rep ep hep_sh).1; omega
            · have hf_old : st.nextId ∈ tokenIds st.tokens := by
                rw [hids_old]; exact List.mem_append_right _ ((mem_tokenIds_iff ..).mpr ⟨tok, h3, htf⟩)
              have := hwf.ids_lt _ hf_old; omega
        have hnoedge1 : hasEdge st.edges ep st.nextId = false := by
          cases he : hasEdge st.edges ep st.nextId
          · rfl
          · exfalso
            have hm := (hasEdge_eq_true_iff st.edges ep st.nextId).mp he
            have hok := hwf.edges_ok _ hm
            rw [normEdge_eq] at hok
            have hlt : ep < st.nextId := hep_lt
            simp only [hlt, ↓reduceIte] at hok
            have := hwf.ids_lt _ hok.2.2.1; omega
        have hcap_ep1 : 0 < capOf st1 ep := by
          have hcap_eq : initCap st1.tokens ep = initCap st.tokens ep := by
            dsimp only [st1]
            rw [hids_old] at hep_in
            rcases List.mem_append.mp hep_in with h1 | h2
            · rw [initCap_append_left h1, htoks, initCap_append_left h1]
            · have hnd_pp : (tokenIds revPre.reverse ++ tokenIds tl).Nodup := hids_old ▸ hwf.ids_nd
              have hnot_pre : ep ∉ tokenIds revPre.reverse := fun hp =>
                (List.nodup_append.mp hnd_pp).2.2 ep hp ep h2 rfl
              have hnot_sh : ep ∉ tokenIds [.gap, sh, .gap] := fun hsh => by
                have := (hge_rep ep hsh).1; omega
              rw [hrep_eq, List.append_assoc, initCap_append_right hnot_pre,
                  initCap_append_right hnot_sh, htoks, initCap_append_right hnot_pre]
              rfl
          unfold capOf at hcap_ep ⊢
          rw [hcap_eq]; exact hcap_ep
        have hcap_f1 : 0 < capOf st1 st.nextId := by
          have hnot_pre : st.nextId ∉ tokenIds revPre.reverse := fun hp => by
            have := hwf.ids_lt _ (by rw [hids_old]; exact List.mem_append_left _ hp); omega
          have hcap_f : initCap st1.tokens st.nextId = initCap [sh] st.nextId := by
            dsimp only [st1]
            rw [initCap_append_right hnot_pre]
            simp only [initCap]
            have heq_app : sh :: .gap :: tl = [sh] ++ (.gap :: tl) := rfl
            rw [heq_app, initCap_append_left (ts1 := [sh]) hf_in]
          have hdeg_f : edgeDeg st.edges st.nextId = 0 := by
            apply edgeDeg_eq_zero_of_not_mem
            intro e he
            have hok := hwf.edges_ok e he
            exact ⟨fun h1 => by have := hwf.ids_lt _ (h1 ▸ hok.2.1); omega,
                   fun h2 => by have := hwf.ids_lt _ (h2 ▸ hok.2.2.1); omega⟩
          unfold capOf; dsimp only [st1]
          rw [hcap_f, hdeg_f]; omega
        exact wf_add_edge hwf1 hep_in1 hf_in1 (by omega) hnsame1 hnoedge1 hcap_ep1 hcap_f1
      rcases hmem with rfl | rfl | rfl | hrest
      · exact mk_wf (.sing st.nextId) (by simp [tokenIds])
          (by intro id hid; simp [tokenIds] at hid; subst hid; omega)
          (by simp [tokenIds]) (by simp [initCap])
      · exact mk_wf (.blk st.nextId (st.nextId + 1)) (by simp [tokenIds])
          (by intro id hid; simp [tokenIds] at hid; rcases hid with rfl | rfl <;> omega)
          (by simp [tokenIds]) (by simp [initCap])
      · exact mk_wf (.blk (st.nextId + 1) st.nextId) (by simp [tokenIds])
          (by intro id hid; simp [tokenIds] at hid; rcases hid with rfl | rfl <;> omega)
          (by simp [tokenIds]) (by simp [initCap])
      · exact ih (.gap :: revPre) (by simpa [List.reverse_cons, List.append_assoc] using htoks) st' hrest
    | sing a =>
      simp only [expandGapsAux] at hmem
      exact ih (.sing a :: revPre) (by simpa [List.reverse_cons, List.append_assoc] using htoks) st' hmem
    | blk l r =>
      simp only [expandGapsAux] at hmem
      exact ih (.blk l r :: revPre) (by simpa [List.reverse_cons, List.append_assoc] using htoks) st' hmem

theorem expandEndpoint_wf {st : SymState} {ep : Nat}
    (hwf : WFState st) (hcap_ep : 0 < capOf st ep) :
    ∀ st' ∈ expandEndpoint st ep, WFState st' := by
  intro st' hm
  unfold expandEndpoint at hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact expandReconnectAux_wf hwf hcap_ep (fun _ h => h) st' h1
  · exact expandGapsAux_wf hwf hcap_ep [] st.tokens rfl st' h2

/-! ### Soundness of `gapPeek` -/

theorem segsMatch_split_at {env : Nat → Nat} {ts1 ts2 : List SymTok} {ss : List (List (List Nat))}
    (h : SegsMatch env (ts1 ++ ts2) ss) :
    ∃ ss1 ss2, ss = ss1 ++ ss2 ∧ SegsMatch env ts1 ss1 ∧ SegsMatch env ts2 ss2 := by
  induction ts1 generalizing ss with
  | nil => exact ⟨[], ss, rfl, trivial, h⟩
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s srest =>
      rcases ih h.2 with ⟨ss1, ss2, rfl, h1, h2⟩
      exact ⟨s :: ss1, ss2, rfl, ⟨h.1, h1⟩, h2⟩

theorem replaceNthGap_split3 {repB repS : List SymTok} {k : Nat} {ts tE tB tS : List SymTok}
    (h1 : replaceNthGap [] k ts = some tE)
    (h2 : replaceNthGap repB k ts = some tB)
    (h3 : replaceNthGap repS k ts = some tS) :
    ∃ pre post,
      ts = pre ++ .gap :: post ∧
      tE = pre ++ post ∧
      tB = pre ++ repB ++ post ∧
      tS = pre ++ repS ++ post := by
  induction ts generalizing k tE tB tS with
  | nil => simp [replaceNthGap] at h1
  | cons t tl ih =>
    cases t with
    | gap =>
      cases k with
      | zero =>
        simp only [replaceNthGap, Option.some.injEq] at h1 h2 h3
        exact ⟨[], tl, rfl, by simpa using h1.symm, by simpa using h2.symm, by simpa using h3.symm⟩
      | succ k' =>
        simp only [replaceNthGap, Option.map_eq_some_iff] at h1 h2 h3
        rcases h1 with ⟨a1, ha1, rfl⟩
        rcases h2 with ⟨a2, ha2, rfl⟩
        rcases h3 with ⟨a3, ha3, rfl⟩
        rcases ih ha1 ha2 ha3 with ⟨pre, post, rfl, rfl, rfl, rfl⟩
        exact ⟨.gap :: pre, post, rfl, rfl, by simp [List.append_assoc], by simp [List.append_assoc]⟩
    | sing a =>
      simp only [replaceNthGap, Option.map_eq_some_iff] at h1 h2 h3
      rcases h1 with ⟨a1, ha1, rfl⟩
      rcases h2 with ⟨a2, ha2, rfl⟩
      rcases h3 with ⟨a3, ha3, rfl⟩
      rcases ih ha1 ha2 ha3 with ⟨pre, post, rfl, rfl, rfl, rfl⟩
      exact ⟨.sing a :: pre, post, rfl, rfl, by simp [List.append_assoc], by simp [List.append_assoc]⟩
    | blk l r' =>
      simp only [replaceNthGap, Option.map_eq_some_iff] at h1 h2 h3
      rcases h1 with ⟨a1, ha1, rfl⟩
      rcases h2 with ⟨a2, ha2, rfl⟩
      rcases h3 with ⟨a3, ha3, rfl⟩
      rcases ih ha1 ha2 ha3 with ⟨pre, post, rfl, rfl, rfl, rfl⟩
      exact ⟨.blk l r' :: pre, post, rfl, rfl, by simp [List.append_assoc], by simp [List.append_assoc]⟩

theorem gapPeek_sound {n : Nat} {pi : List Nat} {st stE stB stS : SymState}
    {gIdx : Nat} {side : PeekSide}
    (hperm : IsPerm n pi) (hwf : WFState st)
    (hreal : Realizes n pi st) (hp : gapPeek st gIdx side = some (stE, stB, stS)) :
    Realizes n pi stE ∨ Realizes n pi stB ∨ Realizes n pi stS := by
  rcases hreal with ⟨r⟩
  rcases (gapPeek_eq_some_iff.mp hp) with ⟨_, tE, tB, tS, h1, h2, h3, rfl, rfl, rfl⟩
  rcases replaceNthGap_split3 h1 h2 h3 with ⟨pre, post, htoks, htE, htB, htS⟩
  have hm0 := r.hmatch
  rw [htoks] at hm0
  rcases segsMatch_split_at hm0 with ⟨sPre, sRest, hsegs, hmPre, hmRest⟩
  cases sRest with
  | nil => exact False.elim hmRest
  | cons sGap sPost =>
    have hmPost := hmRest.2
    have hruns_eq : sPre.flatten ++ sGap ++ sPost.flatten = maximalRuns n pi := by
      have h := r.hruns
      rw [hsegs, List.flatten_append, List.flatten_cons, ← List.append_assoc] at h
      exact h
    have hsplit_gap : sGap = [] ∨
        ∃ w rest, (side = .top ∧ sGap = w :: rest ∨ side = .bot ∧ sGap = rest ++ [w]) := by
      cases side
      · cases sGap with
        | nil => exact Or.inl rfl
        | cons w rest => exact Or.inr ⟨w, rest, Or.inl ⟨rfl, rfl⟩⟩
      · cases hrev : sGap.reverse with
        | nil =>
          have : sGap = [] := by simpa using congrArg List.reverse hrev
          exact Or.inl this
        | cons w revRest =>
          have hsg : sGap = revRest.reverse ++ [w] := by
            simpa using congrArg List.reverse hrev
          exact Or.inr ⟨w, revRest.reverse, Or.inr ⟨rfl, hsg⟩⟩
    rcases hsplit_gap with rfl | ⟨w, rest, hside_eq⟩
    · left
      refine ⟨⟨r.env, sPre ++ sPost, ?_, ?_, r.hedges⟩⟩
      · rw [htE]; exact segsMatch_append hmPre hmPost
      · rw [List.flatten_append]; simpa using hruns_eq
    · have hw_in : w ∈ maximalRuns n pi := by
        rw [← hruns_eq]
        rcases hside_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hw_cyc : IsCycRun n w := maximalRuns_valid hperm w hw_in
      have hw_ne : w ≠ [] := isCycRun_ne_nil hw_cyc
      have hagree : ∀ (v1 v2 : Nat),
          (∀ id ∈ tokenIds pre, r.env id = updateEnv (updateEnv r.env st.nextId v1) (st.nextId + 1) v2 id) ∧
          (∀ id ∈ tokenIds post, r.env id = updateEnv (updateEnv r.env st.nextId v1) (st.nextId + 1) v2 id) ∧
          (∀ e ∈ st.edges, cycAdj n
            (updateEnv (updateEnv r.env st.nextId v1) (st.nextId + 1) v2 e.1)
            (updateEnv (updateEnv r.env st.nextId v1) (st.nextId + 1) v2 e.2)) := by
        intro v1 v2
        have hold_lt : ∀ id ∈ tokenIds st.tokens, id < st.nextId := hwf.ids_lt
        have hids_eq : tokenIds st.tokens = tokenIds pre ++ tokenIds post := by
          rw [htoks, tokenIds_append]; rfl
        refine ⟨?_, ?_, ?_⟩
        · intro id hid
          have hlt := hold_lt id (by rw [hids_eq]; exact List.mem_append_left _ hid)
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        · intro id hid
          have hlt := hold_lt id (by rw [hids_eq]; exact List.mem_append_right _ hid)
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        · intro e he
          have hok := hwf.edges_ok e he
          have hlt1 := hold_lt e.1 hok.2.1
          have hlt2 := hold_lt e.2 hok.2.2.1
          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
              updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
          exact r.hedges e he
      cases hw : w with
      | nil => exact False.elim (hw_ne hw)
      | cons x tl =>
        cases tl with
        | nil =>
          right; right
          let env' := updateEnv (updateEnv r.env st.nextId x) (st.nextId + 1) 0
          have ⟨haPre, haPost, haEdg⟩ := hagree x 0
          have h_f : env' st.nextId = x := by
            dsimp only [env']
            rw [updateEnv_ne _ _ (by omega), updateEnv_self]
          rcases hside_eq with ⟨rfl, hsg⟩ | ⟨rfl, hsg⟩
          · refine ⟨⟨env', sPre ++ [[w], rest] ++ sPost, ?_, ?_, haEdg⟩⟩
            · rw [htS]
              refine segsMatch_append (segsMatch_append (segsMatch_env_agree hmPre haPre) ?_)
                (segsMatch_env_agree hmPost haPost)
              exact ⟨by simp only [TokMatches]; rw [h_f, hw], trivial, trivial⟩
            · rw [List.flatten_append, List.flatten_append]
              simpa [hsg, List.append_assoc] using hruns_eq
          · refine ⟨⟨env', sPre ++ [rest, [w]] ++ sPost, ?_, ?_, haEdg⟩⟩
            · rw [htS]
              refine segsMatch_append (segsMatch_append (segsMatch_env_agree hmPre haPre) ?_)
                (segsMatch_env_agree hmPost haPost)
              exact ⟨trivial, by simp only [TokMatches]; rw [h_f, hw], trivial⟩
            · rw [List.flatten_append, List.flatten_append]
              simpa [hsg, List.append_assoc] using hruns_eq
        | cons y ys =>
          right; left
          have hlen2 : 2 ≤ (x :: y :: ys).length := by simp
          have hw_decomp : ∃ mid q, x :: y :: ys = x :: mid ++ [q] := by
            rcases list_eq_append_two hlen2 with ⟨p, z, q, hp⟩
            cases p with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hp
              rcases hp with ⟨_, rfl, rfl⟩
              exact ⟨[], y, rfl⟩
            | cons a as =>
              simp only [List.cons_append, List.cons.injEq] at hp
              exact ⟨as ++ [z], q, by rw [hp.2]; simp [List.append_assoc]⟩
          rcases hw_decomp with ⟨mid, q, hw_eq⟩
          let env' := updateEnv (updateEnv r.env st.nextId x) (st.nextId + 1) q
          have ⟨haPre, haPost, haEdg⟩ := hagree x q
          have h_f : env' st.nextId = x := by
            dsimp only [env']
            rw [updateEnv_ne _ _ (by omega), updateEnv_self]
          have h_p : env' (st.nextId + 1) = q := by dsimp only [env']; rw [updateEnv_self]
          rcases hside_eq with ⟨rfl, hsg⟩ | ⟨rfl, hsg⟩
          · refine ⟨⟨env', sPre ++ [[w], rest] ++ sPost, ?_, ?_, haEdg⟩⟩
            · rw [htB]
              refine segsMatch_append (segsMatch_append (segsMatch_env_agree hmPre haPre) ?_)
                (segsMatch_env_agree hmPost haPost)
              exact ⟨⟨mid, by show [w] = [env' st.nextId :: mid ++ [env' (st.nextId + 1)]]; rw [hw, hw_eq, h_f, h_p]⟩, trivial, trivial⟩
            · rw [List.flatten_append, List.flatten_append]
              simpa [hsg, List.append_assoc] using hruns_eq
          · refine ⟨⟨env', sPre ++ [rest, [w]] ++ sPost, ?_, ?_, haEdg⟩⟩
            · rw [htB]
              refine segsMatch_append (segsMatch_append (segsMatch_env_agree hmPre haPre) ?_)
                (segsMatch_env_agree hmPost haPost)
              exact ⟨trivial, ⟨mid, by show [w] = [env' st.nextId :: mid ++ [env' (st.nextId + 1)]]; rw [hw, hw_eq, h_f, h_p]⟩, trivial⟩
            · rw [List.flatten_append, List.flatten_append]
              simpa [hsg, List.append_assoc] using hruns_eq

/-! ### Soundness of `observe` (`expandEndpoint`) -/

/-- Locate any element `w ∈ ss.flatten.flatten` at a specific `(tok, seg)` position. -/
theorem locate_elem_in_segs {env : Nat → Nat} {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss) {w : Nat} (hw : w ∈ ss.flatten.flatten) :
    ∃ preT t postT preS s postS,
      ts = preT ++ t :: postT ∧
      ss = preS ++ s :: postS ∧
      SegsMatch env preT preS ∧ TokMatches env t s ∧ SegsMatch env postT postS ∧
      w ∈ s.flatten := by
  induction ts generalizing ss with
  | nil =>
    cases ss with
    | nil => simp at hw
    | cons _ _ => exact False.elim hmatch
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      simp only [List.flatten_cons, List.flatten_append, List.mem_append] at hw
      rcases hw with hws | hwr
      · exact ⟨[], t, rest, [], s, srest, rfl, rfl, trivial, hmatch.1, hmatch.2, hws⟩
      · rcases ih hmatch.2 hwr with ⟨pT, t', qT, pS, s', qS, rfl, rfl, hm1, hm2, hm3, hwin⟩
        exact ⟨t :: pT, t', qT, s :: pS, s', qS, rfl, rfl, ⟨hmatch.1, hm1⟩, hm2, hm3, hwin⟩

/-- Locate a tracked token containing `ep` in `(ts, ss)`. -/
theorem locate_id_in_segs {env : Nat → Nat} {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss) {ep : Nat} (hep : ep ∈ tokenIds ts) :
    ∃ preT t postT preS s postS,
      ts = preT ++ t :: postT ∧
      ss = preS ++ s :: postS ∧
      SegsMatch env preT preS ∧ TokMatches env t s ∧ SegsMatch env postT postS ∧
      tokContains t ep = true := by
  induction ts generalizing ss with
  | nil => cases hep
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      cases ht : tokContains t ep
      · have hep' : ep ∈ tokenIds rest := by
          cases t with
          | gap => exact hep
          | sing a =>
            simp only [tokenIds, List.mem_cons] at hep
            rcases hep with rfl | hm
            · simp [tokContains] at ht
            · exact hm
          | blk l r =>
            simp only [tokenIds, List.mem_cons] at hep
            rcases hep with rfl | rfl | hm
            · simp [tokContains] at ht
            · simp [tokContains] at ht
            · exact hm
        rcases ih hmatch.2 hep' with ⟨pT, t', qT, pS, s', qS, rfl, rfl, hm1, hm2, hm3, htc⟩
        exact ⟨t :: pT, t', qT, s :: pS, s', qS, rfl, rfl, ⟨hmatch.1, hm1⟩, hm2, hm3, htc⟩
      · exact ⟨[], t, rest, [], s, srest, rfl, rfl, trivial, hmatch.1, hmatch.2, ht⟩

/-- Helper: every gap position `(preT, postT)` in `st.tokens = preT ++ .gap :: postT`
    produces all 3 fresh-run states in `expandGapsAux st ep [] st.tokens`. -/
theorem mem_expandGapsAux {st : SymState} {ep : Nat} (revPre rest : List SymTok)
    {midPre post : List SymTok} (hsplit : rest = midPre ++ .gap :: post) :
    let pre := revPre.reverse ++ midPre
    let f := st.nextId
    let p := st.nextId + 1
    let e := normEdge ep f :: st.edges
    let nId := st.nextId + 2
    { tokens := pre ++ (.gap :: .sing f :: .gap :: post), edges := e, cycle := false, nextId := nId } ∈ expandGapsAux st ep revPre rest ∧
    { tokens := pre ++ (.gap :: .blk f p :: .gap :: post), edges := e, cycle := false, nextId := nId } ∈ expandGapsAux st ep revPre rest ∧
    { tokens := pre ++ (.gap :: .blk p f :: .gap :: post), edges := e, cycle := false, nextId := nId } ∈ expandGapsAux st ep revPre rest := by
  induction midPre generalizing revPre rest with
  | nil =>
    subst hsplit
    simp [expandGapsAux]
  | cons t tl ih =>
    subst hsplit
    have hrec := ih (t :: revPre) (tl ++ .gap :: post) rfl
    have heq : (t :: revPre).reverse ++ tl = revPre.reverse ++ (t :: tl) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [heq] at hrec
    cases t with
    | gap =>
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrec.1)),
             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrec.2.1)),
             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrec.2.2))⟩
    | sing a => simpa [expandGapsAux] using hrec
    | blk l r => simpa [expandGapsAux] using hrec

theorem expandReconnectAux_subset_tail (st : SymState) (ep epCap x : Nat) (rest : List Nat) :
    ∀ s ∈ expandReconnectAux st ep epCap rest, s ∈ expandReconnectAux st ep epCap (x :: rest) := by
  intro s hs
  simp only [expandReconnectAux]
  split
  · exact hs
  · split
    · split
      · split
        · exact List.mem_cons_of_mem _ hs
        · exact hs
      · exact List.mem_cons_of_mem _ hs
    · exact List.mem_cons_of_mem _ hs

/-- Helper: if `other ∈ ids` passes the reconnection checks, the matching child state is in `expandReconnectAux`. -/
theorem mem_expandReconnectAux {st : SymState} {ep other : Nat} {ids : List Nat}
    (hmem : other ∈ ids)
    (hne : other ≠ ep)
    (hcap : 0 < capOf st other)
    (hnsame : sameToken st.tokens ep other = false)
    (hnoedge : hasEdge st.edges ep other = false) :
    let newEdges := normEdge ep other :: st.edges
    let epCap := capOf st ep
    let oCap := capOf st other
    if Nat.beq epCap 1 && Nat.beq oCap 1 then
      let comp := reachComp st.tokens newEdges ep
      if compIsClosed st.tokens newEdges comp then
        compCoversAll st.tokens comp = true →
          { tokens := stripGaps st.tokens, edges := newEdges, cycle := true, nextId := st.nextId } ∈
            expandReconnectAux st ep epCap ids
      else
        { tokens := st.tokens, edges := newEdges, cycle := false, nextId := st.nextId } ∈
          expandReconnectAux st ep epCap ids
    else
      { tokens := st.tokens, edges := newEdges, cycle := false, nextId := st.nextId } ∈
        expandReconnectAux st ep epCap ids := by
  dsimp only
  induction ids with
  | nil => cases hmem
  | cons x rest ih =>
    cases hmem with
    | head =>
      simp only [expandReconnectAux]
      have h1 : Nat.beq other ep = false := (natBeq_false_iff other ep).mpr hne
      have h2 : Nat.beq (capOf st other) 0 = false := (natBeq_false_iff ..).mpr (by omega)
      simp only [h1, h2, hnsame, hnoedge, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · intro hcov; simp [hcov]
        · simp
      · simp
    | tail _ hm =>
      have hrec := ih hm
      have hsub := expandReconnectAux_subset_tail st ep (capOf st ep) x rest
      by_cases h1 : (Nat.beq (capOf st ep) 1 && Nat.beq (capOf st other) 1) = true
      · simp only [h1, ↓reduceIte] at hrec ⊢
        by_cases h2 : compIsClosed st.tokens (normEdge ep other :: st.edges)
            (reachComp st.tokens (normEdge ep other :: st.edges) ep) = true
        · simp only [h2, ↓reduceIte] at hrec ⊢
          intro hcov; exact hsub _ (hrec hcov)
        · simp only [h2] at hrec ⊢
          exact hsub _ hrec
      · simp only [h1] at hrec ⊢
        exact hsub _ hrec

/-- Every block of a `Realization` of a `WFState` (`≥ 2` tracked runs) has length `< n`. -/
theorem tracked_run_length_lt_n {n : Nat} {pi : List Nat} {st : SymState}
    (hperm : IsPerm n pi) (hwf : WFState st) (r : Realization n pi st)
    {preT postT : List SymTok} {t : SymTok}
    {preS postS : List (List (List Nat))} {s : List (List Nat)}
    (htoks : st.tokens = preT ++ t :: postT)
    (hsegs : r.segs = preS ++ s :: postS)
    (hmPre : SegsMatch r.env preT preS)
    (hmPost : SegsMatch r.env postT postS) :
    s.flatten.length < n := by
  have htr := hwf.ntracked
  rw [htoks, numTracked_append] at htr
  have ht_le : numTracked [t] ≤ 1 := by cases t <;> simp [numTracked]
  have hother : 1 ≤ numTracked preT + numTracked postT := by
    cases t <;> simp [numTracked] at htr <;> omega
  have hnonempty_tracked : ∀ (ts : List SymTok) (ss : List (List (List Nat))),
      SegsMatch r.env ts ss → 1 ≤ numTracked ts → 1 ≤ ss.flatten.flatten.length := by
    intro ts ss hm hnt
    induction ts generalizing ss with
    | nil => simp [numTracked] at hnt
    | cons x xs ih =>
      cases ss with
      | nil => exact False.elim hm
      | cons y ys =>
        cases x with
        | gap =>
          simp only [List.flatten_cons, List.flatten_append, List.length_append]
          have := ih ys hm.2 hnt; omega
        | sing a =>
          simp only [SegsMatch, TokMatches] at hm
          rcases hm with ⟨rfl, _⟩
          simp
        | blk l r' =>
          rcases hm with ⟨⟨mid, rfl⟩, _⟩
          simp
  have hlen_pi : pi.length = n := isPerm_length hperm
  have hlen_sum : preS.flatten.flatten.length + s.flatten.length + postS.flatten.flatten.length = n := by
    have h := r.hruns
    rw [hsegs] at h
    have hflat : (preS ++ s :: postS).flatten.flatten = pi := by
      rw [h, maximalRuns_flatten]
    rw [← hlen_pi, ← hflat]
    simp [List.flatten_append, List.flatten_cons, List.length_append, Nat.add_assoc]
  by_cases h1 : 1 ≤ numTracked preT
  · have := hnonempty_tracked preT preS hmPre h1; omega
  · have h2 : 1 ≤ numTracked postT := by omega
    have := hnonempty_tracked postT postS hmPost h2; omega

/-- **Soundness of `observe(ep)`**: if `st` is realized and `ep` is free (`capOf st ep > 0`),
    then at least one child in `expandEndpoint st ep` is realized! -/
theorem observe_sound {n : Nat} {pi : List Nat} {st : SymState} {ep : Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (hwf : WFState st)
    (hcap : 0 < capOf st ep) (hreal : Realizes n pi st) :
    ∃ st' ∈ expandEndpoint st ep, Realizes n pi st' := by
  rcases hreal with ⟨r⟩
  have hep_in : ep ∈ tokenIds st.tokens := by
    by_cases hm : ep ∈ tokenIds st.tokens
    · exact hm
    · exfalso
      have h0 := initCap_eq_zero_of_not_mem hm
      unfold capOf at hcap; omega
  have hnd_pi : r.segs.flatten.flatten.Nodup := by
    rw [r.hruns, maximalRuns_flatten]; exact isPerm_nodup hperm
  have hlt_edges : ∀ e ∈ st.edges, e.1 < e.2 := fun e he => (hwf.edges_ok e he).1
  have hedge_adj_norm : ∀ u v, normEdge u v ∈ st.edges → cycAdj n (r.env u) (r.env v) := by
    intro u v hm
    have hc := r.hedges _ hm
    rw [normEdge_eq] at hc
    split at hc
    · exact hc
    · exact cycAdj_symm hc
  have hedge_in_norm : ∀ u v, normEdge u v ∈ st.edges → v ∈ tokenIds st.tokens := by
    intro u v hm
    have hok := hwf.edges_ok _ hm
    rw [normEdge_eq] at hok
    split at hok
    · exact hok.2.2.1
    · exact hok.2.1
  -- Step 1: Locate `ownTok` containing `ep`!
  rcases locate_id_in_segs r.hmatch hep_in with
    ⟨preT, ownTok, postT, preS, ownSeg, postS, htoks, hsegs, hmPre, hmOwn, hmPost, htcOwn⟩
  -- Step 2: Find a cyclic neighbor `w < n` of `r.env ep` with `w ∉ ownSeg.flatten` and
  -- `∀ v, normEdge ep v ∈ st.edges → r.env v ≠ w`!
  have hex_w : ∃ w, w < n ∧ cycAdj n (r.env ep) w ∧ w ∉ ownSeg.flatten ∧
      (∀ v, normEdge ep v ∈ st.edges → r.env v ≠ w) := by
    have hep_lt : r.env ep < n := realization_env_lt hperm r hep_in
    cases ownTok with
    | gap => simp [tokContains] at htcOwn
    | sing a =>
      simp only [tokContains, natBeq_true_iff] at htcOwn
      subst htcOwn
      simp only [TokMatches] at hmOwn
      subst hmOwn
      have ha_cap : initCap st.tokens a = 2 :=
        initCap_of_sing hwf.ids_nd (by rw [htoks]; simp)
      have hdeg_le1 : edgeDeg st.edges a ≤ 1 := by
        unfold capOf at hcap; omega
      let w1 := cycNext n (r.env a)
      let w2 := cycPrev n (r.env a)
      have hw1_ne_w2 : w1 ≠ w2 := cycNext_ne_cycPrev (by omega) hep_lt
      by_cases h1 : ∃ v, normEdge a v ∈ st.edges ∧ r.env v = w1
      · rcases h1 with ⟨v1, hmv1, hev1⟩
        refine ⟨w2, cycPrev_lt (by omega), cycAdj_cycPrev hep_lt, ?_, ?_⟩
        · simp [w2, cycPrev_ne_self (by omega) hep_lt]
        · intro v2 hmv2 hev2
          have hv1_ne_a : a ≠ v1 := by
            intro h; subst h; have := hlt_edges _ hmv1; rw [normEdge_eq] at this; simp at this
          have hv2_ne_a : a ≠ v2 := by
            intro h; subst h; have := hlt_edges _ hmv2; rw [normEdge_eq] at this; simp at this
          have hv12 : v1 ≠ v2 := fun h => hw1_ne_w2 (hev1.symm.trans ((congrArg r.env h).trans hev2))
          have hge2 := edgeDeg_ge_two_of_two_mem hwf.edges_nd hv1_ne_a hv2_ne_a hv12 hmv1 hmv2
          omega
      · refine ⟨w1, cycNext_lt (by omega), cycAdj_cycNext, ?_, ?_⟩
        · simp [w1, cycNext_ne_self (by omega) hep_lt]
        · intro v hmv hev; exact h1 ⟨v, hmv, hev⟩
    | blk l r' =>
      rcases hmOwn with ⟨mid, rfl⟩
      simp only [tokContains, Bool.or_eq_true, natBeq_true_iff] at htcOwn
      have hblk_mem : .blk l r' ∈ st.tokens := by rw [htoks]; simp
      have hcap1 : initCap st.tokens ep = 1 :=
        initCap_of_blk hwf.ids_nd hblk_mem (by rcases htcOwn with rfl | rfl <;> simp)
      have hdeg0 : edgeDeg st.edges ep = 0 := by unfold capOf at hcap; omega
      have hno_edges : ∀ v, normEdge ep v ∉ st.edges := by
        intro v hmv
        have hne : ep ≠ v := by
          intro h; subst h; have := hlt_edges _ hmv; rw [normEdge_eq] at this; simp at this
        have := edgeDeg_ge_one_of_mem hne hmv
        omega
      let run := r.env l :: mid ++ [r.env r']
      have hrun_in : run ∈ maximalRuns n pi := by
        rw [← r.hruns, hsegs]; simp [run]
      have hrun_cyc : IsCycRun n run := maximalRuns_valid hperm run hrun_in
      rcases hrun_cyc with ⟨fwd, hfwd⟩
      have hrun_lt : run.length < n := by
        have := tracked_run_length_lt_n hperm hwf r htoks hsegs hmPre hmPost
        simpa [run] using this
      have ⟨hout_h, hout_l⟩ := isStepRun_block_outside_nbs (by omega) hfwd hrun_lt
      rcases htcOwn with rfl | rfl
      · refine ⟨cycStep n (!fwd) (r.env l), cycStep_lt _ (by omega),
                cycAdj_cycStep (!fwd) hep_lt, ?_, fun v hm _ => hno_edges v hm⟩
        simpa [run] using hout_h
      · have hlast : run.getLast (isStepRun_ne_nil hfwd) = r.env r' :=
          getLast_cons_append_singleton ..
        rw [hlast] at hout_l
        refine ⟨cycStep n fwd (r.env r'), cycStep_lt _ (by omega),
                cycAdj_cycStep fwd hep_lt, ?_, fun v hm _ => hno_edges v hm⟩
        simpa [run] using hout_l
  rcases hex_w with ⟨w, hw_lt, hadj_w, hw_not_own, hw_unused⟩
  -- Step 3: Locate `w` in `r.segs`!
  have hw_in_pi : w ∈ r.segs.flatten.flatten := by
    rw [r.hruns, maximalRuns_flatten]
    exact (isPerm_mem_iff hperm w).mpr hw_lt
  rcases locate_elem_in_segs r.hmatch hw_in_pi with
    ⟨pT, targetTok, qT, pS, targetSeg, qS, htoks_t, hsegs_t, hmPT, hmT, hmQT, hw_in_t⟩
  -- Step 4: Case split on `targetTok`!
  cases targetTok with
  | gap =>
    -- Fresh run inside gap `targetSeg`!
    rcases List.mem_flatten.mp hw_in_t with ⟨run', hrun'_in, hw_in_run'⟩
    rcases List.append_of_mem hrun'_in with ⟨gPre, gPost, hgap_split⟩
    have hrun'_mr : run' ∈ maximalRuns n pi := by
      rw [← r.hruns, hsegs_t, List.flatten_append, List.flatten_cons, hgap_split]
      simp
    have hrun'_cyc : IsCycRun n run' := maximalRuns_valid hperm run' hrun'_mr
    rcases hrun'_cyc with ⟨fr', hfr'⟩
    -- `r.env ep` is NOT in `run'` (because `r.env ep ∈ ownSeg.flatten`, `w ∈ run'`, `w ∉ ownSeg.flatten`,
    -- and `r.segs` flattens to a `Nodup` list, so `run'` is disjoint from `ownSeg.flatten`!)
    have hep_not_in_run' : r.env ep ∉ run' := by
      intro hbad
      -- If `r.env ep ∈ run' ⊆ targetSeg.flatten`, then `r.env ep` is in BOTH `ownSeg` and `targetSeg`!
      -- Since `w ∈ targetSeg.flatten` and `w ∉ ownSeg.flatten`, `pT.length ≠ preT.length`,
      -- so `ownSeg` and `targetSeg` are at DIFFERENT positions in `r.segs`, contradicting `r.segs.flatten.flatten.Nodup`!
      have hne_idx : pS.length ≠ preS.length := by
        intro hlen_eq
        have heq_all : pS ++ targetSeg :: qS = preS ++ ownSeg :: postS := hsegs_t.symm.trans hsegs
        have ⟨_, htail⟩ := List.append_inj heq_all hlen_eq
        cases htail
        exact hw_not_own hw_in_t
      have hep_in_own : r.env ep ∈ ownSeg.flatten := by
        cases ownTok with
        | gap => simp [tokContains] at htcOwn
        | sing a =>
          simp only [tokContains, natBeq_true_iff] at htcOwn; subst htcOwn
          simp only [TokMatches] at hmOwn; subst hmOwn; simp
        | blk l r' =>
          rcases hmOwn with ⟨mid, rfl⟩
          simp only [tokContains, Bool.or_eq_true, natBeq_true_iff] at htcOwn
          rcases htcOwn with rfl | rfl <;> simp
      have hep_in_t : r.env ep ∈ targetSeg.flatten :=
        List.mem_flatten.mpr ⟨run', hrun'_in, hbad⟩
      -- Elementary `Nodup` contradiction for two distinct list indices containing the same element!
      have hdisj_idx : ∀ (xs : List (List (List Nat))) (a1 b1 a2 b2 : List (List (List Nat)))
          (s1 s2 : List (List Nat)),
          xs.flatten.flatten.Nodup →
          xs = a1 ++ s1 :: b1 → xs = a2 ++ s2 :: b2 → a1.length ≠ a2.length →
          ∀ z, z ∈ s1.flatten → z ∈ s2.flatten → False := by
        intro xs a1 b1 a2 b2 s1 s2 hnd_x heq1 heq2 hne_l z hz1 hz2
        by_cases hlt : a1.length < a2.length
        · have hdrop := congrArg (List.drop (a1.length + 1)) (heq1.symm.trans heq2)
          have h1 : (a1 ++ s1 :: b1).drop (a1.length + 1) = b1 := by
            rw [List.drop_append]
            have hsub : a1.length + 1 - a1.length = 1 := by omega
            have hnil : a1.drop (a1.length + 1) = [] := List.drop_of_length_le (by omega)
            rw [hnil, hsub]; rfl
          have h2 : s2 ∈ (a2 ++ s2 :: b2).drop (a1.length + 1) := by
            have hle : a1.length + 1 ≤ a2.length := by omega
            rw [List.drop_append_of_le_length hle]
            exact List.mem_append_right _ (List.mem_cons_self ..)
          rw [h1] at hdrop
          have hs2_in_b1 : s2 ∈ b1 := hdrop ▸ h2
          have hz_b1 : z ∈ b1.flatten.flatten := by
            rcases List.mem_flatten.mp hz2 with ⟨u, hu, hzu⟩
            exact List.mem_flatten.mpr ⟨u, List.mem_flatten.mpr ⟨s2, hs2_in_b1, hu⟩, hzu⟩
          rw [heq1, List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_append] at hnd_x
          have hnd_r := (List.nodup_append.mp hnd_x).2.1
          exact (List.nodup_append.mp hnd_r).2.2 z hz1 z hz_b1 rfl
        · have hlt2 : a2.length < a1.length := by omega
          have hdrop := congrArg (List.drop (a2.length + 1)) (heq2.symm.trans heq1)
          have h1 : (a2 ++ s2 :: b2).drop (a2.length + 1) = b2 := by
            rw [List.drop_append]
            have hsub : a2.length + 1 - a2.length = 1 := by omega
            have hnil : a2.drop (a2.length + 1) = [] := List.drop_of_length_le (by omega)
            rw [hnil, hsub]; rfl
          have h2 : s1 ∈ (a1 ++ s1 :: b1).drop (a2.length + 1) := by
            have hle : a2.length + 1 ≤ a1.length := by omega
            rw [List.drop_append_of_le_length hle]
            exact List.mem_append_right _ (List.mem_cons_self ..)
          rw [h1] at hdrop
          have hs1_in_b2 : s1 ∈ b2 := hdrop ▸ h2
          have hz_b2 : z ∈ b2.flatten.flatten := by
            rcases List.mem_flatten.mp hz1 with ⟨u, hu, hzu⟩
            exact List.mem_flatten.mpr ⟨u, List.mem_flatten.mpr ⟨s1, hs1_in_b2, hu⟩, hzu⟩
          rw [heq2, List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_append] at hnd_x
          have hnd_r := (List.nodup_append.mp hnd_x).2.1
          exact (List.nodup_append.mp hnd_r).2.2 z hz2 z hz_b2 rfl
      exact hdisj_idx r.segs pS qS preS postS targetSeg ownSeg hnd_pi hsegs_t hsegs hne_idx
        (r.env ep) hep_in_t hep_in_own
    have hwend := isStepRun_outside_nb_endpoint hfr' hw_in_run'
      (realization_env_lt hperm r hep_in) hep_not_in_run' (cycAdj_symm hadj_w)
    have hgap_mem := mem_expandGapsAux (st := st) (ep := ep) [] st.tokens htoks_t
    simp only [List.reverse_nil, List.nil_append] at hgap_mem
    -- Helper: updating `r.env` at `st.nextId` and `st.nextId + 1` preserves all old tokens & edges!
    have hupd_ok : ∀ (v1 v2 : Nat),
        SegsMatch (updateEnv (updateEnv r.env st.nextId v1) (st.nextId + 1) v2) pT pS ∧
        SegsMatch (updateEnv (updateEnv r.env st.nextId v1) (st.nextId + 1) v2) qT qS ∧
        (∀ e ∈ st.edges, cycAdj n
          (updateEnv (updateEnv r.env st.nextId v1) (st.nextId + 1) v2 e.1)
          (updateEnv (updateEnv r.env st.nextId v1) (st.nextId + 1) v2 e.2)) ∧
        updateEnv (updateEnv r.env st.nextId v1) (st.nextId + 1) v2 ep = r.env ep ∧
        updateEnv (updateEnv r.env st.nextId v1) (st.nextId + 1) v2 st.nextId = v1 ∧
        updateEnv (updateEnv r.env st.nextId v1) (st.nextId + 1) v2 (st.nextId + 1) = v2 := by
      intro v1 v2
      have hids_eq : tokenIds st.tokens = tokenIds pT ++ tokenIds qT := by
        rw [htoks_t, tokenIds_append]; rfl
      have hlt_ep := hwf.ids_lt ep hep_in
      refine ⟨segsMatch_env_agree hmPT ?_, segsMatch_env_agree hmQT ?_, ?_, ?_, ?_, ?_⟩
      · intro id hid
        have hlt := hwf.ids_lt id (by rw [hids_eq]; exact List.mem_append_left _ hid)
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      · intro id hid
        have hlt := hwf.ids_lt id (by rw [hids_eq]; exact List.mem_append_right _ hid)
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      · intro e he
        have hok := hwf.edges_ok e he
        have hlt1 := hwf.ids_lt e.1 hok.2.1
        have hlt2 := hwf.ids_lt e.2 hok.2.2.1
        rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega),
            updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
        exact r.hedges e he
      · rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega)]
      · rw [updateEnv_ne _ _ (by omega), updateEnv_self]
      · rw [updateEnv_self]
    have hruns_gap : (pS ++ (gPre :: [run'] :: gPost :: qS)).flatten = maximalRuns n pi := by
      have h := r.hruns
      rw [hsegs_t, List.flatten_append, List.flatten_cons, hgap_split] at h
      simpa [List.flatten_append, List.flatten_cons, List.append_assoc] using h
    have hedge_new : ∀ (env' : Nat → Nat),
        env' ep = r.env ep → env' st.nextId = w →
        (∀ e ∈ st.edges, cycAdj n (env' e.1) (env' e.2)) →
        ∀ e ∈ normEdge ep st.nextId :: st.edges, cycAdj n (env' e.1) (env' e.2) := by
      intro env' hep' hf' hold e he
      cases he with
      | head =>
        rw [normEdge_eq]
        have hlt : ep < st.nextId := hwf.ids_lt ep hep_in
        simp only [hlt, ↓reduceIte, hep', hf']
        exact hadj_w
      | tail _ hm => exact hold e hm
    -- Split `run'` by length (1 vs ≥ 2)!
    cases hrun'_eq : run' with
    | nil => exact False.elim (isStepRun_ne_nil hfr' hrun'_eq)
    | cons x1 tl1 =>
      cases tl1 with
      | nil =>
        have hx1 : x1 = w := by simp [hrun'_eq] at hw_in_run'; exact hw_in_run'.symm
        let env' := updateEnv (updateEnv r.env st.nextId w) (st.nextId + 1) 0
        have ⟨hm1, hm2, hed, hep', hf', _⟩ := hupd_ok w 0
        refine ⟨_, List.mem_append_right _ hgap_mem.1,
          ⟨⟨env', pS ++ (gPre :: [run'] :: gPost :: qS), ?_, hruns_gap, hedge_new env' hep' hf' hed⟩⟩⟩
        exact segsMatch_append hm1 ⟨trivial, by
          show [run'] = [[env' st.nextId]]
          dsimp only [env']
          rw [hf', hrun'_eq, hx1], trivial, hm2⟩
      | cons x2 tl2 =>
        have hlen2 : 2 ≤ (x1 :: x2 :: tl2).length := by simp
        have hdecomp : ∃ mid q, x1 :: x2 :: tl2 = x1 :: mid ++ [q] := by
          rcases list_eq_append_two hlen2 with ⟨p, z, q, hp⟩
          cases p with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hp
            rcases hp with ⟨_, rfl, rfl⟩
            exact ⟨[], x2, rfl⟩
          | cons a as =>
            simp only [List.cons_append, List.cons.injEq] at hp
            exact ⟨as ++ [z], q, by rw [hp.2]; simp [List.append_assoc]⟩
        rcases hdecomp with ⟨mid, q, hbl_eq⟩
        rcases hwend with hwh | hwl
        · have hx1 : w = x1 := by simpa [hrun'_eq] using hwh
          let env' := updateEnv (updateEnv r.env st.nextId w) (st.nextId + 1) q
          have ⟨hm1, hm2, hed, hep', hf', hp'⟩ := hupd_ok w q
          refine ⟨_, List.mem_append_right _ hgap_mem.2.1,
            ⟨⟨env', pS ++ (gPre :: [run'] :: gPost :: qS), ?_, hruns_gap, hedge_new env' hep' hf' hed⟩⟩⟩
          refine segsMatch_append hm1 ⟨trivial, ⟨mid, ?_⟩, trivial, hm2⟩
          show [run'] = [env' st.nextId :: mid ++ [env' (st.nextId + 1)]]
          dsimp only [env']
          rw [hrun'_eq, hbl_eq, hf', hp', hx1]
        · have hq : w = q := by
            have h1 : run'.getLast (isStepRun_ne_nil hfr') = q := by
              have hopt := congrArg List.getLast? (hrun'_eq.trans hbl_eq)
              have hl1 : run'.getLast? = some (run'.getLast (isStepRun_ne_nil hfr')) :=
                List.getLast?_eq_some_getLast (isStepRun_ne_nil hfr')
              have hl2 : (x1 :: mid ++ [q]).getLast? = some q := by
                have h : ((x1 :: mid) ++ [q]).getLast? = some q := by
                  rw [List.getLast?_eq_some_getLast (by simp), getLast_append_singleton]
                exact h
              rw [hl1, hl2] at hopt
              exact Option.some.inj hopt
            exact hwl.trans h1
          let env' := updateEnv (updateEnv r.env st.nextId w) (st.nextId + 1) x1
          have ⟨hm1, hm2, hed, hep', hf', hp'⟩ := hupd_ok w x1
          refine ⟨_, List.mem_append_right _ hgap_mem.2.2,
            ⟨⟨env', pS ++ (gPre :: [run'] :: gPost :: qS), ?_, hruns_gap, hedge_new env' hep' hf' hed⟩⟩⟩
          refine segsMatch_append hm1 ⟨trivial, ⟨mid, ?_⟩, trivial, hm2⟩
          show [run'] = [env' (st.nextId + 1) :: mid ++ [env' st.nextId]]
          dsimp only [env']
          rw [hrun'_eq, hbl_eq, hf', hp', hq]
  | sing other =>
    -- Reconnection to tracked singleton `other`!
    simp only [TokMatches] at hmT
    subst hmT
    have hw_eq : w = r.env other := by simpa using hw_in_t
    subst hw_eq
    have hother_in : other ∈ tokenIds st.tokens := by rw [htoks_t, tokenIds_append]; simp [tokenIds]
    have hne : other ≠ ep := by
      intro h; subst h; exact cycAdj_ne (by omega) (realization_env_lt hperm r hother_in)
        (realization_env_lt hperm r hother_in) hadj_w rfl
    have hnoedge : hasEdge st.edges ep other = false := by
      cases he : hasEdge st.edges ep other
      · rfl
      · exact False.elim (hw_unused other ((hasEdge_eq_true_iff ..).mp he) rfl)
    have hnsame : sameToken st.tokens ep other = false := by
      cases hs : sameToken st.tokens ep other
      · rfl
      · exfalso
        rcases (sameToken_eq_true_iff ..).mp hs with ⟨t, ht, htep, hto⟩
        -- `t` contains `other`, and `.sing other ∈ st.tokens` with `Nodup` tokenIds forces `t = .sing other`!
        have huniq_s : ∀ (ts : List SymTok), (tokenIds ts).Nodup → .sing other ∈ ts →
            ∀ t' ∈ ts, tokContains t' other = true → t' = .sing other := by
          intro ts hnd_ts hm_ts t' ht' hto'
          induction ts with
          | nil => cases hm_ts
          | cons hd tl iht =>
            cases hd with
            | gap =>
              cases hm_ts with
              | tail _ hm' =>
                cases ht' with
                | head => simp [tokContains] at hto'
                | tail _ ht'' => exact iht hnd_ts hm' ht''
            | sing b =>
              simp only [tokenIds, List.nodup_cons] at hnd_ts
              cases hm_ts with
              | head =>
                cases ht' with
                | head => rfl
                | tail _ ht'' =>
                  exact False.elim (hnd_ts.1 ((mem_tokenIds_iff tl other).mpr ⟨t', ht'', hto'⟩))
              | tail _ hm' =>
                cases ht' with
                | head =>
                  simp only [tokContains, natBeq_true_iff] at hto'; subst hto'
                  exact False.elim (hnd_ts.1 ((mem_tokenIds_iff tl b).mpr ⟨.sing b, hm', by simp [tokContains]⟩))
                | tail _ ht'' => exact iht hnd_ts.2 hm' ht''
            | blk la ra =>
              simp only [tokenIds, List.nodup_cons] at hnd_ts
              cases hm_ts with
              | tail _ hm' =>
                cases ht' with
                | head =>
                  simp only [tokContains, Bool.or_eq_true, natBeq_true_iff] at hto'
                  have ho_in := (mem_tokenIds_iff tl other).mpr ⟨.sing other, hm', by simp [tokContains]⟩
                  rcases hto' with rfl | rfl
                  · exact False.elim (hnd_ts.1 (List.mem_cons_of_mem ra ho_in))
                  · exact False.elim (hnd_ts.2.1 ho_in)
                | tail _ ht'' => exact iht hnd_ts.2.2 hm' ht''
        rw [huniq_s st.tokens hwf.ids_nd (by rw [htoks_t]; simp) t ht hto] at htep
        simp only [tokContains, natBeq_true_iff] at htep
        exact hne htep
    have hcap_other : 0 < capOf st other := by
      have hic : initCap st.tokens other = 2 := initCap_of_sing hwf.ids_nd (by rw [htoks_t]; simp)
      unfold capOf; rw [hic]
      by_cases hlt2 : edgeDeg st.edges other < 2
      · omega
      · exfalso
        rcases exists_two_neighbors_of_edgeDeg_ge_two (ep := other) hwf.edges_nd hlt_edges (by omega) with
          ⟨z1, z2, hz12, _, _, hm1, hm2⟩
        have hz1_in := hedge_in_norm other z1 hm1
        have hz2_in := hedge_in_norm other z2 hm2
        have hne_z := realization_env_inj hperm r hz1_in hz2_in hz12
        have ho_lt := realization_env_lt hperm r hother_in
        have hadj1 := (cycAdj_iff ho_lt (realization_env_lt hperm r hz1_in)).mp (hedge_adj_norm other z1 hm1)
        have hadj2 := (cycAdj_iff ho_lt (realization_env_lt hperm r hz2_in)).mp (hedge_adj_norm other z2 hm2)
        have hadj_ep := (cycAdj_iff ho_lt (realization_env_lt hperm r hep_in)).mp (cycAdj_symm hadj_w)
        have hmatch_z : r.env ep = r.env z1 ∨ r.env ep = r.env z2 := by
          rcases hadj1 with h1 | h1 <;> rcases hadj2 with h2 | h2
          · exact False.elim (hne_z (h1.trans h2.symm))
          · rcases hadj_ep with he | he
            · exact Or.inl (he.trans h1.symm)
            · exact Or.inr (he.trans h2.symm)
          · rcases hadj_ep with he | he
            · exact Or.inr (he.trans h2.symm)
            · exact Or.inl (he.trans h1.symm)
          · exact False.elim (hne_z (h1.trans h2.symm))
        rcases hmatch_z with he1 | he2
        · have heq : ep = z1 := by
            by_cases h : ep = z1
            · exact h
            · exact False.elim (realization_env_inj hperm r hep_in hz1_in h he1)
          subst heq
          have hnorm : normEdge ep other = normEdge other ep := by
            rw [normEdge_eq, normEdge_eq]; split <;> split <;> first | rfl | omega
          exact hw_unused other (hnorm ▸ hm1) rfl
        · have heq : ep = z2 := by
            by_cases h : ep = z2
            · exact h
            · exact False.elim (realization_env_inj hperm r hep_in hz2_in h he2)
          subst heq
          have hnorm : normEdge ep other = normEdge other ep := by
            rw [normEdge_eq, normEdge_eq]; split <;> split <;> first | rfl | omega
          exact hw_unused other (hnorm ▸ hm2) rfl
    -- Now check the reconnection outcome!
    let newEdges := normEdge ep other :: st.edges
    have hwf_new : WFState { tokens := st.tokens, edges := newEdges, cycle := false, nextId := st.nextId } := by
      have hw := wf_add_edge hwf hep_in hother_in (Ne.symm hne) hnsame hnoedge hcap hcap_other
      exact ⟨hw.ntracked, hw.ids_lt, hw.ids_nd, hw.edges_nd, hw.edges_ok, hw.deg_le⟩
    have hreal_new : Realizes n pi { tokens := st.tokens, edges := newEdges, cycle := false, nextId := st.nextId } := by
      refine ⟨⟨r.env, r.segs, r.hmatch, r.hruns, ?_⟩⟩
      intro e he
      cases he with
      | head =>
        rw [normEdge_eq]
        split
        · exact hadj_w
        · exact cycAdj_symm hadj_w
      | tail _ hm => exact r.hedges e hm
    have hrec := mem_expandReconnectAux (st := st) (ep := ep) (other := other) (ids := tokenIds st.tokens)
      hother_in hne hcap_other hnsame hnoedge
    dsimp only at hrec
    split at hrec
    · split at hrec
      · rename_i hcl
        have ⟨hcov, hreal_strip⟩ := closed_reachComp_implies_spanning hn hperm hwf_new hreal_new hep_in hcl
        exact ⟨_, List.mem_append_left _ (hrec hcov), hreal_strip⟩
      · exact ⟨_, List.mem_append_left _ hrec, hreal_new⟩
    · exact ⟨_, List.mem_append_left _ hrec, hreal_new⟩
  | blk l' r'' =>
    -- Reconnection to tracked block `(l', r'')`!
    rcases hmT with ⟨midT, rfl⟩
    let runT := r.env l' :: midT ++ [r.env r'']
    have hrunT_in : runT ∈ maximalRuns n pi := by
      rw [← r.hruns, hsegs_t]; simp [runT]
    have hrunT_cyc : IsCycRun n runT := maximalRuns_valid hperm runT hrunT_in
    rcases hrunT_cyc with ⟨fT, hfT⟩
    -- `r.env ep ∉ runT` (same distinct-position `Nodup` argument since `w ∈ runT` and `w ∉ ownSeg.flatten`!)
    have hep_not_in_runT : r.env ep ∉ runT := by
      intro hbad
      have hne_idx : pS.length ≠ preS.length := by
        intro hlen_eq
        have heq_all : pS ++ [runT] :: qS = preS ++ ownSeg :: postS := hsegs_t.symm.trans hsegs
        have ⟨_, htail⟩ := List.append_inj heq_all hlen_eq
        cases htail
        exact hw_not_own hw_in_t
      have hep_in_own : r.env ep ∈ ownSeg.flatten := by
        cases ownTok with
        | gap => simp [tokContains] at htcOwn
        | sing a =>
          simp only [tokContains, natBeq_true_iff] at htcOwn; subst htcOwn
          simp only [TokMatches] at hmOwn; subst hmOwn; simp
        | blk l r' =>
          rcases hmOwn with ⟨mid, rfl⟩
          simp only [tokContains, Bool.or_eq_true, natBeq_true_iff] at htcOwn
          rcases htcOwn with rfl | rfl <;> simp
      have hep_in_t : r.env ep ∈ [runT].flatten := by simpa using hbad
      by_cases hlt : pS.length < preS.length
      · have hdrop := congrArg (List.drop (pS.length + 1)) (hsegs_t.symm.trans hsegs)
        have h1 : (pS ++ [runT] :: qS).drop (pS.length + 1) = qS := by
          rw [List.drop_append]
          have hsub : pS.length + 1 - pS.length = 1 := by omega
          have hnil : pS.drop (pS.length + 1) = [] := List.drop_of_length_le (by omega)
          rw [hnil, hsub]; rfl
        have h2 : ownSeg ∈ (preS ++ ownSeg :: postS).drop (pS.length + 1) := by
          rw [List.drop_append_of_le_length (by omega)]
          exact List.mem_append_right _ (List.mem_cons_self ..)
        rw [h1] at hdrop
        have hown_in_qS : ownSeg ∈ qS := hdrop ▸ h2
        have hz_qS : r.env ep ∈ qS.flatten.flatten := by
          rcases List.mem_flatten.mp hep_in_own with ⟨u, hu, hzu⟩
          exact List.mem_flatten.mpr ⟨u, List.mem_flatten.mpr ⟨ownSeg, hown_in_qS, hu⟩, hzu⟩
        rw [hsegs_t, List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_append] at hnd_pi
        exact (List.nodup_append.mp (List.nodup_append.mp hnd_pi).2.1).2.2 _ hep_in_t _ hz_qS rfl
      · have hlt2 : preS.length < pS.length := by omega
        have hdrop := congrArg (List.drop (preS.length + 1)) (hsegs.symm.trans hsegs_t)
        have h1 : (preS ++ ownSeg :: postS).drop (preS.length + 1) = postS := by
          rw [List.drop_append]
          have hsub : preS.length + 1 - preS.length = 1 := by omega
          have hnil : preS.drop (preS.length + 1) = [] := List.drop_of_length_le (by omega)
          rw [hnil, hsub]; rfl
        have h2 : [runT] ∈ (pS ++ [runT] :: qS).drop (preS.length + 1) := by
          rw [List.drop_append_of_le_length (by omega)]
          exact List.mem_append_right _ (List.mem_cons_self ..)
        rw [h1] at hdrop
        have ht_in_postS : [runT] ∈ postS := hdrop ▸ h2
        have hz_postS : r.env ep ∈ postS.flatten.flatten := by
          rcases List.mem_flatten.mp hep_in_t with ⟨u, hu, hzu⟩
          exact List.mem_flatten.mpr ⟨u, List.mem_flatten.mpr ⟨[runT], ht_in_postS, hu⟩, hzu⟩
        rw [hsegs, List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_append] at hnd_pi
        exact (List.nodup_append.mp (List.nodup_append.mp hnd_pi).2.1).2.2 _ hep_in_own _ hz_postS rfl
    have hw_in_runT : w ∈ runT := by simpa [runT] using hw_in_t
    have hwend := isStepRun_outside_nb_endpoint hfT hw_in_runT
      (realization_env_lt hperm r hep_in) hep_not_in_runT (cycAdj_symm hadj_w)
    have hlastT : runT.getLast (isStepRun_ne_nil hfT) = r.env r'' := getLast_cons_append_singleton ..
    have hblkT_mem : .blk l' r'' ∈ st.tokens := by rw [htoks_t]; simp
    have hlenT2 : 2 ≤ runT.length := by simp [runT]
    -- Unify both endpoint cases (`other = l'` vs `other = r''`)!
    have hother_ex : ∃ other, (other = l' ∨ other = r'') ∧ w = r.env other ∧
        ∃ inside_nb, inside_nb ∈ runT ∧ cycAdj n (r.env other) inside_nb := by
      rcases hwend with hwh | hwl
      · refine ⟨l', Or.inl rfl, hwh, cycStep n fT (r.env l'),
                isStepRun_head_inside hfT hlenT2, cycAdj_cycStep fT (realization_env_lt hperm r (by rw [htoks_t, tokenIds_append]; simp [tokenIds]))⟩
      · rw [hlastT] at hwl
        refine ⟨r'', Or.inr rfl, hwl, cycStep n (!fT) (r.env r''), ?_,
                cycAdj_cycStep (!fT) (realization_env_lt hperm r (by rw [htoks_t, tokenIds_append]; simp [tokenIds]))⟩
        have := isStepRun_last_inside hfT hlenT2
        rwa [hlastT] at this
    rcases hother_ex with ⟨other, hor, rfl, inside_nb, hin_runT, hadj_in⟩
    have hother_in : other ∈ tokenIds st.tokens := by
      rw [htoks_t, tokenIds_append]; rcases hor with rfl | rfl <;> simp [tokenIds]
    have hne : other ≠ ep := fun h => by
      subst h; exact hep_not_in_runT hw_in_runT
    have hnoedge : hasEdge st.edges ep other = false := by
      cases he : hasEdge st.edges ep other
      · rfl
      · exact False.elim (hw_unused other ((hasEdge_eq_true_iff ..).mp he) rfl)
    have hnsame : sameToken st.tokens ep other = false := by
      cases hs : sameToken st.tokens ep other
      · rfl
      · exfalso
        -- If `ep` and `other` were in the same token, since `other ∈ blk l' r''` and `tokenIds.Nodup`,
        -- `ep` would be `l'` or `r''`, so `r.env ep ∈ runT`, contradicting `hep_not_in_runT`!
        rcases (sameToken_eq_true_iff ..).mp hs with ⟨t, ht, htep, hto⟩
        have huniq_b : ∀ (ts : List SymTok), (tokenIds ts).Nodup → .blk l' r'' ∈ ts →
            ∀ t' ∈ ts, tokContains t' other = true → t' = .blk l' r'' := by
          intro ts hnd_ts hm_ts t' ht' hto'
          induction ts with
          | nil => cases hm_ts
          | cons hd tl iht =>
            cases hd with
            | gap =>
              cases hm_ts with
              | tail _ hm' =>
                cases ht' with
                | head => simp [tokContains] at hto'
                | tail _ ht'' => exact iht hnd_ts hm' ht''
            | sing b =>
              simp only [tokenIds, List.nodup_cons] at hnd_ts
              cases hm_ts with
              | tail _ hm' =>
                cases ht' with
                | head =>
                  simp only [tokContains, natBeq_true_iff] at hto'; subst hto'
                  have ho_in := (mem_tokenIds_iff tl b).mpr ⟨.blk l' r'', hm', by rcases hor with rfl | rfl <;> simp [tokContains]⟩
                  exact False.elim (hnd_ts.1 ho_in)
                | tail _ ht'' => exact iht hnd_ts.2 hm' ht''
            | blk la ra =>
              simp only [tokenIds, List.nodup_cons] at hnd_ts
              cases hm_ts with
              | head =>
                cases ht' with
                | head => rfl
                | tail _ ht'' =>
                  have ho_in := (mem_tokenIds_iff tl other).mpr ⟨t', ht'', hto'⟩
                  rcases hor with rfl | rfl
                  · exact False.elim (hnd_ts.1 (List.mem_cons_of_mem r'' ho_in))
                  · exact False.elim (hnd_ts.2.1 ho_in)
              | tail _ hm' =>
                cases ht' with
                | head =>
                  simp only [tokContains, Bool.or_eq_true, natBeq_true_iff] at hto'
                  have ho_in := (mem_tokenIds_iff tl other).mpr ⟨.blk l' r'', hm', by rcases hor with rfl | rfl <;> simp [tokContains]⟩
                  rcases hto' with rfl | rfl
                  · exact False.elim (hnd_ts.1 (List.mem_cons_of_mem ra ho_in))
                  · exact False.elim (hnd_ts.2.1 ho_in)
                | tail _ ht'' => exact iht hnd_ts.2.2 hm' ht''
        rw [huniq_b st.tokens hwf.ids_nd hblkT_mem t ht hto] at htep
        simp only [tokContains, Bool.or_eq_true, natBeq_true_iff] at htep
        rcases htep with rfl | rfl
        · exact hep_not_in_runT (by simp [runT])
        · exact hep_not_in_runT (by simp [runT])
    have hcap_other : 0 < capOf st other := by
      have hic : initCap st.tokens other = 1 := initCap_of_blk hwf.ids_nd hblkT_mem hor
      unfold capOf; rw [hic]
      by_cases h0 : edgeDeg st.edges other = 0
      · omega
      · exfalso
        rcases exists_neighbor_of_edgeDeg_pos (ep := other) hlt_edges (by omega) with ⟨z, _, hmz⟩
        have hz_in := hedge_in_norm other z hmz
        have hnot_same_z : sameToken st.tokens l' z = false := by
          have hok_z := hwf.edges_ok _ hmz
          have hns_oz : sameToken st.tokens other z = false := by
            rw [normEdge_eq] at hok_z
            split at hok_z
            · exact hok_z.2.2.2
            · cases hs : sameToken st.tokens other z
              · rfl
              · exfalso
                rcases (sameToken_eq_true_iff ..).mp hs with ⟨t, ht, hto, htz⟩
                have := (sameToken_eq_true_iff ..).mpr ⟨t, ht, htz, hto⟩
                rw [hok_z.2.2.2] at this; cases this
          rcases hor with rfl | rfl
          · exact hns_oz
          · cases hs : sameToken st.tokens l' z
            · rfl
            · exfalso
              rcases (sameToken_eq_true_iff ..).mp hs with ⟨t, ht, htl, htz⟩
              have huniq_l : ∀ (ts : List SymTok), (tokenIds ts).Nodup → .blk l' other ∈ ts →
                  ∀ t' ∈ ts, tokContains t' l' = true → t' = .blk l' other := by
                intro ts hnd_ts hm_ts t' ht' htl'
                induction ts with
                | nil => cases hm_ts
                | cons hd tl iht =>
                  cases hd with
                  | gap =>
                    cases hm_ts with
                    | tail _ hm' =>
                      cases ht' with
                      | head => simp [tokContains] at htl'
                      | tail _ ht'' => exact iht hnd_ts hm' ht''
                  | sing b =>
                    simp only [tokenIds, List.nodup_cons] at hnd_ts
                    cases hm_ts with
                    | tail _ hm' =>
                      cases ht' with
                      | head =>
                        simp only [tokContains, natBeq_true_iff] at htl'; subst htl'
                        exact False.elim (hnd_ts.1 ((mem_tokenIds_iff tl b).mpr ⟨.blk b other, hm', by simp [tokContains]⟩))
                      | tail _ ht'' => exact iht hnd_ts.2 hm' ht''
                  | blk la ra =>
                    simp only [tokenIds, List.nodup_cons] at hnd_ts
                    cases hm_ts with
                    | head =>
                      cases ht' with
                      | head => rfl
                      | tail _ ht'' =>
                        exact False.elim (hnd_ts.1 (List.mem_cons_of_mem other ((mem_tokenIds_iff tl l').mpr ⟨t', ht'', htl'⟩)))
                    | tail _ hm' =>
                      cases ht' with
                      | head =>
                        simp only [tokContains, Bool.or_eq_true, natBeq_true_iff] at htl'
                        have hl_in := (mem_tokenIds_iff tl l').mpr ⟨.blk l' other, hm', by simp [tokContains]⟩
                        rcases htl' with rfl | rfl
                        · exact False.elim (hnd_ts.1 (List.mem_cons_of_mem ra hl_in))
                        · exact False.elim (hnd_ts.2.1 hl_in)
                      | tail _ ht'' => exact iht hnd_ts.2.2 hm' ht''
              rw [huniq_l st.tokens hwf.ids_nd hblkT_mem t ht htl] at htz
              have := (sameToken_eq_true_iff st.tokens other z).mpr ⟨.blk l' other, hblkT_mem, by simp [tokContains], htz⟩
              rw [hns_oz] at this; cases this
        have hz_not_in : r.env z ∉ runT :=
          other_tok_env_not_in_blk r.hmatch hwf.ids_nd hnd_pi hblkT_mem
            (by rw [r.hruns]; exact hrunT_in) hz_in hnot_same_z
        have ho_lt := realization_env_lt hperm r hother_in
        have hin_lt : inside_nb < n := isStepRun_mem_lt hfT inside_nb hin_runT
        have hadj_z := (cycAdj_iff ho_lt (realization_env_lt hperm r hz_in)).mp (hedge_adj_norm other z hmz)
        have hadj_ep := (cycAdj_iff ho_lt (realization_env_lt hperm r hep_in)).mp (cycAdj_symm hadj_w)
        have hadj_i := (cycAdj_iff ho_lt hin_lt).mp hadj_in
        have hne_zi : r.env z ≠ inside_nb := fun h => hz_not_in (h ▸ hin_runT)
        have hne_ei : r.env ep ≠ inside_nb := fun h => hep_not_in_runT (h ▸ hin_runT)
        have hze : r.env z = r.env ep := by
          rcases hadj_i with hi | hi
          · rcases hadj_z with hz | hz
            · exact False.elim (hne_zi (hz.trans hi.symm))
            · rcases hadj_ep with he | he
              · exact False.elim (hne_ei (he.trans hi.symm))
              · exact hz.trans he.symm
          · rcases hadj_z with hz | hz
            · rcases hadj_ep with he | he
              · exact hz.trans he.symm
              · exact False.elim (hne_ei (he.trans hi.symm))
            · exact False.elim (hne_zi (hz.trans hi.symm))
        have heq_z : ep = z := by
          by_cases h : ep = z
          · exact h
          · exact False.elim (realization_env_inj hperm r hep_in hz_in h hze.symm)
        subst heq_z
        have hnorm : normEdge ep other = normEdge other ep := by
          rw [normEdge_eq, normEdge_eq]; split <;> split <;> first | rfl | omega
        exact hw_unused other (hnorm ▸ hmz) rfl
    let newEdges := normEdge ep other :: st.edges
    have hwf_new : WFState { tokens := st.tokens, edges := newEdges, cycle := false, nextId := st.nextId } := by
      have hw := wf_add_edge hwf hep_in hother_in (Ne.symm hne) hnsame hnoedge hcap hcap_other
      exact ⟨hw.ntracked, hw.ids_lt, hw.ids_nd, hw.edges_nd, hw.edges_ok, hw.deg_le⟩
    have hreal_new : Realizes n pi { tokens := st.tokens, edges := newEdges, cycle := false, nextId := st.nextId } := by
      refine ⟨⟨r.env, r.segs, r.hmatch, r.hruns, ?_⟩⟩
      intro e he
      cases he with
      | head =>
        rw [normEdge_eq]
        split
        · exact hadj_w
        · exact cycAdj_symm hadj_w
      | tail _ hm => exact r.hedges e hm
    have hrec := mem_expandReconnectAux (st := st) (ep := ep) (other := other) (ids := tokenIds st.tokens)
      hother_in hne hcap_other hnsame hnoedge
    dsimp only at hrec
    split at hrec
    · split at hrec
      · rename_i hcl
        have ⟨hcov, hreal_strip⟩ := closed_reachComp_implies_spanning hn hperm hwf_new hreal_new hep_in hcl
        exact ⟨_, List.mem_append_left _ (hrec hcov), hreal_strip⟩
      · exact ⟨_, List.mem_append_left _ hrec, hreal_new⟩
    · exact ⟨_, List.mem_append_left _ hrec, hreal_new⟩

/-! ### **Master Universal Certificate Soundness Theorem (`checkTree_sound`)** -/

theorem terminal3Run_tight_sound {n : Nat} {pi : List Nat} {st : SymState}
    (hn : 4 ≤ n) (hperm : IsPerm n pi)
    (hreal : Realizes n pi st) (hterm : isTerminal3Run st = true) :
    FinishBound n pi := by
  rcases hreal with ⟨r⟩
  unfold isTerminal3Run at hterm
  simp only [Bool.and_eq_true] at hterm
  rcases hterm with ⟨_, hmatch_toks⟩
  cases htoks : st.tokens with
  | nil => rw [htoks] at hmatch_toks; simp at hmatch_toks
  | cons t0 rest0 =>
    cases t0 with
    | gap => rw [htoks] at hmatch_toks; simp at hmatch_toks
    | blk _ _ => rw [htoks] at hmatch_toks; simp at hmatch_toks
    | sing b =>
      cases rest0 with
      | nil => rw [htoks] at hmatch_toks; simp at hmatch_toks
      | cons t1 rest1 =>
        cases t1 with
        | gap => rw [htoks] at hmatch_toks; simp at hmatch_toks
        | sing _ => rw [htoks] at hmatch_toks; simp at hmatch_toks
        | blk uL uR =>
          cases rest1 with
          | nil => rw [htoks] at hmatch_toks; simp at hmatch_toks
          | cons t2 rest2 =>
            cases t2 with
            | gap => rw [htoks] at hmatch_toks; simp at hmatch_toks
            | sing _ => rw [htoks] at hmatch_toks; simp at hmatch_toks
            | blk vL vR =>
              cases rest2 with
              | cons _ _ => rw [htoks] at hmatch_toks; simp at hmatch_toks
              | nil =>
                rw [htoks] at hmatch_toks
                simp only [Bool.and_eq_true] at hmatch_toks
                rcases hmatch_toks with ⟨⟨hbu, hbv⟩, huv⟩
                rcases r with ⟨env, segs, hm, hruns, hedges⟩
                rw [htoks] at hm
                cases segs with
                | nil => exact False.elim hm
                | cons s0 s12 =>
                  cases s12 with
                  | nil => exact False.elim hm.2
                  | cons s1 s23 =>
                    cases s23 with
                    | nil => exact False.elim hm.2.2
                    | cons s2 s3 =>
                      cases s3 with
                      | cons _ _ => exact False.elim hm.2.2.2
                      | nil =>
                        rcases hm with ⟨hs0, ⟨midU, hs1⟩, ⟨midV, hs2⟩, _⟩
                        simp only [TokMatches] at hs0
                        subst hs0; subst hs1; subst hs2
                        have hmr : maximalRuns n pi =
                            [[env b], env uL :: midU ++ [env uR], env vL :: midV ++ [env vR]] := by
                          simpa using hruns.symm
                        have hedge_adj : ∀ x y, hasEdge st.edges x y = true → cycAdj n (env x) (env y) := by
                          intro x y he
                          have hm' := (hasEdge_eq_true_iff st.edges x y).mp he
                          have hc := hedges _ hm'
                          rw [normEdge_eq] at hc
                          split at hc
                          · exact hc
                          · exact cycAdj_symm hc
                        have hbu_adj : cycAdj n (env b) ((env uL :: midU ++ [env uR]).getLast (List.cons_ne_nil _ _)) := by
                          rw [getLast_cons_append_singleton]; exact hedge_adj b uR hbu
                        have hbv_adj : cycAdj n (env b) ((env vL :: midV ++ [env vR]).getLast (List.cons_ne_nil _ _)) := by
                          rw [getLast_cons_append_singleton]; exact hedge_adj b vR hbv
                        have huv_adj : cycAdj n ((env uL :: midU ++ [env uR]).head (List.cons_ne_nil _ _))
                            ((env vL :: midV ++ [env vR]).head (List.cons_ne_nil _ _)) := by
                          simpa using hedge_adj uL vL huv
                        have hu_len : 2 ≤ (env uL :: midU ++ [env uR]).length := by simp
                        have hv_len : 2 ≤ (env vL :: midV ++ [env vR]).length := by simp
                        rcases terminal_3run_case3_sort hn hperm hmr hu_len hv_len hbu_adj hbv_adj huv_adj with
                          ⟨flips, hflen, hsort⟩
                        have hphi47 : phiPerm n pi = 47 := by
                          unfold phiPerm phiRuns
                          rw [hmr]
                          have hu_ne1 : (env uL :: midU ++ [env uR]).length ≠ 1 := by omega
                          have hv_ne1 : (env vL :: midV ++ [env vR]).length ≠ 1 := by omega
                          simp only [countS, countB, List.length_singleton, ↓reduceIte, hu_ne1, hv_ne1,
                                     potential, A, B]
                        exact ⟨flips, hsort, by omega⟩

/-- **Universal Certificate Soundness Theorem**:
    For ANY permutation `pi` of size `n ≥ 4`, ANY well-formed symbolic state `st`
    realized by `pi`, and ANY certificate tree `tree` passing `checkTree st tree = true`,
    `pi` satisfies `TightEpisodeOutcome n pi`! -/
theorem checkTree_sound_wf {n : Nat} {pi : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) :
    ∀ (tree : CertTree) (st : SymState),
      WFState st → Realizes n pi st → checkTree st tree = true → TightEpisodeOutcome n pi
  | .leaf cuts, st, hwf, hreal, hchk =>
    Or.inl (leafNoWords_tight_sound hn hperm hwf hreal hchk)
  | .smartLeaf cuts words, st, hwf, hreal, hchk => by
    simp only [checkTree, Bool.and_eq_true] at hchk
    exact Or.inl (smartLeaf_tight_sound hn hperm hwf hreal hchk.1 hchk.2)
  | .impossibleAdjacent, st, _, hreal, hchk =>
    False.elim (impossibleAdjacent_sound hreal hchk)
  | .impossibleCycle, st, hwf, hreal, hchk =>
    False.elim (impossibleCycle_sound hn hperm hwf hreal hchk)
  | .terminal3Run, st, _, hreal, hchk =>
    Or.inr (terminal3Run_tight_sound hn hperm hreal hchk)
  | .observe ep children, st, hwf, hreal, hchk => by
    simp only [checkTree] at hchk
    cases hcond : (st.cycle || Nat.beq (capOf st ep) 0)
    · rw [hcond] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [Bool.or_eq_false_iff, natBeq_false_iff] at hcond
      have hcap : 0 < capOf st ep := by omega
      rcases observe_sound hn hperm hwf hcap hreal with ⟨st', hst'_in, hreal'⟩
      have rec_list : ∀ (ss : List SymState) (ts : List CertTree),
          checkTreeList ss ts = true →
          (∀ s ∈ ss, WFState s) →
          (∀ t ∈ ts, ∀ s, WFState s → Realizes n pi s → checkTree s t = true → TightEpisodeOutcome n pi) →
          ∀ s ∈ ss, Realizes n pi s → TightEpisodeOutcome n pi := by
        intro ss ts hcl hwf_s ih_t s hs hr
        induction ss generalizing ts with
        | nil => cases hs
        | cons a as iha =>
          cases ts with
          | nil => simp [checkTreeList] at hcl
          | cons b bs =>
            simp only [checkTreeList, Bool.and_eq_true] at hcl
            cases hs with
            | head => exact ih_t b (List.mem_cons_self ..) s (hwf_s s (List.mem_cons_self ..)) hr hcl.1
            | tail _ hm =>
              exact iha bs hcl.2 (fun x hx => hwf_s x (List.mem_cons_of_mem _ hx))
                (fun t ht => ih_t t (List.mem_cons_of_mem _ ht)) hm
      exact rec_list (expandEndpoint st ep) children hchk
        (expandEndpoint_wf hwf hcap)
        (fun t ht s hws hrs hct => checkTree_sound_wf hn hperm t s hws hrs hct)
        st' hst'_in hreal'
    · rw [hcond] at hchk; simp at hchk
  | .gapPeek gIdx side eT bT sT, st, hwf, hreal, hchk => by
    simp only [checkTree] at hchk
    cases hp : gapPeek st gIdx side with
    | none => rw [hp] at hchk; simp at hchk
    | some triple =>
      rcases triple with ⟨stE, stB, stS⟩
      rw [hp] at hchk
      simp only [Bool.and_eq_true] at hchk
      have ⟨hwE, hwB, hwS⟩ := gapPeek_wf hwf hp
      rcases gapPeek_sound hperm hwf hreal hp with hrE | hrB | hrS
      · exact checkTree_sound_wf hn hperm eT stE hwE hrE hchk.1.1
      · exact checkTree_sound_wf hn hperm bT stB hwB hrB hchk.1.2
      · exact checkTree_sound_wf hn hperm sT stS hwS hrS hchk.2
termination_by tree => sizeOf tree

theorem checkTree_sound {n : Nat} {pi : List Nat} {st : SymState} {tree : CertTree}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (hwf : wellFormed st = true)
    (hreal : Realizes n pi st) (hchk : checkTree st tree = true) :
    TightEpisodeOutcome n pi :=
  checkTree_sound_wf hn hperm tree st ((wellFormed_iff st).mp hwf) hreal hchk

end Pancake.Proof
