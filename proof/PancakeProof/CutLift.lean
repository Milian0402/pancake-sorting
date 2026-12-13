import PancakeProof.SymbolicRealize

/-!
Symbolic-to-concrete cut lifting (`leafCuts_sound`):
Executing a verified symbolic cut sequence `cuts` on any concrete permutation `pi`
realizing `st` lifts to concrete prefix reversals `flips` (`flips.length = cuts.length`)
whose resulting stack `pi'` admits a valid cyclic-run decomposition preserving all
opaque gaps and matching the symbolic tracked-run potential `livePhi`. Combining with
`coarsening_bridge_phi` proves `PayingStep n pi` unconditionally for arbitrary block
lengths and arbitrary gap contents.
-/

namespace Pancake.Proof

open Pancake.Standalone13_8

/-- Matching a single live symbolic object against a concrete list of valid cyclic runs,
    while remembering each opaque gap's initial `(countS, countB)` via `gSB : Nat → Nat × Nat`. -/
def LiveObjMatches (n : Nat) (env : Nat → Nat) (gSB : Nat → Nat × Nat) :
    LiveObj → List (List Nat) → Prop
  | .gap gid, seg =>
    (∀ r ∈ seg, IsCycRun n r) ∧ countSB seg = gSB gid
  | .run l r, seg =>
    ∃ run : List Nat, seg = [run] ∧
      ∃ hr : IsCycRun n run,
        run.head (isCycRun_ne_nil hr) = env l ∧
        run.getLast (isCycRun_ne_nil hr) = env r ∧
        (l = r ↔ run.length = 1)

def LiveMatch (n : Nat) (env : Nat → Nat) (gSB : Nat → Nat × Nat) :
    List LiveObj → List (List (List Nat)) → Prop
  | [], [] => True
  | o :: os, s :: ss => LiveObjMatches n env gSB o s ∧ LiveMatch n env gSB os ss
  | _, _ => False

theorem liveMatch_length {n : Nat} {env : Nat → Nat} {gSB : Nat → Nat × Nat}
    {os : List LiveObj} {ss : List (List (List Nat))} (h : LiveMatch n env gSB os ss) :
    os.length = ss.length := by
  induction os generalizing ss with
  | nil => cases ss with | nil => rfl | cons _ _ => exact False.elim h
  | cons _ _ ih => cases ss with | nil => exact False.elim h | cons _ _ => simp [ih h.2]

theorem liveMatch_append {n : Nat} {env : Nat → Nat} {gSB : Nat → Nat × Nat}
    {os1 os2 : List LiveObj} {ss1 ss2 : List (List (List Nat))}
    (h1 : LiveMatch n env gSB os1 ss1) (h2 : LiveMatch n env gSB os2 ss2) :
    LiveMatch n env gSB (os1 ++ os2) (ss1 ++ ss2) := by
  induction os1 generalizing ss1 with
  | nil => cases ss1 with | nil => exact h2 | cons _ _ => exact False.elim h1
  | cons _ _ ih => cases ss1 with | nil => exact False.elim h1 | cons _ _ => exact ⟨h1.1, ih h1.2⟩

theorem liveMatch_all_valid {n : Nat} {env : Nat → Nat} {gSB : Nat → Nat × Nat}
    {os : List LiveObj} {ss : List (List (List Nat))} (h : LiveMatch n env gSB os ss) :
    ∀ r ∈ ss.flatten, IsCycRun n r := by
  induction os generalizing ss with
  | nil => cases ss with | nil => simp | cons _ _ => exact False.elim h
  | cons o os ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s ss =>
      intro r hr
      simp only [List.flatten_cons, List.mem_append] at hr
      rcases hr with hrs | hrss
      · cases o with
        | gap gid => exact h.1.1 r hrs
        | run l r' =>
          rcases h.1 with ⟨run, rfl, hrun, _, _, _⟩
          simp only [List.mem_singleton] at hrs
          rwa [hrs]
      · exact ih h.2 r hrss

/-- Reversing a concrete segment (reversing run order and each individual run) reverses
    its flattened permutation while preserving `IsCycRun` and `countSB`. -/
def revSeg (seg : List (List Nat)) : List (List Nat) :=
  seg.reverse.map List.reverse

theorem revSeg_flatten (seg : List (List Nat)) :
    (revSeg seg).flatten = seg.flatten.reverse := by
  induction seg with
  | nil => rfl
  | cons r rest ih =>
    unfold revSeg at ih ⊢
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, ih]
    simp [List.flatten_cons, List.reverse_append]

theorem revSeg_countSB (seg : List (List Nat)) :
    countSB (revSeg seg) = countSB seg := by
  unfold countSB revSeg
  rw [countS_reverse_runs, countB_reverse_runs]

theorem revSeg_valid {n : Nat} {seg : List (List Nat)} (h : ∀ r ∈ seg, IsCycRun n r) :
    ∀ r ∈ revSeg seg, IsCycRun n r := by
  intro r hr
  unfold revSeg at hr
  rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
  exact isCycRun_reverse (h r0 (List.mem_reverse.mp hr0))

theorem revObj_matches {n : Nat} {env : Nat → Nat} {gSB : Nat → Nat × Nat}
    {o : LiveObj} {seg : List (List Nat)} (h : LiveObjMatches n env gSB o seg) :
    LiveObjMatches n env gSB (revObj o) (revSeg seg) := by
  cases o with
  | gap gid =>
    exact ⟨revSeg_valid h.1, by rw [revSeg_countSB]; exact h.2⟩
  | run l r =>
    rcases h with ⟨run, rfl, hrun, hhd, hlt, hlen⟩
    refine ⟨run.reverse, by simp [revSeg], isCycRun_reverse hrun, ?_, ?_, ?_⟩
    · simp [List.head_reverse, hlt]
    · simp [List.getLast_reverse, hhd]
    · rw [List.length_reverse]
      exact ⟨fun h => hlen.mp h.symm, fun h => (hlen.mpr h).symm⟩

theorem revTakeObj_spec (k : Nat) (acc live : List LiveObj)
    (segAcc segLive : List (List (List Nat)))
    (hacc : LiveMatch n env gSB acc segAcc)
    (hlive : LiveMatch n env gSB live segLive)
    (hkle : k ≤ live.length) :
    let (revPref, suf) := revTakeObj k acc live
    ∃ revSegPref segSuf,
      LiveMatch n env gSB revPref revSegPref ∧
      LiveMatch n env gSB suf segSuf ∧
      revSegPref.flatten.flatten = (segLive.take k).flatten.flatten.reverse ++ segAcc.flatten.flatten ∧
      segSuf.flatten.flatten = (segLive.drop k).flatten.flatten := by
  induction k generalizing acc live segAcc segLive with
  | zero =>
    refine ⟨segAcc, segLive, hacc, hlive, by simp, by simp⟩
  | succ k ih =>
    cases live with
    | nil => simp at hkle
    | cons o rest =>
      cases segLive with
      | nil => exact False.elim hlive
      | cons s srest =>
        simp only [revTakeObj]
        have hkle' : k ≤ rest.length := by simp at hkle; omega
        have hacc' : LiveMatch n env gSB (revObj o :: acc) (revSeg s :: segAcc) :=
          ⟨revObj_matches hlive.1, hacc⟩
        rcases ih (revObj o :: acc) rest (revSeg s :: segAcc) srest hacc' hlive.2 hkle' with
          ⟨rp, sf, hrp, hsf, hfl1, hfl2⟩
        refine ⟨rp, sf, hrp, hsf, ?_, ?_⟩
        · rw [hfl1]
          simp only [List.take_succ_cons, List.flatten_cons, List.flatten_append,
                     revSeg_flatten, List.reverse_append, List.append_assoc]
        · simpa using hfl2

/-- Soundness of `collapseGo`: merges adjacent `.run` objects joined by a declared edge
    without changing the flattened concrete permutation! -/
theorem collapseGo_sound {n : Nat} {env : Nat → Nat} {gSB : Nat → Nat × Nat}
    {edges : List (Nat × Nat)}
    (hedges : ∀ e ∈ edges, cycAdj n (env e.1) (env e.2))
    (revAcc seq : List LiveObj) (segAcc segSeq : List (List (List Nat)))
    (hacc : LiveMatch n env gSB revAcc segAcc)
    (hseq : LiveMatch n env gSB seq segSeq)
    (hnd : (segAcc.reverse.flatten.flatten ++ segSeq.flatten.flatten).Nodup) :
    ∃ segOut,
      LiveMatch n env gSB (collapseGo edges revAcc seq) segOut ∧
      segOut.flatten.flatten = segAcc.reverse.flatten.flatten ++ segSeq.flatten.flatten := by
  have hedge_adj : ∀ u v, hasEdge edges u v = true → cycAdj n (env u) (env v) := by
    intro u v he
    have hm := (hasEdge_eq_true_iff edges u v).mp he
    have hc := hedges _ hm
    rw [normEdge_eq] at hc
    split at hc
    · exact hc
    · exact cycAdj_symm hc
  induction seq generalizing revAcc segAcc segSeq with
  | nil =>
    cases segSeq with
    | nil =>
      refine ⟨segAcc.reverse, ?_, by simp⟩
      -- Reverse preserves `LiveMatch`!
      have hrev : ∀ (os : List LiveObj) (ss : List (List (List Nat))),
          LiveMatch n env gSB os ss → LiveMatch n env gSB os.reverse ss.reverse := by
        intro os ss hm
        induction os generalizing ss with
        | nil => cases ss with | nil => trivial | cons _ _ => exact False.elim hm
        | cons x xs ihx =>
          cases ss with
          | nil => exact False.elim hm
          | cons y ys =>
            rw [List.reverse_cons, List.reverse_cons]
            exact liveMatch_append (ihx ys hm.2) ⟨hm.1, trivial⟩
      exact hrev revAcc segAcc hacc
    | cons _ _ => exact False.elim hseq
  | cons o rest ih =>
    cases segSeq with
    | nil => exact False.elim hseq
    | cons s srest =>
      have hflat_shift : ∀ (a : List (List Nat)),
          (a :: segAcc).reverse.flatten.flatten ++ srest.flatten.flatten =
          segAcc.reverse.flatten.flatten ++ (a :: srest).flatten.flatten := by
        intro a
        simp [List.reverse_cons, List.flatten_append, List.flatten_cons, List.append_assoc]
      cases revAcc with
      | nil =>
        cases segAcc with
        | nil =>
          simp only [collapseGo]
          have hnd' : ([s].reverse.flatten.flatten ++ srest.flatten.flatten).Nodup := by
            simpa [List.flatten_cons, List.flatten_append] using hnd
          rcases ih [o] [s] srest ⟨hseq.1, trivial⟩ hseq.2 hnd' with ⟨out, hm, hfl⟩
          exact ⟨out, hm, by simpa [List.flatten_cons, List.flatten_append] using hfl⟩
        | cons _ _ => exact False.elim hacc
      | cons a1 accTail =>
        cases segAcc with
        | nil => exact False.elim hacc
        | cons sa1 segTail =>
          cases a1 with
          | gap gid1 =>
            simp only [collapseGo]
            have hnd' : ((s :: sa1 :: segTail).reverse.flatten.flatten ++ srest.flatten.flatten).Nodup := by
              rwa [hflat_shift s]
            rcases ih (o :: .gap gid1 :: accTail) (s :: sa1 :: segTail) srest
              ⟨hseq.1, hacc⟩ hseq.2 hnd' with ⟨out, hm, hfl⟩
            exact ⟨out, hm, by rw [hfl, hflat_shift s]⟩
          | run l1 r1 =>
            cases o with
            | gap gid2 =>
              simp only [collapseGo]
              have hnd' : ((s :: sa1 :: segTail).reverse.flatten.flatten ++ srest.flatten.flatten).Nodup := by
                rwa [hflat_shift s]
              rcases ih (.gap gid2 :: .run l1 r1 :: accTail) (s :: sa1 :: segTail) srest
                ⟨hseq.1, hacc⟩ hseq.2 hnd' with ⟨out, hm, hfl⟩
              exact ⟨out, hm, by rw [hfl, hflat_shift s]⟩
            | run l2 r2 =>
              simp only [collapseGo]
              cases he : hasEdge edges r1 l2
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hnd' : ((s :: sa1 :: segTail).reverse.flatten.flatten ++ srest.flatten.flatten).Nodup := by
                  rwa [hflat_shift s]
                rcases ih (.run l2 r2 :: .run l1 r1 :: accTail) (s :: sa1 :: segTail) srest
                  ⟨hseq.1, hacc⟩ hseq.2 hnd' with ⟨out, hm, hfl⟩
                exact ⟨out, hm, by rw [hfl, hflat_shift s]⟩
              · simp only [↓reduceIte]
                -- Merge `run1` and `run2` using No-Zigzag Merge Lemma!
                rcases hacc.1 with ⟨run1, rfl, hrun1, hhd1, hlt1, _⟩
                rcases hseq.1 with ⟨run2, rfl, hrun2, hhd2, hlt2, _⟩
                have hflat_merge :
                    ([run1 ++ run2] :: segTail).reverse.flatten.flatten ++ srest.flatten.flatten =
                    ([run1] :: segTail).reverse.flatten.flatten ++ ([run2] :: srest).flatten.flatten := by
                  simp [List.reverse_cons, List.flatten_append, List.flatten_cons, List.append_assoc]
                have hnd_merge : (([run1 ++ run2] :: segTail).reverse.flatten.flatten ++ srest.flatten.flatten).Nodup := by
                  rwa [hflat_merge]
                have hnd12 : (run1 ++ run2).Nodup := by
                  have h1 : (segTail.reverse.flatten.flatten ++ (run1 ++ run2) ++ srest.flatten.flatten).Nodup := by
                    simpa [List.reverse_cons, List.flatten_append, List.flatten_cons, List.append_assoc] using hnd_merge
                  exact (List.nodup_append.mp (List.nodup_append.mp h1).1).2.1
                have hadj12 : cycAdj n (run1.getLast (isCycRun_ne_nil hrun1))
                    (run2.head (isCycRun_ne_nil hrun2)) := by
                  rw [hlt1, hhd2]; exact hedge_adj r1 l2 he
                have hrun12 : IsCycRun n (run1 ++ run2) :=
                  isCycRun_merge hnd12 hrun1 hrun2 hadj12
                have hne1 : run1 ≠ [] := isCycRun_ne_nil hrun1
                have hne2 : run2 ≠ [] := isCycRun_ne_nil hrun2
                have hlen1 : 1 ≤ run1.length := by cases run1 with | nil => exact False.elim (hne1 rfl) | cons _ _ => simp
                have hlen2 : 1 ≤ run2.length := by cases run2 with | nil => exact False.elim (hne2 rfl) | cons _ _ => simp
                have hlen12_ne1 : (run1 ++ run2).length ≠ 1 := by simp; omega
                have hl1_ne_r2 : l1 ≠ r2 := by
                  intro hEq
                  have hdisj := (List.nodup_append.mp hnd12).2.2
                  have h1m : env l1 ∈ run1 := hhd1 ▸ List.head_mem hne1
                  have h2m : env r2 ∈ run2 := hlt2 ▸ List.getLast_mem hne2
                  exact hdisj (env l1) h1m (env r2) h2m (congrArg env hEq)
                have hobj12 : LiveObjMatches n env gSB (.run l1 r2) [run1 ++ run2] := by
                  refine ⟨run1 ++ run2, rfl, hrun12, ?_, ?_, ?_⟩
                  · rw [List.head_append_of_ne_nil hne1, hhd1]
                  · rw [List.getLast_append_of_ne_nil _ hne2, hlt2]
                  · exact ⟨fun h => False.elim (hl1_ne_r2 h), fun h => False.elim (hlen12_ne1 h)⟩
                rcases ih (.run l1 r2 :: accTail) ([run1 ++ run2] :: segTail) srest
                  ⟨hobj12, hacc.2⟩ hseq.2 hnd_merge with ⟨out, hm, hfl⟩
                exact ⟨out, hm, by rw [hfl, hflat_merge]⟩

/-- One step of `stepLive` lifts to a single concrete `flipPrefix k`! -/
theorem stepLive_sound {n : Nat} {env : Nat → Nat} {gSB : Nat → Nat × Nat}
    {edges : List (Nat × Nat)} {live live' : List LiveObj}
    {segLive : List (List (List Nat))} {cut : Nat}
    (hedges : ∀ e ∈ edges, cycAdj n (env e.1) (env e.2))
    (hmatch : LiveMatch n env gSB live segLive)
    (hnd : segLive.flatten.flatten.Nodup)
    (hstep : stepLive edges live cut = some live') :
    ∃ k segLive',
      LiveMatch n env gSB live' segLive' ∧
      segLive'.flatten.flatten = flipPrefix k segLive.flatten.flatten := by
  unfold stepLive at hstep
  cases hc : (Nat.ble 1 cut && Nat.ble cut live.length && hasRunPref cut live)
  · rw [hc] at hstep; cases hstep
  · rw [hc] at hstep
    simp only [↓reduceIte, Option.some.injEq] at hstep
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc
    have hkle : cut ≤ live.length := hc.1.2
    have hrt := revTakeObj_spec cut [] live [] segLive trivial hmatch hkle
    generalize hrt_eq : revTakeObj cut [] live = pair at hstep hrt
    rcases pair with ⟨revPref, suf⟩
    dsimp only at hrt hstep
    rcases hrt with ⟨revSegPref, segSuf, hmp, hms, hfl1, hfl2⟩
    let k := (segLive.take cut).flatten.flatten.length
    have hflat_split : segLive.flatten.flatten =
        (segLive.take cut).flatten.flatten ++ (segLive.drop cut).flatten.flatten := by
      have h := congrArg (fun l : List (List (List Nat)) => l.flatten.flatten) (List.take_append_drop cut segLive)
      dsimp only at h
      rw [List.flatten_append, List.flatten_append] at h
      exact h.symm
    have hflip_eq : flipPrefix k segLive.flatten.flatten =
        (revSegPref ++ segSuf).flatten.flatten := by
      rw [hflat_split, flipPrefix_append_left]
      simp [List.flatten_append, hfl1, hfl2]
    have hnd_after : (revSegPref ++ segSuf).flatten.flatten.Nodup := by
      rw [← hflip_eq]
      exact (flipPrefix_perm k _).nodup_iff.mpr hnd
    have hcol := collapseGo_sound hedges [] (revPref ++ suf) [] (revSegPref ++ segSuf)
      trivial (liveMatch_append hmp hms) (by simpa using hnd_after)
    rcases hcol with ⟨segOut, hmOut, hflOut⟩
    refine ⟨k, segOut, ?_, ?_⟩
    · simpa [← hstep, collapseLive] using hmOut
    · rw [hflip_eq]
      simpa using hflOut

/-- Full `replayLive` lifts to a list of concrete flips of length `cuts.length`! -/
theorem replayLive_sound {n : Nat} {env : Nat → Nat} {gSB : Nat → Nat × Nat}
    {edges : List (Nat × Nat)} {live fin : List LiveObj}
    {segLive : List (List (List Nat))} {cuts : List Nat}
    (hedges : ∀ e ∈ edges, cycAdj n (env e.1) (env e.2))
    (hmatch : LiveMatch n env gSB live segLive)
    (hnd : segLive.flatten.flatten.Nodup)
    (hrep : replayLive edges live cuts = some fin) :
    ∃ flips segFin,
      flips.length = cuts.length ∧
      LiveMatch n env gSB fin segFin ∧
      segFin.flatten.flatten = applyFlips flips segLive.flatten.flatten := by
  induction cuts generalizing live segLive with
  | nil =>
    simp only [replayLive, Option.some.injEq] at hrep
    subst hrep
    exact ⟨[], segLive, rfl, hmatch, rfl⟩
  | cons cut rest ih =>
    simp only [replayLive] at hrep
    cases hst : stepLive edges live cut with
    | none => rw [hst] at hrep; cases hrep
    | some live1 =>
      rw [hst] at hrep
      rcases stepLive_sound hedges hmatch hnd hst with ⟨k, seg1, hm1, hfl1⟩
      have hnd1 : seg1.flatten.flatten.Nodup := by
        rw [hfl1]; exact (flipPrefix_perm k _).nodup_iff.mpr hnd
      rcases ih hm1 hnd1 hrep with ⟨flRest, segFin, hlen, hmFin, hflFin⟩
      refine ⟨k :: flRest, segFin, by simp [hlen], hmFin, ?_⟩
      simpa [applyFlips_cons, hfl1] using hflFin

/-! ### Accounting: relating `countS`, `countB`, `liveRuns`, `livePhi`, and `gSB` -/

def gapSumS (gSB : Nat → Nat × Nat) : List Nat → Nat
  | [] => 0
  | g :: gs => (gSB g).1 + gapSumS gSB gs

def gapSumB (gSB : Nat → Nat × Nat) : List Nat → Nat
  | [] => 0
  | g :: gs => (gSB g).2 + gapSumB gSB gs

def liveS : List LiveObj → Nat
  | [] => 0
  | .gap _ :: rest => liveS rest
  | .run l r :: rest => (if Nat.beq l r then 1 else 0) + liveS rest

def liveB : List LiveObj → Nat
  | [] => 0
  | .gap _ :: rest => liveB rest
  | .run l r :: rest => (if Nat.beq l r then 0 else 1) + liveB rest

theorem liveS_add_liveB (os : List LiveObj) : liveS os + liveB os = liveRuns os := by
  induction os with
  | nil => simp [liveS, liveB, liveRuns]
  | cons o rest ih =>
    cases o with
    | gap _ => simpa [liveS, liveB, liveRuns] using ih
    | run l r =>
      simp only [liveS, liveB, liveRuns]
      cases Nat.beq l r <;> simp <;> omega

theorem potential_liveSB (os : List LiveObj) :
    potential (liveS os) (liveB os) = livePhi os := by
  induction os with
  | nil => simp [liveS, liveB, livePhi, potential]
  | cons o rest ih =>
    cases o with
    | gap _ => simpa [liveS, liveB, livePhi] using ih
    | run l r =>
      simp only [liveS, liveB, livePhi]
      unfold potential A B at ih ⊢
      cases Nat.beq l r <;> simp <;> omega

theorem liveMatch_countSB {n : Nat} {env : Nat → Nat} {gSB : Nat → Nat × Nat}
    {os : List LiveObj} {ss : List (List (List Nat))} (h : LiveMatch n env gSB os ss) :
    countS ss.flatten = liveS os + gapSumS gSB (liveGaps os) ∧
    countB ss.flatten = liveB os + gapSumB gSB (liveGaps os) := by
  induction os generalizing ss with
  | nil =>
    cases ss with
    | nil => simp [countS, countB, liveS, liveB, liveGaps, gapSumS, gapSumB]
    | cons _ _ => exact False.elim h
  | cons o rest ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s srest =>
      rcases ih h.2 with ⟨ihS, ihB⟩
      simp only [List.flatten_cons, countS_append, countB_append]
      cases o with
      | gap gid =>
        have hsb := h.1.2
        have hS : countS s = (gSB gid).1 := congrArg Prod.fst hsb
        have hB : countB s = (gSB gid).2 := congrArg Prod.snd hsb
        simp only [liveS, liveB, liveGaps, gapSumS, gapSumB]
        omega
      | run l r =>
        rcases h.1 with ⟨run, rfl, _, _, _, hlen⟩
        simp only [liveS, liveB, liveGaps, countS, countB, Nat.add_zero]
        by_cases heq : l = r
        · have hb : Nat.beq l r = true := (natBeq_true_iff l r).mpr heq
          have hl1 : run.length = 1 := hlen.mp heq
          simp only [hb, hl1, ↓reduceIte]
          omega
        · have hb : Nat.beq l r = false := (natBeq_false_iff l r).mpr heq
          have hl1 : run.length ≠ 1 := fun h1 => heq (hlen.mpr h1)
          simp only [hb, hl1, Bool.false_eq_true, ↓reduceIte]
          omega

theorem gapSumS_perm (gSB : Nat → Nat × Nat) {gs1 gs2 : List Nat} (hp : gs1.Perm gs2) :
    gapSumS gSB gs1 = gapSumS gSB gs2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [gapSumS, ih]
  | swap x y l => simp [gapSumS]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem gapSumB_perm (gSB : Nat → Nat × Nat) {gs1 gs2 : List Nat} (hp : gs1.Perm gs2) :
    gapSumB gSB gs1 = gapSumB gSB gs2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [gapSumB, ih]
  | swap x y l => simp [gapSumB]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `isRangePerm k gs = true` implies `gs.Perm (List.range k)`! -/
theorem allLtNat_iff (k : Nat) (gs : List Nat) :
    allLtNat k gs = true ↔ ∀ g ∈ gs, g < k := by
  induction gs with
  | nil => simp [allLtNat]
  | cons a rest ih =>
    simp only [allLtNat, Bool.and_eq_true, Nat.blt_eq, ih, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ g (rfl | hm)
      · exact h1
      · exact h2 g hm
    · intro h
      exact ⟨h a (Or.inl rfl), fun g hm => h g (Or.inr hm)⟩

theorem perm_of_nodup_mem_iff {l1 l2 : List Nat}
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup) (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    l1.Perm l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact List.Perm.nil
    | cons b _ => exact False.elim ((hiff b).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
  | cons a rest ih =>
    have ha_in : a ∈ l2 := (hiff a).mp (List.mem_cons_self ..)
    have hnot : a ∉ rest := (List.nodup_cons.mp hnd1).1
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd1).2
    have hnd_e : (l2.erase a).Nodup := hnd2.erase a
    have hiff_e : ∀ x, x ∈ rest ↔ x ∈ l2.erase a := by
      intro x
      by_cases hx : x = a
      · subst hx
        constructor
        · intro hm; exact False.elim (hnot hm)
        · intro hm; exact False.elim ((List.Nodup.not_mem_erase hnd2) hm)
      · rw [List.mem_erase_of_ne hx, ← hiff x]
        simp [hx]
    exact (List.Perm.cons a (ih hnd_r hnd_e hiff_e)).trans (List.perm_cons_erase ha_in).symm

theorem isRangePerm_perm {k : Nat} {gs : List Nat} (h : isRangePerm k gs = true) :
    gs.Perm (List.range k) := by
  unfold isRangePerm at h
  simp only [Bool.and_eq_true, natBeq_true_iff, listNodupNat_eq_true_iff, allLtNat_iff] at h
  rcases h with ⟨⟨hlen, hnd⟩, hlt⟩
  have hsub1 : ∀ x ∈ gs, x ∈ List.range k := fun x hx => List.mem_range.mpr (hlt x hx)
  have hsub2 : ∀ x ∈ List.range k, x ∈ gs :=
    nodup_subset_eq_mem hnd hsub1 (by rw [List.length_range, hlen])
  exact perm_of_nodup_mem_iff hnd List.nodup_range (fun x => ⟨hsub1 x, hsub2 x⟩)

/-! ### Initializing `LiveMatch` from a concrete `Realization` -/

/-- Extract the `(countS, countB)` of the `gid`-th gap segment (shifted by `base`) from `(ts, ss)`. -/
def gapSBAt : Nat → List SymTok → List (List (List Nat)) → Nat → Nat × Nat
  | _, [], _, _ => (0, 0)
  | base, .gap :: ts, s :: ss, gid =>
    if gid = base then countSB s else gapSBAt (base + 1) ts ss gid
  | base, _ :: ts, _ :: ss, gid => gapSBAt base ts ss gid
  | _, _, _, _ => (0, 0)

theorem gapSBAt_lt_base (base : Nat) (ts : List SymTok) (ss : List (List (List Nat)))
    (gid : Nat) (hlt : gid < base) :
    gapSBAt base ts ss gid = (0, 0) := by
  induction ts generalizing base ss with
  | nil => rfl
  | cons t rest ih =>
    cases ss with
    | nil => cases t <;> rfl
    | cons s srest =>
      cases t with
      | gap =>
        simp only [gapSBAt]
        have hne : gid ≠ base := by omega
        simp only [hne, ↓reduceIte]
        exact ih (base + 1) srest (by omega)
      | sing _ => exact ih base srest hlt
      | blk _ _ => exact ih base srest hlt

theorem liveMatch_gSB_agree {n : Nat} {env : Nat → Nat} {g1 g2 : Nat → Nat × Nat}
    {os : List LiveObj} {ss : List (List (List Nat))}
    (h : LiveMatch n env g1 os ss) (hagree : ∀ gid ∈ liveGaps os, g1 gid = g2 gid) :
    LiveMatch n env g2 os ss := by
  induction os generalizing ss with
  | nil => cases ss with | nil => trivial | cons _ _ => exact False.elim h
  | cons o rest ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s srest =>
      cases o with
      | gap gid =>
        refine ⟨⟨h.1.1, h.1.2.trans (hagree gid (by simp [liveGaps]))⟩,
                ih h.2 (fun g hg => hagree g (by simp [liveGaps, hg]))⟩
      | run l r =>
        exact ⟨h.1, ih h.2 hagree⟩

theorem liveGaps_initLiveAux (base : Nat) (ts : List SymTok) :
    liveGaps (initLiveAux base ts) = (List.range (numGaps ts)).map (· + base) := by
  induction ts generalizing base with
  | nil => simp [initLiveAux, liveGaps, numGaps]
  | cons t rest ih =>
    cases t with
    | gap =>
      simp only [initLiveAux, liveGaps, numGaps, ih (base + 1)]
      rw [Nat.add_comm 1 (numGaps rest), List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_add]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      omega
    | sing _ => simpa [initLiveAux, liveGaps, numGaps] using ih base
    | blk _ _ => simpa [initLiveAux, liveGaps, numGaps] using ih base

theorem initLiveAux_match {n : Nat} {env : Nat → Nat}
    (base : Nat) (ts : List SymTok) (ss : List (List (List Nat)))
    (hmatch : SegsMatch env ts ss)
    (hnd_ids : (tokenIds ts).Nodup)
    (hval : ∀ r ∈ ss.flatten, IsCycRun n r) :
    LiveMatch n env (gapSBAt base ts ss) (initLiveAux base ts) ss := by
  induction ts generalizing base ss with
  | nil =>
    cases ss with | nil => trivial | cons _ _ => exact False.elim hmatch
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      have hval_s : ∀ r ∈ s, IsCycRun n r := fun r hr => hval r (List.mem_append_left _ hr)
      have hval_r : ∀ r ∈ srest.flatten, IsCycRun n r := fun r hr => hval r (List.mem_append_right _ hr)
      cases t with
      | gap =>
        simp only [initLiveAux]
        refine ⟨⟨hval_s, by simp [gapSBAt]⟩, ?_⟩
        have hsub := ih (base + 1) srest hmatch.2 hnd_ids hval_r
        apply liveMatch_gSB_agree hsub
        intro gid hgid
        rw [liveGaps_initLiveAux] at hgid
        rcases List.mem_map.mp hgid with ⟨i, _, rfl⟩
        have hne : i + (base + 1) ≠ base := by omega
        simp [gapSBAt, hne]
      | sing a =>
        simp only [SegsMatch, TokMatches] at hmatch
        rcases hmatch with ⟨rfl, hrest⟩
        simp only [tokenIds, List.nodup_cons] at hnd_ids
        simp only [initLiveAux]
        refine ⟨⟨[env a], rfl, hval_s [env a] (by simp), rfl, rfl, by simp⟩, ?_⟩
        exact ih base srest hrest hnd_ids.2 hval_r
      | blk l r =>
        rcases hmatch with ⟨⟨mid, rfl⟩, hrest⟩
        simp only [tokenIds, List.nodup_cons] at hnd_ids
        have hlr : l ≠ r := fun heq => hnd_ids.1 (by simp [heq])
        have hlen_ne1 : (env l :: mid ++ [env r]).length ≠ 1 := by simp
        simp only [initLiveAux]
        refine ⟨⟨env l :: mid ++ [env r], rfl, hval_s _ (by simp), rfl,
                 getLast_cons_append_singleton ..,
                 ⟨fun h => False.elim (hlr h), fun h => False.elim (hlen_ne1 h)⟩⟩, ?_⟩
        exact ih base srest hrest hnd_ids.2.2 hval_r

/-! ### **Soundness of `checkLeafCuts`** -/

theorem leafCuts_sound {n : Nat} {pi : List Nat} {st : SymState} {cuts : List Nat}
    (hperm : IsPerm n pi) (hwf : WFState st)
    (hreal : Realizes n pi st) (hchk : checkLeafCuts st cuts = true) :
    PayingStep n pi := by
  rcases hreal with ⟨r⟩
  unfold checkLeafCuts at hchk
  cases cuts with
  | nil => simp at hchk
  | cons c0 cs =>
    cases hadj : hasAdjacentEdge st
    · simp only [hadj, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hrep : replayLive st.edges (initLive st.tokens) (c0 :: cs) with
      | none => rw [hrep] at hchk; simp at hchk
      | some fin =>
        rw [hrep] at hchk
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hchk
        rcases hchk with ⟨⟨hgap_perm, hruns_lt⟩, hphi_le⟩
        let gSB := gapSBAt 0 st.tokens r.segs
        have hval : ∀ run ∈ r.segs.flatten, IsCycRun n run :=
          fun run hrun => maximalRuns_valid hperm run (r.hruns ▸ hrun)
        have hinit_m : LiveMatch n r.env gSB (initLive st.tokens) r.segs :=
          initLiveAux_match 0 st.tokens r.segs r.hmatch hwf.ids_nd hval
        have hnd : r.segs.flatten.flatten.Nodup := by
          rw [r.hruns, maximalRuns_flatten]; exact isPerm_nodup hperm
        rcases replayLive_sound r.hedges hinit_m hnd hrep with
          ⟨flips, segFin, hflen, hfin_m, hfin_flat⟩
        let pi' := applyFlips flips pi
        have hperm' : IsPerm n pi' := isPerm_applyFlips flips hperm
        have hfin_eq_pi' : segFin.flatten.flatten = pi' := by
          rw [hfin_flat, r.hruns, maximalRuns_flatten]
        have hfin_valid : ∀ run ∈ segFin.flatten, IsCycRun n run := liveMatch_all_valid hfin_m
        have ⟨hphi_coarse, hlen_coarse⟩ := coarsening_bridge_phi hperm' hfin_eq_pi' hfin_valid
        -- Relate `(countS, countB)` of `r.segs.flatten` and `segFin.flatten`!
        have ⟨hinitS, hinitB⟩ := liveMatch_countSB hinit_m
        have ⟨hfinS, hfinB⟩ := liveMatch_countSB hfin_m
        have hinit_gaps : liveGaps (initLive st.tokens) = List.range (numGaps st.tokens) := by
          unfold initLive
          simpa using liveGaps_initLiveAux 0 st.tokens
        have hperm_gaps : (liveGaps fin).Perm (liveGaps (initLive st.tokens)) := by
          rw [hinit_gaps]
          exact isRangePerm_perm hgap_perm
        have hgS_eq : gapSumS gSB (liveGaps fin) = gapSumS gSB (liveGaps (initLive st.tokens)) :=
          gapSumS_perm gSB hperm_gaps
        have hgB_eq : gapSumB gSB (liveGaps fin) = gapSumB gSB (liveGaps (initLive st.tokens)) :=
          gapSumB_perm gSB hperm_gaps
        -- Check descent `(maximalRuns n pi').length < (maximalRuns n pi).length`:
        have hinit_len : (maximalRuns n pi).length =
            liveRuns (initLive st.tokens) + gapSumS gSB (liveGaps (initLive st.tokens)) +
            gapSumB gSB (liveGaps (initLive st.tokens)) := by
          rw [← r.hruns, ← countS_add_countB, hinitS, hinitB, ← liveS_add_liveB]
          omega
        have hfin_len : segFin.flatten.length =
            liveRuns fin + gapSumS gSB (liveGaps fin) + gapSumB gSB (liveGaps fin) := by
          rw [← countS_add_countB, hfinS, hfinB, ← liveS_add_liveB]
          omega
        -- Check potential `C * flips.length + phiPerm n pi' ≤ phiPerm n pi`:
        have hinit_phi : phiPerm n pi =
            livePhi (initLive st.tokens) +
            A * gapSumS gSB (liveGaps (initLive st.tokens)) +
            B * gapSumB gSB (liveGaps (initLive st.tokens)) := by
          unfold phiPerm phiRuns
          rw [← r.hruns, hinitS, hinitB]
          have hp := potential_liveSB (initLive st.tokens)
          unfold potential at hp ⊢
          rw [Nat.mul_add, Nat.mul_add]
          omega
        have hfin_phi : phiRuns segFin.flatten =
            livePhi fin +
            A * gapSumS gSB (liveGaps fin) +
            B * gapSumB gSB (liveGaps fin) := by
          unfold phiRuns
          rw [hfinS, hfinB]
          have hp := potential_liveSB fin
          unfold potential at hp ⊢
          rw [Nat.mul_add, Nat.mul_add]
          omega
        refine ⟨flips, ?_, ?_⟩
        · change (maximalRuns n pi').length < (maximalRuns n pi).length
          omega
        · change C * flips.length + phiPerm n pi' ≤ phiPerm n pi
          rw [hflen]
          rw [hgS_eq, hgB_eq] at hfin_phi
          omega
    · rw [hadj] at hchk; simp at hchk

end Pancake.Proof
