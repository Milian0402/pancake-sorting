import PancakeProof.CutLift

/-!
Soundness of the smart-finish bound (`8 * F ≤ Phi + 9`) for every leaf of the certificate tree:
- `pieceWord_lift_sound`: lifts any verified signed-piece flip word (`checkPieceWord`) to
  concrete prefix reversals sorting `pi` to `List.range n` in `word.length` flips.
- `leafNoWords_tight_sound`: ordinary leaves (`checkLeafNoWords st cuts = true`) yield
  `TightPayingStep n pi` (either `m' ≥ 2`, extra concrete merge `+9`, symbolic slack `≥ 6`,
  or physically impossible wraparound adjacent edge).
- `smartLeaf_tight_sound`: the 26 qualifying low-slack 1-run leaves (`checkSmartFinish st cuts words = true`)
  yield `TightPayingStep n pi`, lifting the verified signed-piece sorting word for the concrete
  orientation and `0/(n-1)` break directly to concrete prefix reversals with `8 * F ≤ Phi + 9`.
-/

namespace Pancake.Proof

open Pancake.Standalone13_8

/-! ### Part 1: Strictly sorted lists & concrete signed-piece word lifting -/

def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlySorted (b :: rest)

theorem strictlySorted_head_lt {a : Nat} {rest : List Nat}
    (hs : StrictlySorted (a :: rest)) : ∀ x ∈ rest, a < x := by
  induction rest generalizing a with
  | nil => intro x hx; cases hx
  | cons b tl ih =>
    intro x hx
    rcases hs with ⟨hab, htl⟩
    cases hx with
    | head => exact hab
    | tail _ hm => exact Nat.lt_trans hab (ih htl x hm)

theorem strictlySorted_nodup {xs : List Nat} (hs : StrictlySorted xs) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ?_⟩
    · have := strictlySorted_head_lt hs a hmem; omega
    · cases rest with
      | nil => exact List.nodup_nil
      | cons _ _ => exact ih hs.2

theorem strictlySorted_perm_eq {xs ys : List Nat}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys) (hp : xs.Perm ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.perm_nil.mp hp.symm).symm
  | cons a as ih =>
    cases ys with
    | nil => exact False.elim (by simpa using hp.length_eq)
    | cons b bs =>
      have ha_in : a ∈ b :: bs := hp.mem_iff.mp (List.mem_cons_self ..)
      have hb_in : b ∈ a :: as := hp.mem_iff.mpr (List.mem_cons_self ..)
      have hab : a = b := by
        cases ha_in with
        | head => rfl
        | tail _ ham =>
          cases hb_in with
          | head => rfl
          | tail _ hbm =>
            have h1 := strictlySorted_head_lt hy a ham
            have h2 := strictlySorted_head_lt hx b hbm
            omega
      subst hab
      congr 1
      have hxs : StrictlySorted as := by
        cases as with | nil => trivial | cons _ _ => exact hx.2
      have hys : StrictlySorted bs := by
        cases bs with | nil => trivial | cons _ _ => exact hy.2
      exact ih hxs hys (List.Perm.cons_inv hp)

theorem isStrictlyInc_eq_true_iff (xs : List (Nat × PSign)) :
    isStrictlyInc xs = true ↔ StrictlySorted (xs.map Prod.fst) := by
  induction xs with
  | nil => simp [isStrictlyInc, StrictlySorted]
  | cons p rest ih =>
    cases rest with
    | nil => simp [isStrictlyInc, StrictlySorted]
    | cons q tl =>
      simp only [isStrictlyInc, Bool.and_eq_true, Nat.blt_eq, List.map_cons, StrictlySorted]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

theorem allNonNeg_eq_true_iff (xs : List (Nat × PSign)) :
    allNonNeg xs = true ↔ ∀ p ∈ xs, p.2 ≠ .neg := by
  induction xs with
  | nil => simp [allNonNeg]
  | cons p rest ih =>
    rcases p with ⟨r, s⟩
    cases s with
    | neg => simp [allNonNeg]
    | zero =>
      simp only [allNonNeg, ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h => ⟨by decide, h⟩, fun h => h.2⟩
    | pos =>
      simp only [allNonNeg, ih, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h => ⟨by decide, h⟩, fun h => h.2⟩

/-- Subset + equal length + Nodup implies `List.Perm`. -/
theorem perm_of_nodup_subset_length {α : Type u} {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) (hlen : xs.length = ys.length) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, has_nd⟩
    have ha_in : a ∈ ys := hsub a (List.mem_cons_self ..)
    rcases List.append_of_mem ha_in with ⟨p, q, rfl⟩
    have hperm_y : (p ++ a :: q).Perm (a :: (p ++ q)) := List.perm_middle
    have hsub' : ∀ x ∈ as, x ∈ p ++ q := by
      intro x hx
      have hxin : x ∈ p ++ a :: q := hsub x (List.mem_cons_of_mem _ hx)
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      rcases List.mem_append.mp hxin with hp | hq
      · exact List.mem_append_left _ hp
      · cases hq with
        | head => exact False.elim (hne rfl)
        | tail _ hqm => exact List.mem_append_right _ hqm
    have hlen' : as.length = (p ++ q).length := by
      simp only [List.length_cons, List.length_append] at hlen ⊢; omega
    exact (List.Perm.cons a (ih has_nd hsub' hlen')).trans hperm_y.symm

def orientSeg (seg : List Nat) (s : PSign) : List Nat :=
  match s with
  | .neg => seg.reverse
  | .zero => seg
  | .pos => seg

theorem orientSeg_reverse_neg {seg : List Nat} {s : PSign}
    (hz : s = .zero → seg.length = 1) :
    orientSeg seg.reverse (negSign s) = orientSeg seg s := by
  cases s with
  | neg => simp [orientSeg, negSign]
  | pos => simp [orientSeg, negSign]
  | zero =>
    have h1 := hz rfl
    cases seg with
    | nil => simp at h1
    | cons a tl =>
      cases tl with
      | nil => simp [orientSeg, negSign]
      | cons _ _ => simp at h1

theorem revTakeSigned_eq (k : Nat) (acc xs : List (Nat × PSign)) :
    revTakeSigned k acc xs =
      (((xs.take k).map (fun p => (p.1, negSign p.2))).reverse ++ acc, xs.drop k) := by
  induction k generalizing acc xs with
  | zero => simp [revTakeSigned]
  | succ k ih =>
    cases xs with
    | nil => simp [revTakeSigned]
    | cons p rest =>
      rcases p with ⟨r, s⟩
      simp only [revTakeSigned, ih, List.take_succ_cons, List.map_cons, List.reverse_cons,
                 List.append_assoc, List.singleton_append, List.drop_succ_cons]

def PiecesValid (chunk : Nat → List Nat) (pieces : List (List Nat × Nat × PSign)) : Prop :=
  ∀ p ∈ pieces, (p.2.2 = .zero → p.1.length = 1) ∧ orientSeg p.1 p.2.2 = chunk p.2.1

theorem stepSigned_lift {chunk : Nat → List Nat}
    {pieces : List (List Nat × Nat × PSign)} {pat pat' : List (Nat × PSign)} {k : Nat}
    (hpat : pieces.map (fun p => p.2) = pat)
    (hval : PiecesValid chunk pieces)
    (hstep : stepSigned pat k = some pat') :
    ∃ phys_k : Nat, ∃ pieces' : List (List Nat × Nat × PSign),
      pieces'.map (fun p => p.2) = pat' ∧
      PiecesValid chunk pieces' ∧
      (pieces'.map (fun p => p.2.1)).Perm (pieces.map (fun p => p.2.1)) ∧
      (pieces'.map Prod.fst).flatten = flipPrefix phys_k (pieces.map Prod.fst).flatten := by
  unfold stepSigned at hstep
  by_cases hcond : (Nat.ble 1 k && Nat.ble k pat.length) = true
  · simp only [hcond, ↓reduceIte, revTakeSigned_eq, List.append_nil, Option.some.injEq] at hstep
    let pref := pieces.take k
    let suf := pieces.drop k
    let prefRev := (pref.map (fun p => (p.1.reverse, p.2.1, negSign p.2.2))).reverse
    let pieces' := prefRev ++ suf
    let phys_k := (pref.map Prod.fst).flatten.length
    refine ⟨phys_k, pieces', ?_, ?_, ?_, ?_⟩
    · rw [← hstep, ← hpat]
      simp only [pieces', prefRev, pref, suf, List.map_append, List.map_reverse, List.map_map,
                 List.map_take, List.map_drop]
      rfl
    · intro p hp
      dsimp only [pieces', prefRev, pref, suf] at hp
      rw [List.mem_append, List.mem_reverse, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | hp
      · have hq_in : q ∈ pieces := List.mem_of_mem_take hq
        have ⟨hqz, hqo⟩ := hval q hq_in
        refine ⟨fun hneg => ?_, ?_⟩
        · have hq0 : q.2.2 = .zero := by cases hs : q.2.2 <;> simp [negSign, hs] at hneg; rfl
          simpa using hqz hq0
        · exact (orientSeg_reverse_neg hqz).trans hqo
      · exact hval p (List.mem_of_mem_drop hp)
    · have hdecomp : pieces = pref ++ suf := (List.take_append_drop k pieces).symm
      conv => rhs; rw [hdecomp]
      dsimp only [pieces', prefRev]
      rw [List.map_append, List.map_append]
      apply List.Perm.append_right
      rw [List.map_reverse, List.map_map]
      have heq : List.map ((fun p : List Nat × Nat × PSign => p.2.1) ∘
          fun p => (p.1.reverse, p.2.1, negSign p.2.2)) pref =
          List.map (fun p => p.2.1) pref := by
        apply List.map_congr_left; intro p _; rfl
      rw [heq]
      exact List.reverse_perm _
    · have hdecomp : (pieces.map Prod.fst).flatten = (pref.map Prod.fst).flatten ++ (suf.map Prod.fst).flatten := by
        dsimp only [pref, suf]; rw [← List.flatten_append, ← List.map_append, List.take_append_drop]
      rw [hdecomp]
      dsimp only [phys_k, pieces', prefRev]
      rw [flipPrefix_append_left, List.map_append, List.flatten_append]
      congr 1
      rw [List.map_reverse, List.map_map]
      have hrev_flat : ∀ xs : List (List Nat × Nat × PSign),
          ((xs.map (fun p => p.1.reverse)).reverse).flatten = (xs.map Prod.fst).flatten.reverse := by
        intro xs
        induction xs with
        | nil => simp
        | cons x tl ih => simp [List.reverse_append, ih]
      exact hrev_flat pref
  · have hf : (Nat.ble 1 k && Nat.ble k pat.length) = false := by
      cases hb : (Nat.ble 1 k && Nat.ble k pat.length)
      · rfl
      · exact False.elim (hcond hb)
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hstep

theorem replaySigned_lift {chunk : Nat → List Nat}
    {pieces : List (List Nat × Nat × PSign)} {pat fin : List (Nat × PSign)} {word : List Nat}
    (hpat : pieces.map (fun p => p.2) = pat)
    (hval : PiecesValid chunk pieces)
    (hrep : replaySigned pat word = some fin) :
    ∃ flips : List Nat, ∃ pieces' : List (List Nat × Nat × PSign),
      flips.length = word.length ∧
      pieces'.map (fun p => p.2) = fin ∧
      PiecesValid chunk pieces' ∧
      (pieces'.map (fun p => p.2.1)).Perm (pieces.map (fun p => p.2.1)) ∧
      (pieces'.map Prod.fst).flatten = applyFlips flips (pieces.map Prod.fst).flatten := by
  induction word generalizing pieces pat with
  | nil =>
    simp only [replaySigned, Option.some.injEq] at hrep
    subst hrep
    exact ⟨[], pieces, rfl, hpat, hval, List.Perm.refl _, rfl⟩
  | cons k ks ih =>
    simp only [replaySigned] at hrep
    cases hs : stepSigned pat k with
    | none => rw [hs] at hrep; cases hrep
    | some pat1 =>
      rw [hs] at hrep
      rcases stepSigned_lift hpat hval hs with ⟨pk, pieces1, hpat1, hval1, hperm1, hflat1⟩
      rcases ih hpat1 hval1 hrep with ⟨fls, pieces2, hlen2, hpat2, hval2, hperm2, hflat2⟩
      refine ⟨pk :: fls, pieces2, by simp [hlen2], hpat2, hval2, hperm2.trans hperm1, ?_⟩
      simp only [applyFlips_cons, ← hflat1]
      exact hflat2

theorem pieceWord_lift_sound {n maxFlips : Nat} {chunk : Nat → List Nat}
    {pieces : List (List Nat × Nat × PSign)} {pat : List (Nat × PSign)}
    {sortedKeys word : List Nat}
    (hpat : pieces.map (fun p => p.2) = pat)
    (hval : PiecesValid chunk pieces)
    (hsorted : StrictlySorted sortedKeys)
    (hpermK : (pieces.map (fun p => p.2.1)).Perm sortedKeys)
    (hrange : sortedKeys.flatMap chunk = List.range n)
    (hchk : checkPieceWord pat word maxFlips = true) :
    ∃ flips : List Nat,
      flips.length ≤ maxFlips ∧
      applyFlips flips (pieces.map Prod.fst).flatten = List.range n := by
  unfold checkPieceWord at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  rcases hchk with ⟨hlen_le, hrep_chk⟩
  cases hrep : replaySigned pat word with
  | none => rw [hrep] at hrep_chk; cases hrep_chk
  | some fin =>
    rw [hrep] at hrep_chk
    simp only [Bool.and_eq_true] at hrep_chk
    rcases replaySigned_lift hpat hval hrep with ⟨flips, pieces', hflen, hpat', hval', hperm', hflat'⟩
    have hkeys_eq : pieces'.map (fun p => p.2.1) = fin.map Prod.fst := by
      rw [← hpat', List.map_map]; rfl
    have hinc : StrictlySorted (pieces'.map (fun p => p.2.1)) := by
      rw [hkeys_eq]; exact (isStrictlyInc_eq_true_iff fin).mp hrep_chk.1
    have hkeys_sorted : pieces'.map (fun p => p.2.1) = sortedKeys :=
      strictlySorted_perm_eq hinc hsorted (hperm'.trans hpermK)
    have hnonneg : ∀ p ∈ pieces', p.2.2 ≠ .neg := by
      intro p hp
      have hmem : p.2 ∈ fin := hpat' ▸ List.mem_map_of_mem (f := fun q => q.2) hp
      exact (allNonNeg_eq_true_iff fin).mp hrep_chk.2 p.2 hmem
    have hseg_eq : ∀ p ∈ pieces', p.1 = chunk p.2.1 := by
      intro p hp
      have hnn := hnonneg p hp
      have hor := (hval' p hp).2
      cases hs : p.2.2 with
      | neg => exact False.elim (hnn hs)
      | zero => simpa [orientSeg, hs] using hor
      | pos => simpa [orientSeg, hs] using hor
    have hflat_chunk : (pieces'.map Prod.fst).flatten = (pieces'.map (fun p => p.2.1)).flatMap chunk := by
      have haux : ∀ xs : List (List Nat × Nat × PSign), (∀ p ∈ xs, p.1 = chunk p.2.1) →
          (xs.map Prod.fst).flatten = (xs.map (fun p => p.2.1)).flatMap chunk := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons p tl ih =>
          intro h
          simp only [List.map_cons, List.flatten_cons, List.flatMap_cons]
          rw [h p (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
      exact haux pieces' hseg_eq
    refine ⟨flips, by omega, ?_⟩
    rw [← hflat', hflat_chunk, hkeys_sorted, hrange]

/-! ### Part 2: Chain-tracking replay when all gaps are empty -/

def LiveChainObj.toLive : LiveChainObj → LiveObj
  | .gap gid => .gap gid
  | .run l r _ => .run l r

theorem toLive_initChainAux (base : Nat) (ts : List SymTok) :
    (initChainAux base ts).map LiveChainObj.toLive = initLiveAux base ts := by
  induction ts generalizing base with
  | nil => rfl
  | cons t rest ih =>
    cases t <;> simp [initChainAux, initLiveAux, LiveChainObj.toLive, ih]

theorem toLive_revChainObj (o : LiveChainObj) :
    (revChainObj o).toLive = revObj o.toLive := by
  cases o <;> rfl

theorem toLive_hasChainRunPref (k : Nat) (os : List LiveChainObj) :
    hasChainRunPref k os = hasRunPref k (os.map LiveChainObj.toLive) := by
  induction k generalizing os with
  | zero => rfl
  | succ k ih =>
    cases os with
    | nil => rfl
    | cons o rest =>
      cases o <;> simp [hasChainRunPref, hasRunPref, LiveChainObj.toLive, ih]

theorem toLive_revTakeChainObj (k : Nat) (acc os : List LiveChainObj) :
    let p := revTakeChainObj k acc os
    (p.1.map LiveChainObj.toLive, p.2.map LiveChainObj.toLive) =
      revTakeObj k (acc.map LiveChainObj.toLive) (os.map LiveChainObj.toLive) := by
  induction k generalizing acc os with
  | zero => simp [revTakeChainObj, revTakeObj]
  | succ k ih =>
    cases os with
    | nil => simp [revTakeChainObj, revTakeObj]
    | cons o rest =>
      simp only [revTakeChainObj, revTakeObj, List.map_cons, ← toLive_revChainObj]
      exact ih (revChainObj o :: acc) rest

theorem toLive_collapseChainGo (edges : List (Nat × Nat)) (acc seq : List LiveChainObj) :
    (collapseChainGo edges acc seq).map LiveChainObj.toLive =
      collapseGo edges (acc.map LiveChainObj.toLive) (seq.map LiveChainObj.toLive) := by
  induction seq generalizing acc with
  | nil => simp [collapseChainGo, collapseGo, List.map_reverse]
  | cons o rest ih =>
    cases acc with
    | nil =>
      cases o <;> simpa [collapseChainGo, collapseGo, LiveChainObj.toLive] using ih _
    | cons a accTail =>
      cases a with
      | gap _ =>
        cases o <;> simpa [collapseChainGo, collapseGo, LiveChainObj.toLive] using ih _
      | run l1 r1 c1 =>
        cases o with
        | gap _ => simpa [collapseChainGo, collapseGo, LiveChainObj.toLive] using ih _
        | run l2 r2 c2 =>
          simp only [collapseChainGo, collapseGo, LiveChainObj.toLive, List.map_cons]
          split
          · simpa [LiveChainObj.toLive] using ih _
          · simpa [LiveChainObj.toLive] using ih _

theorem toLive_stepChain (edges : List (Nat × Nat)) (os : List LiveChainObj) (cut : Nat) :
    (stepChain edges os cut).map (List.map LiveChainObj.toLive) =
      stepLive edges (os.map LiveChainObj.toLive) cut := by
  unfold stepChain stepLive
  rw [List.length_map, toLive_hasChainRunPref]
  split
  · simp only [Option.map_some]
    have hp := toLive_revTakeChainObj cut [] os
    dsimp only at hp
    have h1 : (revTakeChainObj cut [] os).1.map LiveChainObj.toLive =
        (revTakeObj cut [] (os.map LiveChainObj.toLive)).1 := congrArg Prod.fst hp
    have h2 : (revTakeChainObj cut [] os).2.map LiveChainObj.toLive =
        (revTakeObj cut [] (os.map LiveChainObj.toLive)).2 := congrArg Prod.snd hp
    rw [toLive_collapseChainGo, List.map_append, h1, h2]
    rfl
  · rfl

theorem toLive_replayChain (edges : List (Nat × Nat)) (os : List LiveChainObj) (cuts : List Nat) :
    (replayChain edges os cuts).map (List.map LiveChainObj.toLive) =
      replayLive edges (os.map LiveChainObj.toLive) cuts := by
  induction cuts generalizing os with
  | nil => simp [replayChain, replayLive]
  | cons c cs ih =>
    simp only [replayChain, replayLive]
    have hst := toLive_stepChain edges os c
    cases h1 : stepChain edges os c with
    | none => rw [h1] at hst; simp at hst; rw [← hst]; rfl
    | some os' => rw [h1] at hst; simp at hst; rw [← hst]; exact ih os'

def AtomRunMatch (env : Nat → Nat) (p : List Nat × List Nat) : Prop :=
  (∃ a, p.2 = [a] ∧ p.1 = [env a]) ∨
  (∃ l r mid, p.2 = [l, r] ∧ p.1 = env l :: mid ++ [env r])

def revAtomPair (p : List Nat × List Nat) : List Nat × List Nat :=
  (p.1.reverse, p.2.reverse)

theorem revAtomPair_inv (p : List Nat × List Nat) : revAtomPair (revAtomPair p) = p := by
  rcases p with ⟨q, c⟩; simp [revAtomPair]

theorem atomRunMatch_rev {env : Nat → Nat} {p : List Nat × List Nat}
    (h : AtomRunMatch env p) : AtomRunMatch env (revAtomPair p) := by
  rcases h with ⟨a, hc, hq⟩ | ⟨l, r, mid, hc, hq⟩
  · left; exact ⟨a, by simp [revAtomPair, hc], by simp [revAtomPair, hq]⟩
  · right; exact ⟨r, l, mid.reverse, by simp [revAtomPair, hc], by simp [revAtomPair, hq]⟩

theorem atomRunMatch_ne_nil {env : Nat → Nat} {p : List Nat × List Nat}
    (h : AtomRunMatch env p) : p.1 ≠ [] := by
  rcases h with ⟨_, _, hq⟩ | ⟨_, _, _, _, hq⟩ <;> simp [hq]

theorem atomRunMatch_snd_pos {env : Nat → Nat} {p : List Nat × List Nat}
    (h : AtomRunMatch env p) : 1 ≤ p.2.length := by
  rcases h with ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> simp [hc]

def ChainObjMatch (n : Nat) (env : Nat → Nat) : LiveChainObj → List (List Nat × List Nat) → Prop
  | .gap _, qs => qs = []
  | .run l r ch, qs =>
    qs ≠ [] ∧
    (∀ p ∈ qs, AtomRunMatch env p) ∧
    (qs.map Prod.snd).flatten = ch ∧
    IsCycRun n (qs.map Prod.fst).flatten ∧
    ∃ hne : (qs.map Prod.fst).flatten ≠ [],
      (qs.map Prod.fst).flatten.head hne = env l ∧
      (qs.map Prod.fst).flatten.getLast hne = env r

def ChainListMatch (n : Nat) (env : Nat → Nat) :
    List LiveChainObj → List (List (List Nat × List Nat)) → Prop
  | [], [] => True
  | o :: os, q :: qs => ChainObjMatch n env o q ∧ ChainListMatch n env os qs
  | _, _ => False

def revAtomList (qs : List (List Nat × List Nat)) : List (List Nat × List Nat) :=
  (qs.map revAtomPair).reverse

theorem revAtomList_flatten_fst (qs : List (List Nat × List Nat)) :
    ((revAtomList qs).map Prod.fst).flatten = (qs.map Prod.fst).flatten.reverse := by
  induction qs with
  | nil => simp [revAtomList]
  | cons p tl ih =>
    simp only [revAtomList, List.map_cons, List.reverse_cons, List.map_append, List.flatten_append,
               List.flatten_cons, List.map_nil, List.flatten_nil, List.append_nil, List.reverse_append, revAtomPair]
    change ((revAtomList tl).map Prod.fst).flatten ++ p.1.reverse = _
    rw [ih]

theorem revAtomList_flatten_snd (qs : List (List Nat × List Nat)) :
    ((revAtomList qs).map Prod.snd).flatten = (qs.map Prod.snd).flatten.reverse := by
  induction qs with
  | nil => simp [revAtomList]
  | cons p tl ih =>
    simp only [revAtomList, List.map_cons, List.reverse_cons, List.map_append, List.flatten_append,
               List.flatten_cons, List.map_nil, List.flatten_nil, List.append_nil, List.reverse_append, revAtomPair]
    change ((revAtomList tl).map Prod.snd).flatten ++ p.2.reverse = _
    rw [ih]

theorem revAtomList_mem_iff (qs : List (List Nat × List Nat)) (p : List Nat × List Nat) :
    (p ∈ revAtomList qs ∨ revAtomPair p ∈ revAtomList qs) ↔ (p ∈ qs ∨ revAtomPair p ∈ qs) := by
  simp only [revAtomList, List.mem_reverse, List.mem_map]
  constructor
  · rintro (⟨q, hq, hEq⟩ | ⟨q, hq, hEq⟩)
    · right; rw [← hEq, revAtomPair_inv]; exact hq
    · left; have := congrArg revAtomPair hEq; rw [revAtomPair_inv, revAtomPair_inv] at this; exact this ▸ hq
  · rintro (hp | hp)
    · right; exact ⟨p, hp, rfl⟩
    · left; exact ⟨revAtomPair p, hp, revAtomPair_inv p⟩

theorem revAtomList_snd_perm (qs : List (List Nat × List Nat)) :
    ((revAtomList qs).map Prod.snd).flatten.Perm (qs.map Prod.snd).flatten := by
  rw [revAtomList_flatten_snd]; exact List.reverse_perm _

theorem chainObjMatch_rev {n : Nat} {env : Nat → Nat} {o : LiveChainObj}
    {qs : List (List Nat × List Nat)} (h : ChainObjMatch n env o qs) :
    ChainObjMatch n env (revChainObj o) (revAtomList qs) := by
  cases o with
  | gap gid => subst h; simp [revChainObj, revAtomList, ChainObjMatch]
  | run l r ch =>
    rcases h with ⟨hne_qs, hatoms, hch, hcyc, hne_f, hhead, hlast⟩
    have hne_rev : revAtomList qs ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp [revAtomList] at this
      exact hne_qs this
    refine ⟨hne_rev, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [revAtomList, List.mem_reverse, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact atomRunMatch_rev (hatoms q hq)
    · rw [revAtomList_flatten_snd, hch]
    · rw [revAtomList_flatten_fst]; exact isCycRun_reverse hcyc
    · refine ⟨by rw [revAtomList_flatten_fst]; simp [hne_f], ?_, ?_⟩
      · have h1 := List.head_reverse (l := (qs.map Prod.fst).flatten) (by simp [hne_f])
        simp [revAtomList_flatten_fst, hlast, h1]
      · have h1 := List.getLast_reverse (l := (qs.map Prod.fst).flatten) (by simp [hne_f])
        simp [revAtomList_flatten_fst, hhead, h1]

theorem chainListMatch_append {n : Nat} {env : Nat → Nat}
    {os1 os2 : List LiveChainObj} {qs1 qs2 : List (List (List Nat × List Nat))}
    (h1 : ChainListMatch n env os1 qs1) (h2 : ChainListMatch n env os2 qs2) :
    ChainListMatch n env (os1 ++ os2) (qs1 ++ qs2) := by
  induction os1 generalizing qs1 with
  | nil => cases qs1 with | nil => exact h2 | cons _ _ => exact False.elim h1
  | cons o os ih =>
    cases qs1 with | nil => exact False.elim h1 | cons q qs => exact ⟨h1.1, ih h1.2⟩

theorem chainListMatch_reverse {n : Nat} {env : Nat → Nat}
    {os : List LiveChainObj} {qs : List (List (List Nat × List Nat))}
    (h : ChainListMatch n env os qs) :
    ChainListMatch n env (os.reverse) (qs.reverse) := by
  induction os generalizing qs with
  | nil => cases qs with | nil => trivial | cons _ _ => exact False.elim h
  | cons o os ih =>
    cases qs with
    | nil => exact False.elim h
    | cons q qs =>
      simp only [List.reverse_cons]
      exact chainListMatch_append (ih h.2) ⟨h.1, trivial⟩

def flatElems (qss : List (List (List Nat × List Nat))) : List Nat :=
  (qss.flatten.map Prod.fst).flatten

theorem collapseChainGo_sound {n : Nat} {env : Nat → Nat} {edges : List (Nat × Nat)}
    (hedges : ∀ e ∈ edges, cycAdj n (env e.1) (env e.2))
    {acc seq : List LiveChainObj} {qAcc qSeq : List (List (List Nat × List Nat))}
    (hAcc : ChainListMatch n env acc qAcc)
    (hSeq : ChainListMatch n env seq qSeq)
    (hnd : (flatElems (qAcc.reverse ++ qSeq)).Nodup) :
    ∃ qRes : List (List (List Nat × List Nat)),
      ChainListMatch n env (collapseChainGo edges acc seq) qRes ∧
      qRes.flatten = qAcc.reverse.flatten ++ qSeq.flatten := by
  induction seq generalizing acc qAcc qSeq with
  | nil =>
    cases qSeq with
    | cons _ _ => exact False.elim hSeq
    | nil => exact ⟨qAcc.reverse, chainListMatch_reverse hAcc, by simp⟩
  | cons o rest ih =>
    cases qSeq with
    | nil => exact False.elim hSeq
    | cons q qRest =>
      rcases hSeq with ⟨hq, hRest⟩
      have hnd_step : (flatElems ((q :: qAcc).reverse ++ qRest)).Nodup := by
        simpa [flatElems, List.reverse_cons, List.append_assoc] using hnd
      cases acc with
      | nil =>
        cases qAcc with
        | cons _ _ => exact False.elim hAcc
        | nil =>
          simp only [collapseChainGo]
          have hAcc' : ChainListMatch n env [o] [q] := ⟨hq, trivial⟩
          rcases ih hAcc' hRest hnd_step with ⟨qRes, hm, hf⟩
          exact ⟨qRes, hm, by simpa [List.append_assoc] using hf⟩
      | cons a accTail =>
        cases qAcc with
        | nil => exact False.elim hAcc
        | cons qa qAccTail =>
          rcases hAcc with ⟨hqa, hAccTail⟩
          cases a with
          | gap gid =>
            simp only [collapseChainGo]
            have hAcc' : ChainListMatch n env (o :: .gap gid :: accTail) (q :: qa :: qAccTail) := ⟨hq, hqa, hAccTail⟩
            rcases ih hAcc' hRest hnd_step with ⟨qRes, hm, hf⟩
            exact ⟨qRes, hm, by simpa [List.reverse_cons, List.append_assoc] using hf⟩
          | run l1 r1 c1 =>
            cases o with
            | gap gid =>
              simp only [collapseChainGo]
              have hAcc' : ChainListMatch n env (.gap gid :: .run l1 r1 c1 :: accTail) (q :: qa :: qAccTail) := ⟨hq, hqa, hAccTail⟩
              rcases ih hAcc' hRest hnd_step with ⟨qRes, hm, hf⟩
              exact ⟨qRes, hm, by simpa [List.reverse_cons, List.append_assoc] using hf⟩
            | run l2 r2 c2 =>
              simp only [collapseChainGo]
              by_cases he : hasEdge edges r1 l2 = true
              · simp only [he, ↓reduceIte]
                rcases hqa with ⟨hne1, ha1, hc1, hcyc1, hnef1, hh1, hl1⟩
                rcases hq with ⟨hne2, ha2, hc2, hcyc2, hnef2, hh2, hl2⟩
                have hadj : cycAdj n (env r1) (env l2) := by
                  have hm := (hasEdge_eq_true_iff edges r1 l2).mp he
                  have hc := hedges _ hm
                  rw [normEdge_eq] at hc
                  split at hc
                  · exact hc
                  · exact cycAdj_symm hc
                have hnd_m : ((qa.map Prod.fst).flatten ++ (q.map Prod.fst).flatten).Nodup := by
                  simp only [flatElems, List.reverse_cons, List.flatten_append, List.flatten_cons,
                             List.flatten_nil, List.append_nil, List.map_append, List.append_assoc] at hnd
                  have h1 := (List.nodup_append.mp hnd).2.1
                  have h2 : ((qa.map Prod.fst).flatten ++ (q.map Prod.fst).flatten) ++
                      (qRest.flatten.map Prod.fst).flatten =
                      (qa.map Prod.fst).flatten ++ ((q.map Prod.fst).flatten ++ (qRest.flatten.map Prod.fst).flatten) :=
                    List.append_assoc ..
                  rw [← h2] at h1
                  exact (List.nodup_append.mp h1).1
                have hcyc_m : IsCycRun n ((qa ++ q).map Prod.fst).flatten := by
                  rw [List.map_append, List.flatten_append]
                  exact isCycRun_merge hnd_m hcyc1 hcyc2 (by rw [hl1, hh2]; exact hadj)
                have hqm : ChainObjMatch n env (.run l1 r2 (c1 ++ c2)) (qa ++ q) := by
                  have hflat_m : ((qa ++ q).map Prod.fst).flatten = (qa.map Prod.fst).flatten ++ (q.map Prod.fst).flatten := by
                    rw [List.map_append, List.flatten_append]
                  have hne_m : ((qa ++ q).map Prod.fst).flatten ≠ [] := by rw [hflat_m]; simp [hnef1]
                  refine ⟨by simp [hne1], ?_, by simp [hc1, hc2], hcyc_m, hne_m, ?_, ?_⟩
                  · intro p hp; rcases List.mem_append.mp hp with h1 | h2
                    · exact ha1 p h1
                    · exact ha2 p h2
                  · have hne_app : (qa.map Prod.fst).flatten ++ (q.map Prod.fst).flatten ≠ [] := by simp [hnef1]
                    have h1 : ((qa.map Prod.fst).flatten ++ (q.map Prod.fst).flatten).head hne_app =
                        (qa.map Prod.fst).flatten.head hnef1 := List.head_append_of_ne_nil hnef1
                    simpa [hflat_m, hh1] using h1
                  · have hne_app : (qa.map Prod.fst).flatten ++ (q.map Prod.fst).flatten ≠ [] := by simp [hnef2]
                    have h2 : ((qa.map Prod.fst).flatten ++ (q.map Prod.fst).flatten).getLast hne_app =
                        (q.map Prod.fst).flatten.getLast hnef2 := List.getLast_append_of_ne_nil hne_app hnef2
                    simpa [hflat_m, hl2] using h2
                have hnd_next : (flatElems (((qa ++ q) :: qAccTail).reverse ++ qRest)).Nodup := by
                  simpa [flatElems, List.reverse_cons, List.flatten_append, List.map_append, List.append_assoc] using hnd
                have hAcc' : ChainListMatch n env (.run l1 r2 (c1 ++ c2) :: accTail) ((qa ++ q) :: qAccTail) := ⟨hqm, hAccTail⟩
                rcases ih hAcc' hRest hnd_next with ⟨qRes, hm, hf⟩
                exact ⟨qRes, hm, by simpa [List.reverse_cons, List.append_assoc] using hf⟩
              · have hf_e : hasEdge edges r1 l2 = false := by
                  cases h : hasEdge edges r1 l2
                  · rfl
                  · exact False.elim (he h)
                simp only [hf_e, Bool.false_eq_true, ↓reduceIte]
                have hAcc' : ChainListMatch n env (.run l2 r2 c2 :: .run l1 r1 c1 :: accTail) (q :: qa :: qAccTail) := ⟨hq, hqa, hAccTail⟩
                rcases ih hAcc' hRest hnd_step with ⟨qRes, hm, hf⟩
                exact ⟨qRes, hm, by simpa [List.reverse_cons, List.append_assoc] using hf⟩

theorem stepChain_sound {n : Nat} {env : Nat → Nat} {edges : List (Nat × Nat)}
    (hedges : ∀ e ∈ edges, cycAdj n (env e.1) (env e.2))
    {os os' : List LiveChainObj} {qss : List (List (List Nat × List Nat))} {cut : Nat}
    (hm : ChainListMatch n env os qss)
    (hnd : (flatElems qss).Nodup)
    (hstep : stepChain edges os cut = some os') :
    ∃ phys_k : Nat, ∃ qss' : List (List (List Nat × List Nat)),
      ChainListMatch n env os' qss' ∧
      flatElems qss' = flipPrefix phys_k (flatElems qss) ∧
      qss'.flatten.length = qss.flatten.length ∧
      (∀ p, (p ∈ qss'.flatten ∨ revAtomPair p ∈ qss'.flatten) ↔
            (p ∈ qss.flatten ∨ revAtomPair p ∈ qss.flatten)) ∧
      ((qss'.flatten.map Prod.snd).flatten).Perm ((qss.flatten.map Prod.snd).flatten) := by
  unfold stepChain at hstep
  by_cases hcond : (Nat.ble 1 cut && Nat.ble cut os.length && hasChainRunPref cut os) = true
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hstep
    have hrevTake : ∀ (k : Nat) (acc os0 : List LiveChainObj) (qAcc q0 : List (List (List Nat × List Nat))),
        ChainListMatch n env acc qAcc → ChainListMatch n env os0 q0 →
        let res := revTakeChainObj k acc os0
        ∃ qPref qSuf,
          ChainListMatch n env res.1 qPref ∧ ChainListMatch n env res.2 qSuf ∧
          flatElems (qPref ++ qSuf) =
            (flatElems (q0.take k)).reverse ++ flatElems qAcc ++ flatElems (q0.drop k) ∧
          qPref.flatten = (revAtomList (q0.take k).flatten) ++ qAcc.flatten ∧
          qSuf = q0.drop k := by
      intro k
      induction k with
      | zero =>
        intro acc os0 qAcc q0 hA h0
        refine ⟨qAcc, q0, hA, h0, by simp [flatElems], by simp [revAtomList], by simp⟩
      | succ k ih =>
        intro acc os0 qAcc q0 hA h0
        cases os0 with
        | nil =>
          cases q0 with
          | cons _ _ => exact False.elim h0
          | nil => exact ⟨qAcc, [], hA, trivial, by simp [flatElems], by simp [revAtomList], by simp⟩
        | cons o rest =>
          cases q0 with
          | nil => exact False.elim h0
          | cons q qRest =>
            rcases ih (revChainObj o :: acc) rest (revAtomList q :: qAcc) qRest
              ⟨chainObjMatch_rev h0.1, hA⟩ h0.2 with ⟨qP, qS, hP, hS, hflat, hqP, hqS⟩
            refine ⟨qP, qS, hP, hS, ?_, ?_, by simpa using hqS⟩
            · rw [hflat]
              simp only [flatElems, List.take_succ_cons, List.flatten_cons, List.map_append,
                         List.flatten_append, List.reverse_append, revAtomList_flatten_fst, List.append_assoc]
              rfl
            · rw [hqP]
              simp only [List.take_succ_cons, List.flatten_cons, revAtomList, List.map_append,
                         List.reverse_append, List.append_assoc]
    rcases hrevTake cut [] os [] qss trivial hm with ⟨qPref, qSuf, hP, hS, hflat_ps, hqP, hqS⟩
    have hflat_eq : flatElems (qPref ++ qSuf) = flipPrefix (flatElems (qss.take cut)).length (flatElems qss) := by
      rw [hflat_ps]
      have hdecomp : flatElems qss = flatElems (qss.take cut) ++ flatElems (qss.drop cut) := by
        unfold flatElems; rw [← List.flatten_append, ← List.map_append, ← List.flatten_append, List.take_append_drop]
      rw [hdecomp, flipPrefix_append_left]
      simp [flatElems]
    have hnd_ps : (flatElems (qPref ++ qSuf)).Nodup := by
      rw [hflat_eq]
      exact (flipPrefix_perm _ _).nodup_iff.mpr hnd
    have hnd_col : (flatElems ([].reverse ++ (qPref ++ qSuf))).Nodup := by simpa using hnd_ps
    rcases collapseChainGo_sound hedges (acc := []) (qAcc := []) trivial (chainListMatch_append hP hS) hnd_col with ⟨qRes, hRes, hRes_flat⟩
    have hflat_res : qRes.flatten = revAtomList (qss.take cut).flatten ++ (qss.drop cut).flatten := by
      simpa [hqP, hqS] using hRes_flat
    have hflat_orig : qss.flatten = (qss.take cut).flatten ++ (qss.drop cut).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    rw [← hstep]
    refine ⟨(flatElems (qss.take cut)).length, qRes, hRes, ?_, ?_, ?_, ?_⟩
    · simp only [flatElems, hRes_flat, List.reverse_nil, List.flatten_nil, List.nil_append]
      exact hflat_eq
    · rw [hflat_res, hflat_orig, List.length_append, List.length_append]
      simp only [revAtomList, List.length_reverse, List.length_map]
    · intro p
      rw [hflat_res, hflat_orig]
      simp only [List.mem_append]
      have hrev := revAtomList_mem_iff (qss.take cut).flatten p
      constructor
      · rintro ((h1 | h2) | (h1 | h2))
        · rcases hrev.mp (Or.inl h1) with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h2)
        · rcases hrev.mp (Or.inr h1) with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h2)
      · rintro ((h1 | h2) | (h1 | h2))
        · rcases hrev.mpr (Or.inl h1) with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h2)
        · rcases hrev.mpr (Or.inr h1) with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h2)
    · rw [hflat_res, hflat_orig, List.map_append, List.flatten_append, List.map_append, List.flatten_append]
      exact List.Perm.append_right _ (revAtomList_snd_perm _)
  · have hf : (Nat.ble 1 cut && Nat.ble cut os.length && hasChainRunPref cut os) = false := by
      cases h : (Nat.ble 1 cut && Nat.ble cut os.length && hasChainRunPref cut os)
      · rfl
      · exact False.elim (hcond h)
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hstep

theorem replayChain_sound {n : Nat} {env : Nat → Nat} {edges : List (Nat × Nat)}
    (hedges : ∀ e ∈ edges, cycAdj n (env e.1) (env e.2))
    {os os' : List LiveChainObj} {qss : List (List (List Nat × List Nat))} {cuts : List Nat}
    (hm : ChainListMatch n env os qss)
    (hnd : (flatElems qss).Nodup)
    (hrep : replayChain edges os cuts = some os') :
    ∃ flips : List Nat, ∃ qss' : List (List (List Nat × List Nat)),
      ChainListMatch n env os' qss' ∧
      flatElems qss' = applyFlips flips (flatElems qss) ∧
      qss'.flatten.length = qss.flatten.length ∧
      (∀ p, (p ∈ qss'.flatten ∨ revAtomPair p ∈ qss'.flatten) ↔
            (p ∈ qss.flatten ∨ revAtomPair p ∈ qss.flatten)) ∧
      ((qss'.flatten.map Prod.snd).flatten).Perm ((qss.flatten.map Prod.snd).flatten) := by
  induction cuts generalizing os qss with
  | nil =>
    simp only [replayChain, Option.some.injEq] at hrep
    subst hrep
    exact ⟨[], qss, hm, rfl, rfl, fun _ => Iff.rfl, List.Perm.refl _⟩
  | cons c cs ih =>
    simp only [replayChain] at hrep
    cases hs : stepChain edges os c with
    | none => rw [hs] at hrep; cases hrep
    | some os1 =>
      rw [hs] at hrep
      rcases stepChain_sound hedges hm hnd hs with ⟨pk, qss1, hm1, hf1, hlen1, hmem1, hperm1⟩
      have hnd1 : (flatElems qss1).Nodup := by
        rw [hf1]; exact (flipPrefix_perm _ _).nodup_iff.mpr hnd
      rcases ih hm1 hnd1 hrep with ⟨fls, qss2, hm2, hf2, hlen2, hmem2, hperm2⟩
      refine ⟨pk :: fls, qss2, hm2, ?_, hlen2.trans hlen1, fun p => (hmem2 p).trans (hmem1 p), hperm2.trans hperm1⟩
      simp only [applyFlips_cons, ← hf1]
      exact hf2

def initChainSegs : List SymTok → List (List (List Nat)) → List (List (List Nat × List Nat))
  | [], [] => []
  | .gap :: ts, _ :: ss => [] :: initChainSegs ts ss
  | .sing a :: ts, [r] :: ss => [(r, [a])] :: initChainSegs ts ss
  | .blk l r :: ts, [run] :: ss => [(run, [l, r])] :: initChainSegs ts ss
  | _, _ => []

def AllGapsEmpty : List SymTok → List (List (List Nat)) → Prop
  | [], [] => True
  | .gap :: ts, s :: ss => s = [] ∧ AllGapsEmpty ts ss
  | _ :: ts, _ :: ss => AllGapsEmpty ts ss
  | _, _ => False

theorem allGapsEmpty_of_gapSum_zero {env : Nat → Nat} {ts : List SymTok} {ss : List (List (List Nat))}
    (base : Nat) (hmatch : SegsMatch env ts ss)
    (hS : gapSumS (gapSBAt base ts ss) ((List.range (numGaps ts)).map (· + base)) = 0)
    (hB : gapSumB (gapSBAt base ts ss) ((List.range (numGaps ts)).map (· + base)) = 0) :
    AllGapsEmpty ts ss := by
  induction ts generalizing base ss with
  | nil => cases ss with | nil => trivial | cons _ _ => exact False.elim hmatch
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      cases t with
      | gap =>
        simp only [numGaps] at hS hB
        rw [Nat.add_comm 1 (numGaps rest), List.range_succ_eq_map, List.map_cons, List.map_map] at hS hB
        simp only [gapSumS, gapSumB, Nat.zero_add, gapSBAt, ↓reduceIte, countSB] at hS hB
        have hlen0 : s.length = 0 := by have := countS_add_countB s; omega
        have hsnil : s = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hsnil
        have hmap_eq : List.map ((· + base) ∘ Nat.succ) (List.range (numGaps rest)) =
            List.map (· + (base + 1)) (List.range (numGaps rest)) := by
          apply List.map_congr_left; intro i _; simp [Function.comp_apply]; omega
        rw [hmap_eq] at hS hB
        have hagree : ∀ g ∈ List.map (· + (base + 1)) (List.range (numGaps rest)),
            gapSBAt base (.gap :: rest) ([] :: srest) g = gapSBAt (base + 1) rest srest g := by
          intro g hg
          rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
          have hne : i + (base + 1) ≠ base := by omega
          simp [gapSBAt, hne]
        have hS' : gapSumS (gapSBAt (base + 1) rest srest) (List.map (· + (base + 1)) (List.range (numGaps rest))) = 0 := by
          have : ∀ gs, (∀ g ∈ gs, gapSBAt base (.gap :: rest) ([] :: srest) g = gapSBAt (base + 1) rest srest g) →
              gapSumS (gapSBAt base (.gap :: rest) ([] :: srest)) gs =
              gapSumS (gapSBAt (base + 1) rest srest) gs := by
            intro gs ha; induction gs with | nil => rfl | cons x xs ihg =>
              simp [gapSumS, ha x (List.mem_cons_self ..), ihg (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          rw [← this _ hagree]
          simp [countS] at hS
          exact hS
        have hB' : gapSumB (gapSBAt (base + 1) rest srest) (List.map (· + (base + 1)) (List.range (numGaps rest))) = 0 := by
          have : ∀ gs, (∀ g ∈ gs, gapSBAt base (.gap :: rest) ([] :: srest) g = gapSBAt (base + 1) rest srest g) →
              gapSumB (gapSBAt base (.gap :: rest) ([] :: srest)) gs =
              gapSumB (gapSBAt (base + 1) rest srest) gs := by
            intro gs ha; induction gs with | nil => rfl | cons x xs ihg =>
              simp [gapSumB, ha x (List.mem_cons_self ..), ihg (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
          rw [← this _ hagree]
          simp [countB] at hB
          exact hB
        exact ⟨rfl, ih (base + 1) hmatch.2 hS' hB'⟩
      | sing a =>
        simp only [numGaps] at hS hB
        exact ih base hmatch.2 hS hB
      | blk l r =>
        simp only [numGaps] at hS hB
        exact ih base hmatch.2 hS hB

theorem stripGapSegs_flatten_of_allGapsEmpty {ts : List SymTok} {ss : List (List (List Nat))}
    (hge : AllGapsEmpty ts ss) :
    (stripGapSegs ts ss).flatten = ss.flatten := by
  induction ts generalizing ss with
  | nil => cases ss with | nil => rfl | cons _ _ => exact False.elim hge
  | cons t rest ih =>
    cases ss with
    | nil => cases t <;> exact False.elim hge
    | cons s srest =>
      cases t with
      | gap => rcases hge with ⟨rfl, hrest⟩; simp [stripGapSegs, ih hrest]
      | sing _ => simp [stripGapSegs, ih hge]
      | blk _ _ => simp [stripGapSegs, ih hge]

theorem initChainSegs_spec {n : Nat} {env : Nat → Nat} (base : Nat)
    {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss) (hge : AllGapsEmpty ts ss)
    (hval : ∀ r ∈ ss.flatten, IsCycRun n r) :
    ChainListMatch n env (initChainAux base ts) (initChainSegs ts ss) ∧
    flatElems (initChainSegs ts ss) = ss.flatten.flatten ∧
    ((initChainSegs ts ss).flatten.map Prod.snd).flatten = tokenIds ts ∧
    (initChainSegs ts ss).flatten.length = numTracked ts := by
  induction ts generalizing base ss with
  | nil =>
    cases ss with
    | nil => exact ⟨trivial, rfl, rfl, rfl⟩
    | cons _ _ => exact False.elim hmatch
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      have hval_r : ∀ r ∈ srest.flatten, IsCycRun n r := fun r hr => hval r (List.mem_append_right _ hr)
      cases t with
      | gap =>
        rcases hge with ⟨rfl, hrest_ge⟩
        rcases ih (base + 1) hmatch.2 hrest_ge hval_r with ⟨hm, hf, ht, hl⟩
        exact ⟨⟨rfl, hm⟩, by simpa [initChainSegs, flatElems] using hf,
               by simpa [initChainSegs, tokenIds] using ht, by simpa [initChainSegs, numTracked] using hl⟩
      | sing a =>
        simp only [SegsMatch, TokMatches] at hmatch
        rcases hmatch with ⟨rfl, hrest⟩
        rcases ih base hrest hge hval_r with ⟨hm, hf, ht, hl⟩
        have hcyc : IsCycRun n [env a] := hval [env a] (by simp)
        have hobj : ChainObjMatch n env (.run a a [a]) [([env a], [a])] := by
          refine ⟨by simp, ?_, by simp, by simpa using hcyc, by simp, rfl, rfl⟩
          intro p hp; simp only [List.mem_singleton] at hp; subst hp; left; exact ⟨a, rfl, rfl⟩
        exact ⟨⟨hobj, hm⟩, by simpa [initChainSegs, flatElems] using hf,
               by simpa [initChainSegs, tokenIds] using ht, by simpa [initChainSegs, numTracked, Nat.add_comm] using hl⟩
      | blk l r =>
        rcases hmatch with ⟨⟨mid, rfl⟩, hrest⟩
        rcases ih base hrest hge hval_r with ⟨hm, hf, ht, hl⟩
        have hcyc : IsCycRun n (env l :: mid ++ [env r]) := hval _ (by simp)
        have hobj : ChainObjMatch n env (.run l r [l, r]) [(env l :: mid ++ [env r], [l, r])] := by
          refine ⟨by simp, ?_, by simp, by simpa using hcyc, by simp, rfl, ?_⟩
          · intro p hp; simp only [List.mem_singleton] at hp; subst hp
            right; exact ⟨l, r, mid, rfl, rfl⟩
          · have hl : (env l :: mid ++ [env r]).getLast (by simp) = env r := getLast_cons_append_singleton ..
            simpa using hl
        exact ⟨⟨hobj, hm⟩, by simpa [initChainSegs, flatElems] using hf,
               by simpa [initChainSegs, tokenIds] using ht, by simpa [initChainSegs, numTracked, Nat.add_comm] using hl⟩

theorem chainListMatch_zero_runs_nil {n : Nat} {env : Nat → Nat}
    {os : List LiveChainObj} {qss : List (List (List Nat × List Nat))}
    (hm : ChainListMatch n env os qss)
    (h0 : liveRuns (os.map LiveChainObj.toLive) = 0) :
    qss.flatten = [] := by
  induction os generalizing qss with
  | nil => cases qss with | nil => rfl | cons _ _ => exact False.elim hm
  | cons o rest ih =>
    cases qss with
    | nil => exact False.elim hm
    | cons q qRest =>
      cases o with
      | gap gid =>
        rcases hm with ⟨rfl, hRest⟩
        simp only [List.map_cons, LiveChainObj.toLive, liveRuns] at h0
        simpa using ih hRest h0
      | run _ _ _ =>
        simp [LiveChainObj.toLive, liveRuns] at h0

theorem single_chain_run_extract {n : Nat} {env : Nat → Nat}
    {os : List LiveChainObj} {qss : List (List (List Nat × List Nat))} {ch : List Nat}
    (hm : ChainListMatch n env os qss)
    (h1 : liveRuns (os.map LiveChainObj.toLive) = 1)
    (hfc : firstChainRun os = some ch) :
    ∃ l r, ChainObjMatch n env (.run l r ch) qss.flatten := by
  induction os generalizing qss with
  | nil => simp [firstChainRun] at hfc
  | cons o rest ih =>
    cases qss with
    | nil => exact False.elim hm
    | cons q qRest =>
      cases o with
      | gap gid =>
        rcases hm with ⟨rfl, hRest⟩
        simp only [List.map_cons, LiveChainObj.toLive, liveRuns] at h1
        simp only [firstChainRun] at hfc
        simpa using ih hRest h1 hfc
      | run l r ch' =>
        simp only [firstChainRun, Option.some.injEq] at hfc
        subst hfc
        simp only [List.map_cons, LiveChainObj.toLive, liveRuns] at h1
        have hrest0 : liveRuns (rest.map LiveChainObj.toLive) = 0 := by omega
        have hnil := chainListMatch_zero_runs_nil hm.2 hrest0
        exact ⟨l, r, by simpa [hnil] using hm.1⟩

/-- Helper: `liveRuns` of a single run in `LiveObj` with `liveRuns fin = 1` matches `firstLiveRun`. -/
theorem liveMatch_zero_runs_nil {n : Nat} {env : Nat → Nat} {gSB : Nat → Nat × Nat}
    {os : List LiveObj} {ss : List (List (List Nat))}
    (hm : LiveMatch n env gSB os ss) (h0 : liveRuns os = 0)
    (hgS : gapSumS gSB (liveGaps os) = 0) (hgB : gapSumB gSB (liveGaps os) = 0) :
    ss.flatten = [] := by
  induction os generalizing ss with
  | nil => cases ss with | nil => rfl | cons _ _ => exact False.elim hm
  | cons o rest ih =>
    cases ss with
    | nil => exact False.elim hm
    | cons s srest =>
      cases o with
      | gap gid =>
        simp only [liveGaps, gapSumS, gapSumB] at hgS hgB
        have hcsb := hm.1.2
        have hs0 : countS s = 0 := by
          have h1 : countS s = (gSB gid).1 := congrArg Prod.fst hcsb
          omega
        have hb0 : countB s = 0 := by
          have h2 : countB s = (gSB gid).2 := congrArg Prod.snd hcsb
          omega
        have hnil : s = [] := List.eq_nil_of_length_eq_zero (by have := countS_add_countB s; omega)
        simp only [liveRuns] at h0
        simpa [hnil] using ih hm.2 h0 (by omega) (by omega)
      | run _ _ => simp [liveRuns] at h0

theorem single_live_run_extract {n : Nat} {env : Nat → Nat} {gSB : Nat → Nat × Nat}
    {os : List LiveObj} {ss : List (List (List Nat))}
    (hm : LiveMatch n env gSB os ss) (h1 : liveRuns os = 1)
    (hgS : gapSumS gSB (liveGaps os) = 0) (hgB : gapSumB gSB (liveGaps os) = 0) :
    ∃ l r run, firstLiveRun os = some (l, r) ∧
      ss.flatten = [run] ∧ IsCycRun n run ∧
      ∃ hne : run ≠ [], run.head hne = env l ∧ run.getLast hne = env r := by
  induction os generalizing ss with
  | nil => simp [liveRuns] at h1
  | cons o rest ih =>
    cases ss with
    | nil => exact False.elim hm
    | cons s srest =>
      cases o with
      | gap gid =>
        simp only [liveGaps, gapSumS, gapSumB] at hgS hgB
        have hcsb := hm.1.2
        have hnil : s = [] := List.eq_nil_of_length_eq_zero (by
          have h1 : countS s = (gSB gid).1 := congrArg Prod.fst hcsb
          have h2 : countB s = (gSB gid).2 := congrArg Prod.snd hcsb
          have := countS_add_countB s
          omega)
        simp only [liveRuns] at h1
        rcases ih hm.2 h1 (by omega) (by omega) with ⟨l, r, run, hfl, hflat, hcyc, hne, hh, hl⟩
        exact ⟨l, r, run, by simpa [firstLiveRun] using hfl, by simpa [hnil] using hflat, hcyc, hne, hh, hl⟩
      | run l r =>
        simp only [liveRuns] at h1
        have h0 : liveRuns rest = 0 := by omega
        have hnil := liveMatch_zero_runs_nil hm.2 h0 hgS hgB
        rcases hm.1 with ⟨run, rfl, hcyc, hh, hl, _⟩
        exact ⟨l, r, run, rfl, by simp [hnil], hcyc, isCycRun_ne_nil hcyc, hh, hl⟩

/-- Any full single cyclic run (`IsPerm n pi`, `IsCycRun n pi`, `n ≥ 2`) has `cycAdj n pi.getLast pi.head`. -/
theorem full_cycRun_wraparound_adj {n : Nat} {pi : List Nat}
    (hn : 2 ≤ n) (hperm : IsPerm n pi) (hrun : IsCycRun n pi) :
    cycAdj n (pi.getLast (isCycRun_ne_nil hrun)) (pi.head (isCycRun_ne_nil hrun)) := by
  have hfwd_adj : ∀ {r : List Nat} (_hrp : IsPerm n r) (hrf : IsStepRun n true r),
      cycNext n (r.getLast (isStepRun_ne_nil hrf)) = r.head (isStepRun_ne_nil hrf) := by
    intro r hrp hrf
    have hlen : r.length = n := isPerm_length hrp
    let a := r.head (isStepRun_ne_nil hrf)
    have ha_lt : a < n := isStepRun_mem_lt hrf a (List.head_mem _)
    have hmap := isStepRun_true_eq_map_range hrf rfl
    have hne : r ≠ [] := isStepRun_ne_nil hrf
    have hget : r.getLast hne = (a + (n - 1)) % n := by
      have hidx : r.getLast hne = r[r.length - 1]'(by rw [hlen]; omega) := List.getLast_eq_getElem hne
      rw [hidx]
      have hmap2 : r[r.length - 1]'(by rw [hlen]; omega) =
          ((List.range r.length).map (fun i => (a + i) % n))[r.length - 1]'(by simp [hlen]; omega) := by
        congr 1
      rw [hmap2, List.getElem_map, List.getElem_range]
      simp [hlen]
    rw [hget]
    unfold cycNext
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : a + (n - 1) + 1 = a + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
  rcases hrun with ⟨fwd, hf⟩
  cases fwd
  · have hrp : IsPerm n pi.reverse := (List.reverse_perm pi).trans hperm
    have hrf : IsStepRun n true pi.reverse := by simpa using isStepRun_reverse hf
    have h := hfwd_adj hrp hrf
    have hne : pi ≠ [] := isStepRun_ne_nil hf
    have h1 : pi.reverse.getLast (isStepRun_ne_nil hrf) = pi.head hne := List.getLast_reverse ..
    have h2 : pi.reverse.head (isStepRun_ne_nil hrf) = pi.getLast hne := List.head_reverse ..
    rw [h1, h2] at h
    exact Or.inr h
  · exact Or.inl (hfwd_adj hperm hf)

/-- Clean version handling `ys' = []` too via `List.range n` directly! -/
theorem forward_rotation_at_zero' {n : Nat} {R xs post : List Nat}
    (hn : 1 ≤ n) (hperm : IsPerm n R) (hfwd : IsStepRun n true R)
    (hsplit : R = xs ++ 0 :: post) :
    (0 :: post) ++ xs = List.range n := by
  rcases forward_single_run_rotation hn hperm hfwd with ⟨xs', ys', hR', hrot'⟩
  have hnd : R.Nodup := isPerm_nodup hperm
  cases ys' with
  | nil =>
    have hR_eq : R = List.range n := by rw [hR', ← hrot']; simp
    have h0_head : R = 0 :: (List.range n).tail := by
      rw [hR_eq]
      cases h : n with
      | zero => omega
      | succ k => simp [List.range_succ_eq_map]
    have hxs_nil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons a as =>
        exfalso
        rw [hsplit] at hnd
        have hdisj := (List.nodup_append.mp hnd).2.2
        have ha0 : a = 0 := by
          have heq := hsplit.symm.trans h0_head
          simp only [List.cons_append, List.cons.injEq] at heq
          exact heq.1
        exact hdisj 0 (by simp [ha0]) 0 (List.mem_cons_self ..) rfl
    subst hxs_nil
    simpa [hsplit] using hR_eq
  | cons y rest =>
    have hy0 : y = 0 := by
      have h1 : ((y :: rest) ++ xs')[0]'(by simp) = (List.range n)[0]'(by simp; omega) := by
        congr 1
      simpa using h1
    subst hy0
    have heq : xs ++ 0 :: post = xs' ++ 0 :: rest := hsplit.symm.trans hR'
    rw [hsplit] at hnd
    have h0_not_xs : 0 ∉ xs := fun h => (List.nodup_append.mp hnd).2.2 0 h 0 (List.mem_cons_self ..) rfl
    have hnd' : (xs' ++ 0 :: rest).Nodup := heq ▸ hnd
    have h0_not_xs' : 0 ∉ xs' := fun h => (List.nodup_append.mp hnd').2.2 0 h 0 (List.mem_cons_self ..) rfl
    have hlen_eq : xs.length = xs'.length := by
      by_cases hlt : xs.length < xs'.length
      · exfalso
        have hdrop : 0 :: post = xs'.drop xs.length ++ 0 :: rest := by
          have hd := congrArg (List.drop xs.length) heq
          rw [List.drop_left, List.drop_append_of_le_length (by omega)] at hd; exact hd
        have hne : xs'.drop xs.length ≠ [] := by
          intro hn0; have := List.length_drop (l := xs') (i := xs.length); rw [hn0] at this; simp at this; omega
        cases hda : xs'.drop xs.length with
        | nil => exact hne hda
        | cons x xt =>
          rw [hda, List.cons_append] at hdrop; cases hdrop
          have : 0 ∈ xs' := by
            have := List.take_append_drop xs.length xs'
            rw [← this, hda]; exact List.mem_append_right _ (List.mem_cons_self ..)
          exact h0_not_xs' this
      · by_cases hgt : xs'.length < xs.length
        · exfalso
          have hdrop : xs.drop xs'.length ++ 0 :: post = 0 :: rest := by
            have hd := congrArg (List.drop xs'.length) heq
            rw [List.drop_append_of_le_length (by omega), List.drop_left] at hd; exact hd
          have hne : xs.drop xs'.length ≠ [] := by
            intro hn0; have := List.length_drop (l := xs) (i := xs'.length); rw [hn0] at this; simp at this; omega
          cases hda : xs.drop xs'.length with
          | nil => exact hne hda
          | cons x xt =>
            rw [hda, List.cons_append] at hdrop; cases hdrop
            have : 0 ∈ xs := by
              have := List.take_append_drop xs'.length xs
              rw [← this, hda]; exact List.mem_append_right _ (List.mem_cons_self ..)
            exact h0_not_xs this
        · omega
    have ⟨h1, h2⟩ := List.append_inj heq hlen_eq
    rw [h1, (List.cons.inj h2).2]
    exact hrot'

/-! ### Part 3: Building Concrete Pieces from `qsFwd` and `brk` -/

theorem idxOfNatAux_of_split {pre post : List Nat} {x base : Nat}
    (hnd : (pre ++ x :: post).Nodup) :
    idxOfNatAux base (pre ++ x :: post) x = some (base + pre.length) := by
  induction pre generalizing base with
  | nil =>
    simp only [List.nil_append, idxOfNatAux, List.length_nil, Nat.add_zero]
    simp
  | cons y tl ih =>
    simp only [List.cons_append] at hnd ⊢
    rcases List.nodup_cons.mp hnd with ⟨hy_not, hnd'⟩
    have hne : y ≠ x := fun h => hy_not (by simp [h])
    have hbf : Nat.beq y x = false := (natBeq_false_iff y x).mpr hne
    simp only [idxOfNatAux, hbf, Bool.false_eq_true, ↓reduceIte, ih hnd', List.length_cons]
    congr 1; omega

theorem idxOfNat_of_split {pre post : List Nat} {x : Nat}
    (hnd : (pre ++ x :: post).Nodup) :
    idxOfNat (pre ++ x :: post) x = some pre.length := by
  simpa [idxOfNat] using idxOfNatAux_of_split (base := 0) hnd

def startKeys : Nat → List (List Nat × List Nat) → List Nat
  | _, [] => []
  | base, (_, c) :: rest => base :: startKeys (base + c.length) rest

def chunkOfList : Nat → List (List Nat × List Nat) → Nat → List Nat
  | _, [], _ => []
  | base, (Q, c) :: rest, k => if k = base then Q else chunkOfList (base + c.length) rest k

theorem startKeys_length (base : Nat) (qs : List (List Nat × List Nat)) :
    (startKeys base qs).length = qs.length := by
  induction qs generalizing base with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨Q, c⟩; simp [startKeys, ih]

theorem startKeys_ge (base : Nat) (qs : List (List Nat × List Nat)) :
    ∀ k ∈ startKeys base qs, base ≤ k := by
  induction qs generalizing base with
  | nil => intro k hk; cases hk
  | cons p rest ih =>
    rcases p with ⟨Q, c⟩
    intro k hk
    cases hk with
    | head => exact Nat.le_refl _
    | tail _ hm => have := ih (base + c.length) k hm; omega

theorem startKeys_strictlySorted (base : Nat) (qs : List (List Nat × List Nat))
    (hpos : ∀ p ∈ qs, 1 ≤ p.2.length) :
    StrictlySorted (startKeys base qs) := by
  induction qs generalizing base with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨Q, c⟩
    have hc : 1 ≤ c.length := hpos (Q, c) (List.mem_cons_self ..)
    have hrest := ih (base + c.length) (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    cases rest with
    | nil => simp [startKeys, StrictlySorted]
    | cons p2 tl =>
      rcases p2 with ⟨Q2, c2⟩
      simp only [startKeys, StrictlySorted] at hrest ⊢
      exact ⟨by omega, hrest⟩

theorem startKeys_flatMap_chunk (base : Nat) (qs : List (List Nat × List Nat))
    (hpos : ∀ p ∈ qs, 1 ≤ p.2.length) :
    (startKeys base qs).flatMap (chunkOfList base qs) = (qs.map Prod.fst).flatten := by
  induction qs generalizing base with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨Q, c⟩
    have hc : 1 ≤ c.length := hpos (Q, c) (List.mem_cons_self ..)
    simp only [startKeys, List.flatMap_cons, chunkOfList, ↓reduceIte, List.map_cons, List.flatten_cons]
    congr 1
    have hagree : ∀ k ∈ startKeys (base + c.length) rest,
        (if k = base then Q else chunkOfList (base + c.length) rest k) =
        chunkOfList (base + c.length) rest k := by
      intro k hk
      have hge := startKeys_ge (base + c.length) rest k hk
      have hne : k ≠ base := by omega
      simp [hne]
    have hfm : List.flatMap (fun k => if k = base then Q else chunkOfList (base + c.length) rest k)
        (startKeys (base + c.length) rest) =
        List.flatMap (chunkOfList (base + c.length) rest) (startKeys (base + c.length) rest) := by
      have haux : ∀ ks : List Nat,
          (∀ k ∈ ks, (if k = base then Q else chunkOfList (base + c.length) rest k) =
                     chunkOfList (base + c.length) rest k) →
          List.flatMap (fun k => if k = base then Q else chunkOfList (base + c.length) rest k) ks =
          List.flatMap (chunkOfList (base + c.length) rest) ks := by
        intro ks
        induction ks with
        | nil => intro _; rfl
        | cons x xs ihx =>
          intro ha
          simp only [List.flatMap_cons, ha x (List.mem_cons_self ..)]
          congr 1; exact ihx (fun y hy => ha y (List.mem_cons_of_mem _ hy))
      exact haux _ hagree
    rw [hfm]
    exact ih (base + c.length) (fun q hq => hpos q (List.mem_cons_of_mem _ hq))

theorem chunkOfList_of_split {base : Nat} {A B : List (List Nat × List Nat)} {Q c : List Nat}
    (hpos : ∀ p ∈ A, 1 ≤ p.2.length) :
    let pos := base + (A.map Prod.snd).flatten.length
    pos ∈ startKeys base (A ++ (Q, c) :: B) ∧
    chunkOfList base (A ++ (Q, c) :: B) pos = Q := by
  induction A generalizing base with
  | nil => simp [startKeys, chunkOfList]
  | cons p tl ih =>
    rcases p with ⟨Q1, c1⟩
    have hc1 : 1 ≤ c1.length := hpos (Q1, c1) (List.mem_cons_self ..)
    have ⟨hmem, hch⟩ := ih (base := base + c1.length) (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    have hpos_eq : base + (((Q1, c1) :: tl).map Prod.snd).flatten.length =
        (base + c1.length) + (tl.map Prod.snd).flatten.length := by simp; omega
    have hne : base + (((Q1, c1) :: tl).map Prod.snd).flatten.length ≠ base := by omega
    refine ⟨?_, ?_⟩
    · simp only [List.cons_append, startKeys, hpos_eq]
      exact List.mem_cons_of_mem _ hmem
    · dsimp only
      rw [List.cons_append, chunkOfList, if_neg hne, hpos_eq]
      exact hch

theorem checkOrientWords_get {ts : List SymTok} {cycOrd : List Nat} {maxFlips : Nat}
    {brk0 : Nat} {ws : List (List Nat)}
    (hchk : checkOrientWords ts cycOrd maxFlips brk0 ws = true) :
    ∀ brk, brk0 ≤ brk → brk < cycOrd.length →
      ∃ pat w, rawPiecesForBreak ts cycOrd brk = some pat ∧ checkPieceWord pat w maxFlips = true := by
  induction ws generalizing brk0 with
  | nil =>
    intro brk hge hlt
    simp only [checkOrientWords, natBeq_true_iff] at hchk
    omega
  | cons w rest ih =>
    intro brk hge hlt
    simp only [checkOrientWords] at hchk
    cases hr : rawPiecesForBreak ts cycOrd brk0 with
    | none => rw [hr] at hchk; cases hchk
    | some pat =>
      rw [hr] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases heq : brk = brk0
      · subst heq; exact ⟨pat, w, hr, hchk.1⟩
      · exact ih hchk.2 brk (by omega) hlt

theorem length_tokenIds_ge_three {n : Nat} {pi : List Nat} {st : SymState}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (h2 : 2 ≤ (maximalRuns n pi).length)
    (r : Realization n pi st) (hge : AllGapsEmpty st.tokens r.segs) :
    3 ≤ (tokenIds st.tokens).length := by
  -- Every singleton contributes 1 to `tokenIds` and 1 element to `pi`;
  -- every block contributes 2 to `tokenIds`.
  -- If `(tokenIds st.tokens).length ≤ 2`, either there is ≤ 1 block (contradicting `m ≥ 2`)
  -- or 2 singletons (whose flatten has length 2 < 4 = n, contradicting `IsPerm n pi`)!
  have h1 : ∀ ts ss, SegsMatch r.env ts ss → AllGapsEmpty ts ss →
      (tokenIds ts).length ≤ 2 →
      ss.flatten.length ≤ 1 ∨ ss.flatten.flatten.length ≤ 2 := by
    intro ts ss hm hgap hlen
    induction ts generalizing ss with
    | nil =>
      cases ss with | nil => left; simp | cons _ _ => exact False.elim hm
    | cons t rest ih =>
      cases ss with
      | nil => exact False.elim hm
      | cons s srest =>
        cases t with
        | gap =>
          rcases hgap with ⟨rfl, hgr⟩
          simpa using ih srest hm.2 hgr hlen
        | sing a =>
          rcases hm with ⟨rfl, hmr⟩
          simp only [tokenIds, List.length_cons] at hlen
          -- `tokenIds rest` has length ≤ 1!
          have hrest_sub : ∀ ts2 ss2, SegsMatch r.env ts2 ss2 → AllGapsEmpty ts2 ss2 →
              (tokenIds ts2).length ≤ 1 → ss2.flatten.flatten.length ≤ 1 := by
            intro ts2 ss2 hm2 hg2 hl2
            induction ts2 generalizing ss2 with
            | nil => cases ss2 with | nil => simp | cons _ _ => exact False.elim hm2
            | cons t2 r2 ih2 =>
              cases ss2 with
              | nil => exact False.elim hm2
              | cons s2 sr2 =>
                cases t2 with
                | gap => rcases hg2 with ⟨rfl, hgr2⟩; simpa using ih2 sr2 hm2.2 hgr2 hl2
                | sing b =>
                  rcases hm2 with ⟨rfl, hmr2⟩
                  simp only [tokenIds, List.length_cons] at hl2
                  have h0 : ∀ ts3 ss3, SegsMatch r.env ts3 ss3 → AllGapsEmpty ts3 ss3 →
                      (tokenIds ts3).length = 0 → ss3.flatten = [] := by
                    intro ts3 ss3 hm3 hg3 hl3
                    induction ts3 generalizing ss3 with
                    | nil => cases ss3 with | nil => rfl | cons _ _ => exact False.elim hm3
                    | cons t3 r3 ih3 =>
                      cases ss3 with
                      | nil => exact False.elim hm3
                      | cons s3 sr3 =>
                        cases t3 with
                        | gap => rcases hg3 with ⟨rfl, hgr3⟩; simpa using ih3 sr3 hm3.2 hgr3 hl3
                        | sing _ => simp [tokenIds] at hl3
                        | blk _ _ => simp [tokenIds] at hl3
                  have hnil := h0 r2 sr2 hmr2 hg2 (by omega)
                  simp [hnil]
                | blk _ _ => simp [tokenIds] at hl2
          have hle1 := hrest_sub rest srest hmr hgap (by omega)
          right
          simp only [List.flatten_cons, List.singleton_append, List.length_cons]
          omega
        | blk l u =>
          rcases hm with ⟨⟨mid, rfl⟩, hmr⟩
          simp only [tokenIds, List.length_cons] at hlen
          have h0 : ∀ ts3 ss3, SegsMatch r.env ts3 ss3 → AllGapsEmpty ts3 ss3 →
              (tokenIds ts3).length = 0 → ss3.flatten = [] := by
            intro ts3 ss3 hm3 hg3 hl3
            induction ts3 generalizing ss3 with
            | nil => cases ss3 with | nil => rfl | cons _ _ => exact False.elim hm3
            | cons t3 r3 ih3 =>
              cases ss3 with
              | nil => exact False.elim hm3
              | cons s3 sr3 =>
                cases t3 with
                | gap => rcases hg3 with ⟨rfl, hgr3⟩; simpa using ih3 sr3 hm3.2 hgr3 hl3
                | sing _ => simp [tokenIds] at hl3
                | blk _ _ => simp [tokenIds] at hl3
          have hnil := h0 rest srest hmr hgap (by omega)
          left; simp [hnil]
  by_cases hlt : (tokenIds st.tokens).length ≤ 2
  · exfalso
    rcases h1 st.tokens r.segs r.hmatch hge hlt with hm1 | hlen2
    · rw [r.hruns] at hm1; omega
    · rw [r.hruns, maximalRuns_flatten, isPerm_length hperm] at hlen2; omega
  · omega

/-- Build concrete pieces for Subcase A (unsplit `qsRot`, `lin = (qsRot.map Prod.snd).flatten`). -/
theorem build_pieces_unsplit {env : Nat → Nat}
    {qsRot : List (List Nat × List Nat)} {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss) (hge : AllGapsEmpty ts ss)
    (hnd_ids : (tokenIds ts).Nodup)
    (hlin_nd : ((qsRot.map Prod.snd).flatten).Nodup)
    (hpos : ∀ p ∈ qsRot, 1 ≤ p.2.length)
    (hmem_sub : ∀ p ∈ (initChainSegs ts ss).flatten, p ∈ qsRot ∨ revAtomPair p ∈ qsRot) :
    let lin := (qsRot.map Prod.snd).flatten
    let L := lin.length
    ∃ pat pieces,
      rawPiecesAux lin L ts = some pat ∧
      pieces.map (fun p => p.2) = pat ∧
      PiecesValid (chunkOfList 0 qsRot) pieces ∧
      (pieces.map Prod.fst).flatten = ss.flatten.flatten ∧
      (pieces.map (fun p => p.2.1)).Nodup ∧
      (∀ k ∈ pieces.map (fun p => p.2.1), k ∈ startKeys 0 qsRot) ∧
      pieces.length = numTracked ts := by
  let lin := (qsRot.map Prod.snd).flatten
  let L := lin.length
  -- Helper: from `(Q, c) ∈ qsRot`, split `qsRot = A ++ (Q, c) :: B`!
  have hmem_key : ∀ (Q c : List Nat), (Q, c) ∈ qsRot →
      ∃ pos, pos ∈ startKeys 0 qsRot ∧ chunkOfList 0 qsRot pos = Q ∧
        (∀ a, c = [a] → idxOfNat lin a = some pos) ∧
        (∀ u v, c = [u, v] → idxOfNat lin u = some pos ∧ idxOfNat lin v = some (pos + 1)) := by
    intro Q c hqc
    rcases List.append_of_mem hqc with ⟨A, B, hqs_eq⟩
    have hposA : ∀ p ∈ A, 1 ≤ p.2.length := fun p hp => hpos p (by rw [hqs_eq]; exact List.mem_append_left _ hp)
    have ⟨hkin, hch⟩ := chunkOfList_of_split (base := 0) (B := B) (Q := Q) (c := c) hposA
    rw [← hqs_eq, Nat.zero_add] at hkin hch
    refine ⟨(A.map Prod.snd).flatten.length, hkin, hch, ?_, ?_⟩
    · intro a hc
      have hlin_sp : lin = (A.map Prod.snd).flatten ++ a :: (B.map Prod.snd).flatten := by
        dsimp only [lin]; rw [hqs_eq]; simp [hc]
      have hnd_sp : ((A.map Prod.snd).flatten ++ a :: (B.map Prod.snd).flatten).Nodup := hlin_sp ▸ hlin_nd
      rw [hlin_sp]; exact idxOfNat_of_split hnd_sp
    · intro u v hc
      have hlin_sp1 : lin = (A.map Prod.snd).flatten ++ u :: (v :: (B.map Prod.snd).flatten) := by
        dsimp only [lin]; rw [hqs_eq]; simp [hc]
      have hlin_sp2 : lin = ((A.map Prod.snd).flatten ++ [u]) ++ v :: (B.map Prod.snd).flatten := by
        simpa [List.append_assoc] using hlin_sp1
      have hnd1 : ((A.map Prod.snd).flatten ++ u :: (v :: (B.map Prod.snd).flatten)).Nodup := hlin_sp1 ▸ hlin_nd
      have hnd2 : (((A.map Prod.snd).flatten ++ [u]) ++ v :: (B.map Prod.snd).flatten).Nodup := hlin_sp2 ▸ hlin_nd
      refine ⟨?_, ?_⟩
      · rw [hlin_sp1]; exact idxOfNat_of_split hnd1
      · rw [hlin_sp2]; simpa using idxOfNat_of_split hnd2
  -- Key-injectivity helper: distinct endpoints in `lin` have distinct `idxOfNat`!
  have hidx_inj : ∀ {x y p : Nat}, idxOfNat lin x = some p → idxOfNat lin y = some p → x = y := by
    have haux : ∀ (base : Nat) (xs : List Nat) (x y p : Nat),
        idxOfNatAux base xs x = some p → idxOfNatAux base xs y = some p → x = y := by
      intro base xs
      induction xs generalizing base with
      | nil => intro x y p hx _; simp [idxOfNatAux] at hx
      | cons a rest ih =>
        intro x y p hx hy
        simp only [idxOfNatAux] at hx hy
        by_cases hax : Nat.beq a x = true <;> by_cases hay : Nat.beq a y = true
        · rw [← (natBeq_true_iff a x).mp hax, ← (natBeq_true_iff a y).mp hay]
        · exfalso
          have hf : Nat.beq a y = false := by cases h : Nat.beq a y with | false => rfl | true => exact False.elim (hay h)
          simp only [hax, ↓reduceIte, Option.some.injEq] at hx
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hy
          have hge : ∀ (b : Nat) (ys : List Nat) (z q : Nat), idxOfNatAux b ys z = some q → b ≤ q := by
            intro b ys; induction ys generalizing b with
            | nil => intro _ _ h; cases h
            | cons c cs ihc =>
              intro z q h; simp only [idxOfNatAux] at h
              split at h
              · cases h; exact Nat.le_refl _
              · have := ihc (b + 1) z q h; omega
          have := hge (base + 1) rest y p hy; omega
        · exfalso
          have hf : Nat.beq a x = false := by cases h : Nat.beq a x with | false => rfl | true => exact False.elim (hax h)
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hx
          simp only [hay, ↓reduceIte, Option.some.injEq] at hy
          have hge : ∀ (b : Nat) (ys : List Nat) (z q : Nat), idxOfNatAux b ys z = some q → b ≤ q := by
            intro b ys; induction ys generalizing b with
            | nil => intro _ _ h; cases h
            | cons c cs ihc =>
              intro z q h; simp only [idxOfNatAux] at h
              split at h
              · cases h; exact Nat.le_refl _
              · have := ihc (b + 1) z q h; omega
          have := hge (base + 1) rest x p hx; omega
        · have hfx : Nat.beq a x = false := by cases h : Nat.beq a x with | false => rfl | true => exact False.elim (hax h)
          have hfy : Nat.beq a y = false := by cases h : Nat.beq a y with | false => rfl | true => exact False.elim (hay h)
          simp only [hfx, hfy, Bool.false_eq_true, ↓reduceIte] at hx hy
          exact ih (base + 1) x y p hx hy
    intro x y p hx hy
    exact haux 0 lin x y p hx hy
  -- Stronger inductive statement also tracking that every emitted key `k` is `idxOfNat lin ep` for some `ep ∈ tokenIds ts`!
  suffices hstrong :
      ∃ pat pieces,
        rawPiecesAux lin L ts = some pat ∧
        pieces.map (fun p => p.2) = pat ∧
        PiecesValid (chunkOfList 0 qsRot) pieces ∧
        (pieces.map Prod.fst).flatten = ss.flatten.flatten ∧
        (pieces.map (fun p => p.2.1)).Nodup ∧
        (∀ k ∈ pieces.map (fun p => p.2.1), ∃ ep ∈ tokenIds ts, idxOfNat lin ep = some k) ∧
        (∀ k ∈ pieces.map (fun p => p.2.1), k ∈ startKeys 0 qsRot) ∧
        pieces.length = numTracked ts by
    rcases hstrong with ⟨pat, pieces, h1, h2, h3, h4, h5, _, h7, h8⟩
    exact ⟨pat, pieces, h1, h2, h3, h4, h5, h7, h8⟩
  induction ts generalizing ss with
  | nil =>
    cases ss with
    | nil => exact ⟨[], [], rfl, rfl, fun _ h => False.elim (by cases h), rfl, List.nodup_nil, fun _ h => False.elim (by cases h), fun _ h => False.elim (by cases h), rfl⟩
    | cons _ _ => exact False.elim hmatch
  | cons t rest ih =>
    cases ss with
    | nil => exact False.elim hmatch
    | cons s srest =>
      cases t with
      | gap =>
        rcases hge with ⟨rfl, hgr⟩
        have hsub' : ∀ p ∈ (initChainSegs rest srest).flatten, p ∈ qsRot ∨ revAtomPair p ∈ qsRot :=
          fun p hp => hmem_sub p (by simp [initChainSegs, hp])
        rcases ih hmatch.2 hgr hnd_ids hsub' with ⟨pat, pieces, h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨pat, pieces, by simpa [rawPiecesAux] using h1, h2, h3, by simpa using h4, h5, h6, h7, h8⟩
      | sing a =>
        simp only [SegsMatch, TokMatches] at hmatch
        rcases hmatch with ⟨rfl, hmr⟩
        rcases List.nodup_cons.mp hnd_ids with ⟨ha_not, hnd_r⟩
        have hsub' : ∀ p ∈ (initChainSegs rest srest).flatten, p ∈ qsRot ∨ revAtomPair p ∈ qsRot :=
          fun p hp => hmem_sub p (by simp [initChainSegs, hp])
        rcases ih hmr hge hnd_r hsub' with ⟨pat, pieces, h1, h2, h3, h4, h5, h6, h7, h8⟩
        have ha_mem : ([env a], [a]) ∈ qsRot := by
          rcases hmem_sub ([env a], [a]) (by simp [initChainSegs]) with h | h
          · exact h
          · simpa [revAtomPair] using h
        rcases hmem_key [env a] [a] ha_mem with ⟨pos, hpos_k, hch_a, hidx_a, _⟩
        have hidx := hidx_a a rfl
        have hpos_not : pos ∉ pieces.map (fun p => p.2.1) := by
          intro hm
          rcases h6 pos hm with ⟨ep, hep_in, hep_idx⟩
          have : a = ep := hidx_inj hidx hep_idx
          exact ha_not (this ▸ hep_in)
        refine ⟨(pos, .zero) :: pat, ([env a], pos, .zero) :: pieces, ?_, by simp [h2], ?_, by simp [h4],
                List.nodup_cons.mpr ⟨hpos_not, h5⟩, ?_, ?_, by simp [numTracked, h8, Nat.add_comm]⟩
        · simp [rawPiecesAux, hidx, h1]
        · intro p hp
          cases hp with
          | head => exact ⟨fun _ => rfl, by simpa [orientSeg] using hch_a.symm⟩
          | tail _ hm => exact h3 p hm
        · intro k hk
          cases hk with
          | head => exact ⟨a, by simp [tokenIds], hidx⟩
          | tail _ hm => rcases h6 k hm with ⟨ep, hep, hi⟩; exact ⟨ep, by simp [tokenIds, hep], hi⟩
        · intro k hk
          cases hk with
          | head => exact hpos_k
          | tail _ hm => exact h7 k hm
      | blk l u =>
        rcases hmatch with ⟨⟨mid, rfl⟩, hmr⟩
        rcases List.nodup_cons.mp hnd_ids with ⟨hl_not, hnd_u⟩
        rcases List.nodup_cons.mp hnd_u with ⟨hu_not, hnd_r⟩
        have hsub' : ∀ p ∈ (initChainSegs rest srest).flatten, p ∈ qsRot ∨ revAtomPair p ∈ qsRot :=
          fun p hp => hmem_sub p (by simp [initChainSegs, hp])
        rcases ih hmr hge hnd_r hsub' with ⟨pat, pieces, h1, h2, h3, h4, h5, h6, h7, h8⟩
        let blkRun := env l :: mid ++ [env u]
        rcases hmem_sub (blkRun, [l, u]) (by simp [initChainSegs, blkRun]) with hfwd_in | hrev_in
        · rcases hmem_key blkRun [l, u] hfwd_in with ⟨pos, hpos_k, hch_b, _, hidx_b⟩
          have ⟨hidx_l, hidx_u⟩ := hidx_b l u rfl
          have hpos_not : pos ∉ pieces.map (fun p => p.2.1) := by
            intro hm
            rcases h6 pos hm with ⟨ep, hep_in, hep_idx⟩
            have : l = ep := hidx_inj hidx_l hep_idx
            exact hl_not (by simp [this, hep_in])
          refine ⟨(pos, .pos) :: pat, (blkRun, pos, .pos) :: pieces, ?_, by simp [h2], ?_, by simp [blkRun, h4],
                  List.nodup_cons.mpr ⟨hpos_not, h5⟩, ?_, ?_, by simp [numTracked, h8, Nat.add_comm]⟩
          · simp [rawPiecesAux, hidx_l, hidx_u, h1]
          · intro p hp
            cases hp with
            | head => exact ⟨fun h => (by cases h), by simpa [orientSeg] using hch_b.symm⟩
            | tail _ hm => exact h3 p hm
          · intro k hk
            cases hk with
            | head => exact ⟨l, by simp [tokenIds], hidx_l⟩
            | tail _ hm => rcases h6 k hm with ⟨ep, hep, hi⟩; exact ⟨ep, by simp [tokenIds, hep], hi⟩
          · intro k hk
            cases hk with
            | head => exact hpos_k
            | tail _ hm => exact h7 k hm
        · have hrev_in' : (blkRun.reverse, [u, l]) ∈ qsRot := by simpa [revAtomPair] using hrev_in
          rcases hmem_key blkRun.reverse [u, l] hrev_in' with ⟨pos, hpos_k, hch_b, _, hidx_b⟩
          have ⟨hidx_u, hidx_l⟩ := hidx_b u l rfl
          have hpos_not : pos ∉ pieces.map (fun p => p.2.1) := by
            intro hm
            rcases h6 pos hm with ⟨ep, hep_in, hep_idx⟩
            have : u = ep := hidx_inj hidx_u hep_idx
            exact hu_not (this ▸ hep_in)
          have hbf : Nat.beq pos (pos + 1 + 1) = false := (natBeq_false_iff _ _).mpr (by omega)
          refine ⟨(pos, .neg) :: pat, (blkRun, pos, .neg) :: pieces, ?_, by simp [h2], ?_, by simp [blkRun, h4],
                  List.nodup_cons.mpr ⟨hpos_not, h5⟩, ?_, ?_, by simp [numTracked, h8, Nat.add_comm]⟩
          · simp [rawPiecesAux, hidx_l, hidx_u, h1, hbf]
          · intro p hp
            cases hp with
            | head => exact ⟨fun h => (by cases h), by simpa [orientSeg] using hch_b.symm⟩
            | tail _ hm => exact h3 p hm
          · intro k hk
            cases hk with
            | head => exact ⟨u, by simp [tokenIds], hidx_u⟩
            | tail _ hm => rcases h6 k hm with ⟨ep, hep, hi⟩; exact ⟨ep, by simp [tokenIds, hep], hi⟩
          · intro k hk
            cases hk with
            | head => exact hpos_k
            | tail _ hm => exact h7 k hm

/-- Build concrete pieces for Subcase B (split block `(qA ++ qB, [eL, eR])` at wraparound!). -/
theorem build_pieces_split {env : Nat → Nat}
    {qsMid : List (List Nat × List Nat)} {qA qB : List Nat} {eL eR : Nat}
    {ts : List SymTok} {ss : List (List (List Nat))}
    (hmatch : SegsMatch env ts ss) (hge : AllGapsEmpty ts ss)
    (hnd_ids : (tokenIds ts).Nodup)
    (hqsP_nd : (((qB, [eR]) :: (qsMid ++ [(qA, [eL])])).map Prod.snd |>.flatten).Nodup)
    (hL3 : 3 ≤ (((qB, [eR]) :: (qsMid ++ [(qA, [eL])])).map Prod.snd |>.flatten).length)
    (hpos : ∀ p ∈ qsMid, 1 ≤ p.2.length)
    (hmem_sub : ∀ p ∈ (initChainSegs ts ss).flatten,
      p ∈ ((qA ++ qB, [eL, eR]) :: qsMid) ∨ revAtomPair p ∈ ((qA ++ qB, [eL, eR]) :: qsMid))
    (hsplit_in : (qA ++ qB, [eL, eR]) ∈ (initChainSegs ts ss).flatten ∨
                 revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs ts ss).flatten) :
    let qsPieces := (qB, [eR]) :: (qsMid ++ [(qA, [eL])])
    let lin := (qsPieces.map Prod.snd).flatten
    let L := lin.length
    ∃ pat pieces,
      rawPiecesAux lin L ts = some pat ∧
      pieces.map (fun p => p.2) = pat ∧
      PiecesValid (chunkOfList 0 qsPieces) pieces ∧
      (pieces.map Prod.fst).flatten = ss.flatten.flatten ∧
      (pieces.map (fun p => p.2.1)).Nodup ∧
      (∀ k ∈ pieces.map (fun p => p.2.1), k ∈ startKeys 0 qsPieces) ∧
      pieces.length = numTracked ts + 1 := by
  let qsPieces := (qB, [eR]) :: (qsMid ++ [(qA, [eL])])
  let lin := (qsPieces.map Prod.snd).flatten
  let L := lin.length
  have hposP : ∀ p ∈ qsPieces, 1 ≤ p.2.length := by
    intro p hp
    dsimp only [qsPieces] at hp
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
    rcases hp with h | hm | h
    · rw [h]; simp
    · exact hpos p hm
    · rw [h]; simp
  have hlin_eq : lin = eR :: ((qsMid.map Prod.snd).flatten ++ [eL]) := by
    dsimp only [lin, qsPieces]; simp
  have hL_eq : L = (qsMid.map Prod.snd).flatten.length + 2 := by
    dsimp only [L]; rw [hlin_eq]; simp
  have hidx_eR : idxOfNat lin eR = some 0 := by
    have hsp : lin = [] ++ eR :: ((qsMid.map Prod.snd).flatten ++ [eL]) := by simpa using hlin_eq
    have hnd : ([] ++ eR :: ((qsMid.map Prod.snd).flatten ++ [eL])).Nodup := hsp ▸ hqsP_nd
    rw [hsp]; exact idxOfNat_of_split hnd
  have hidx_eL : idxOfNat lin eL = some ((qsMid.map Prod.snd).flatten.length + 1) := by
    have hsp : lin = (eR :: (qsMid.map Prod.snd).flatten) ++ eL :: [] := by
      rw [hlin_eq]; simp
    have hnd : ((eR :: (qsMid.map Prod.snd).flatten) ++ eL :: []).Nodup := hsp ▸ hqsP_nd
    rw [hsp]; simpa using idxOfNat_of_split hnd
  have hch_0 : 0 ∈ startKeys 0 qsPieces ∧ chunkOfList 0 qsPieces 0 = qB := by
    exact ⟨by simp [qsPieces, startKeys], by simp [qsPieces, chunkOfList]⟩
  have hch_last : (qsMid.map Prod.snd).flatten.length + 1 ∈ startKeys 0 qsPieces ∧
      chunkOfList 0 qsPieces ((qsMid.map Prod.snd).flatten.length + 1) = qA := by
    have hsp : qsPieces = ((qB, [eR]) :: qsMid) ++ (qA, [eL]) :: [] := by simp [qsPieces]
    have hpos_pre : ∀ p ∈ ((qB, [eR]) :: qsMid), 1 ≤ p.2.length := by
      intro p hp; cases hp with | head => simp | tail _ hm => exact hpos p hm
    have ⟨h1, h2⟩ := chunkOfList_of_split (base := 0) (B := []) (Q := qA) (c := [eL]) hpos_pre
    rw [← hsp] at h1 h2
    have hlen_p : 0 + ((((qB, [eR]) :: qsMid).map Prod.snd).flatten).length =
        (qsMid.map Prod.snd).flatten.length + 1 := by simp [Nat.add_comm]
    rw [hlen_p] at h1 h2
    exact ⟨h1, h2⟩
  have hmem_mid : ∀ (Q c : List Nat), (Q, c) ∈ qsMid →
      ∃ pos, pos ∈ startKeys 0 qsPieces ∧ chunkOfList 0 qsPieces pos = Q ∧
        (∀ a, c = [a] → idxOfNat lin a = some pos) ∧
        (∀ u v, c = [u, v] → idxOfNat lin u = some pos ∧ idxOfNat lin v = some (pos + 1)) := by
    intro Q c hqc
    rcases List.append_of_mem hqc with ⟨A, B, hqs_eq⟩
    have hsp : qsPieces = ((qB, [eR]) :: A) ++ (Q, c) :: (B ++ [(qA, [eL])]) := by
      dsimp only [qsPieces]; rw [hqs_eq]; simp [List.append_assoc]
    have hposA : ∀ p ∈ ((qB, [eR]) :: A), 1 ≤ p.2.length := by
      intro p hp; cases hp with | head => simp | tail _ hm => exact hpos p (by rw [hqs_eq]; exact List.mem_append_left _ hm)
    have ⟨hkin, hch⟩ := chunkOfList_of_split (base := 0) (B := B ++ [(qA, [eL])]) (Q := Q) (c := c) hposA
    rw [← hsp, Nat.zero_add] at hkin hch
    refine ⟨(((qB, [eR]) :: A).map Prod.snd).flatten.length, hkin, hch, ?_, ?_⟩
    · intro a hc
      have hlin_sp : lin = (((qB, [eR]) :: A).map Prod.snd).flatten ++
          a :: ((B ++ [(qA, [eL])]).map Prod.snd).flatten := by
        dsimp only [lin]; rw [hsp]; simp [hc]
      have hnd_sp : ((((qB, [eR]) :: A).map Prod.snd).flatten ++
          a :: ((B ++ [(qA, [eL])]).map Prod.snd).flatten).Nodup := hlin_sp ▸ hqsP_nd
      rw [hlin_sp]; exact idxOfNat_of_split hnd_sp
    · intro u v hc
      have hlin_sp1 : lin = (((qB, [eR]) :: A).map Prod.snd).flatten ++
          u :: (v :: ((B ++ [(qA, [eL])]).map Prod.snd).flatten) := by
        dsimp only [lin]; rw [hsp]; simp [hc]
      have hlin_sp2 : lin = ((((qB, [eR]) :: A).map Prod.snd).flatten ++ [u]) ++
          v :: ((B ++ [(qA, [eL])]).map Prod.snd).flatten := by
        simpa [List.append_assoc] using hlin_sp1
      have hnd1 : ((((qB, [eR]) :: A).map Prod.snd).flatten ++
          u :: (v :: ((B ++ [(qA, [eL])]).map Prod.snd).flatten)).Nodup := hlin_sp1 ▸ hqsP_nd
      have hnd2 : (((((qB, [eR]) :: A).map Prod.snd).flatten ++ [u]) ++
          v :: ((B ++ [(qA, [eL])]).map Prod.snd).flatten).Nodup := hlin_sp2 ▸ hqsP_nd
      refine ⟨?_, ?_⟩
      · rw [hlin_sp1]; exact idxOfNat_of_split hnd1
      · rw [hlin_sp2]; simpa using idxOfNat_of_split hnd2
  have hidx_inj : ∀ {x y p : Nat}, idxOfNat lin x = some p → idxOfNat lin y = some p → x = y := by
    have haux : ∀ (base : Nat) (xs : List Nat) (x y p : Nat),
        idxOfNatAux base xs x = some p → idxOfNatAux base xs y = some p → x = y := by
      intro base xs
      induction xs generalizing base with
      | nil => intro x y p hx _; simp [idxOfNatAux] at hx
      | cons a rest ih =>
        intro x y p hx hy
        simp only [idxOfNatAux] at hx hy
        by_cases hax : Nat.beq a x = true <;> by_cases hay : Nat.beq a y = true
        · rw [← (natBeq_true_iff a x).mp hax, ← (natBeq_true_iff a y).mp hay]
        · exfalso
          have hf : Nat.beq a y = false := by cases h : Nat.beq a y with | false => rfl | true => exact False.elim (hay h)
          simp only [hax, ↓reduceIte, Option.some.injEq] at hx
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hy
          have hge : ∀ (b : Nat) (ys : List Nat) (z q : Nat), idxOfNatAux b ys z = some q → b ≤ q := by
            intro b ys; induction ys generalizing b with
            | nil => intro _ _ h; cases h
            | cons c cs ihc =>
              intro z q h; simp only [idxOfNatAux] at h
              split at h
              · cases h; exact Nat.le_refl _
              · have := ihc (b + 1) z q h; omega
          have := hge (base + 1) rest y p hy; omega
        · exfalso
          have hf : Nat.beq a x = false := by cases h : Nat.beq a x with | false => rfl | true => exact False.elim (hax h)
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hx
          simp only [hay, ↓reduceIte, Option.some.injEq] at hy
          have hge : ∀ (b : Nat) (ys : List Nat) (z q : Nat), idxOfNatAux b ys z = some q → b ≤ q := by
            intro b ys; induction ys generalizing b with
            | nil => intro _ _ h; cases h
            | cons c cs ihc =>
              intro z q h; simp only [idxOfNatAux] at h
              split at h
              · cases h; exact Nat.le_refl _
              · have := ihc (b + 1) z q h; omega
          have := hge (base + 1) rest x p hx; omega
        · have hfx : Nat.beq a x = false := by cases h : Nat.beq a x with | false => rfl | true => exact False.elim (hax h)
          have hfy : Nat.beq a y = false := by cases h : Nat.beq a y with | false => rfl | true => exact False.elim (hay h)
          simp only [hfx, hfy, Bool.false_eq_true, ↓reduceIte] at hx hy
          exact ih (base + 1) x y p hx hy
    intro x y p hx hy
    exact haux 0 lin x y p hx hy
  have hmid_pos_ne : 1 ≤ (qsMid.map Prod.snd).flatten.length := by
    have h1 : L = (qsMid.map Prod.snd).flatten.length + 2 := hL_eq
    dsimp only [L, lin, qsPieces] at h1
    omega
  have heL_ne_eR : eL ≠ eR := by
    intro heq
    have hnd : lin.Nodup := hqsP_nd
    rw [hlin_eq, heq] at hnd
    exact (List.nodup_cons.mp hnd).1 (by simp)
  -- Stronger inductive version parameterized by `hasSplit : Bool`!
  suffices hstrong : ∀ (ts0 : List SymTok) (ss0 : List (List (List Nat))),
      SegsMatch env ts0 ss0 → AllGapsEmpty ts0 ss0 → (tokenIds ts0).Nodup →
      (∀ p ∈ (initChainSegs ts0 ss0).flatten,
        p ∈ ((qA ++ qB, [eL, eR]) :: qsMid) ∨ revAtomPair p ∈ ((qA ++ qB, [eL, eR]) :: qsMid)) →
      ∃ pat pieces,
        rawPiecesAux lin L ts0 = some pat ∧
        pieces.map (fun p => p.2) = pat ∧
        PiecesValid (chunkOfList 0 qsPieces) pieces ∧
        (pieces.map Prod.fst).flatten = ss0.flatten.flatten ∧
        (pieces.map (fun p => p.2.1)).Nodup ∧
        (∀ k ∈ pieces.map (fun p => p.2.1), ∃ ep ∈ tokenIds ts0, idxOfNat lin ep = some k) ∧
        (∀ k ∈ pieces.map (fun p => p.2.1), k ∈ startKeys 0 qsPieces) ∧
        pieces.length = numTracked ts0 +
          (if ((qA ++ qB, [eL, eR]) ∈ (initChainSegs ts0 ss0).flatten ∨
               revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs ts0 ss0).flatten) then 1 else 0) by
    rcases hstrong ts ss hmatch hge hnd_ids hmem_sub with ⟨pat, pieces, h1, h2, h3, h4, h5, _, h7, h8⟩
    simp only [hsplit_in, ↓reduceIte] at h8
    exact ⟨pat, pieces, h1, h2, h3, h4, h5, h7, h8⟩
  intro ts0 ss0
  induction ts0 generalizing ss0 with
  | nil =>
    intro hm _ _ _
    cases ss0 with
    | nil =>
      refine ⟨[], [], rfl, rfl, fun _ h => False.elim (by cases h), rfl, List.nodup_nil,
              fun _ h => False.elim (by cases h), fun _ h => False.elim (by cases h), ?_⟩
      simp [initChainSegs, numTracked]
    | cons _ _ => exact False.elim hm
  | cons t rest ih =>
    intro hm hg hnd hsub
    cases ss0 with
    | nil => exact False.elim hm
    | cons s srest =>
      cases t with
      | gap =>
        rcases hg with ⟨rfl, hgr⟩
        have hsub' : ∀ p ∈ (initChainSegs rest srest).flatten,
            p ∈ ((qA ++ qB, [eL, eR]) :: qsMid) ∨ revAtomPair p ∈ ((qA ++ qB, [eL, eR]) :: qsMid) :=
          fun p hp => hsub p (by simp [initChainSegs, hp])
        rcases ih srest hm.2 hgr hnd hsub' with ⟨pat, pieces, h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨pat, pieces, by simpa [rawPiecesAux] using h1, h2, h3, by simpa using h4, h5, h6, h7,
               by simpa [initChainSegs, numTracked] using h8⟩
      | sing a =>
        simp only [SegsMatch, TokMatches] at hm
        rcases hm with ⟨rfl, hmr⟩
        rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_r⟩
        have hsub' : ∀ p ∈ (initChainSegs rest srest).flatten,
            p ∈ ((qA ++ qB, [eL, eR]) :: qsMid) ∨ revAtomPair p ∈ ((qA ++ qB, [eL, eR]) :: qsMid) :=
          fun p hp => hsub p (by simp [initChainSegs, hp])
        rcases ih srest hmr hg hnd_r hsub' with ⟨pat, pieces, h1, h2, h3, h4, h5, h6, h7, h8⟩
        have ha_mid : ([env a], [a]) ∈ qsMid := by
          rcases hsub ([env a], [a]) (by simp [initChainSegs]) with h | h
          · simp only [List.mem_cons] at h
            rcases h with heq | hm
            · exfalso; have := (Prod.mk.inj heq).2; simp at this
            · exact hm
          · simp only [revAtomPair, List.reverse_singleton, List.mem_cons] at h
            rcases h with heq | hm
            · exfalso; have := (Prod.mk.inj heq).2; simp at this
            · exact hm
        rcases hmem_mid [env a] [a] ha_mid with ⟨pos, hpos_k, hch_a, hidx_a, _⟩
        have hidx := hidx_a a rfl
        have hpos_not : pos ∉ pieces.map (fun p => p.2.1) := by
          intro hmem
          rcases h6 pos hmem with ⟨ep, hep_in, hep_idx⟩
          exact ha_not ((hidx_inj hidx hep_idx) ▸ hep_in)
        have hiff_sp : ((qA ++ qB, [eL, eR]) ∈ (initChainSegs (.sing a :: rest) ([[env a]] :: srest)).flatten ∨
            revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs (.sing a :: rest) ([[env a]] :: srest)).flatten) ↔
            ((qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten ∨
            revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten) := by
          simp [initChainSegs, revAtomPair]
        refine ⟨(pos, .zero) :: pat, ([env a], pos, .zero) :: pieces, ?_, by simp [h2], ?_, by simp [h4],
                List.nodup_cons.mpr ⟨hpos_not, h5⟩, ?_, ?_, ?_⟩
        · simp [rawPiecesAux, hidx, h1]
        · intro p hp; cases hp with
          | head => exact ⟨fun _ => rfl, by simpa [orientSeg] using hch_a.symm⟩
          | tail _ hmp => exact h3 p hmp
        · intro k hk; cases hk with
          | head => exact ⟨a, by simp [tokenIds], hidx⟩
          | tail _ hmk => rcases h6 k hmk with ⟨ep, hep, hi⟩; exact ⟨ep, by simp [tokenIds, hep], hi⟩
        · intro k hk; cases hk with | head => exact hpos_k | tail _ hmk => exact h7 k hmk
        · simp only [List.length_cons, numTracked, h8]
          by_cases hsp_r : (qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten ∨
              revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten
          · have hsp_c := hiff_sp.mpr hsp_r
            simp only [hsp_r, hsp_c, ↓reduceIte]; omega
          · have hsp_c : ¬ ((qA ++ qB, [eL, eR]) ∈ (initChainSegs (.sing a :: rest) ([[env a]] :: srest)).flatten ∨
                revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs (.sing a :: rest) ([[env a]] :: srest)).flatten) :=
              fun h => hsp_r (hiff_sp.mp h)
            simp only [hsp_r, hsp_c, ↓reduceIte]; omega
      | blk l u =>
        rcases hm with ⟨⟨mid, rfl⟩, hmr⟩
        rcases List.nodup_cons.mp hnd with ⟨hl_not, hnd_u⟩
        rcases List.nodup_cons.mp hnd_u with ⟨hu_not, hnd_r⟩
        have hsub' : ∀ p ∈ (initChainSegs rest srest).flatten,
            p ∈ ((qA ++ qB, [eL, eR]) :: qsMid) ∨ revAtomPair p ∈ ((qA ++ qB, [eL, eR]) :: qsMid) :=
          fun p hp => hsub p (by simp [initChainSegs, hp])
        rcases ih srest hmr hg hnd_r hsub' with ⟨pat, pieces, h1, h2, h3, h4, h5, h6, h7, h8⟩
        let blkRun := env l :: mid ++ [env u]
        have hmem_rest_ids : ∀ p ∈ (initChainSegs rest srest).flatten, ∀ x ∈ p.2, x ∈ tokenIds rest := by
          have hids : ∀ ts1 ss1, SegsMatch env ts1 ss1 → AllGapsEmpty ts1 ss1 →
              ((initChainSegs ts1 ss1).flatten.map Prod.snd).flatten = tokenIds ts1 := by
            intro ts1
            induction ts1 with
            | nil => intro ss1 hm1 _; cases ss1 with | nil => rfl | cons _ _ => exact False.elim hm1
            | cons t0 r0 ih0 =>
              intro ss1 hm1 hg1
              cases ss1 with
              | nil => exact False.elim hm1
              | cons s0 sr0 =>
                cases t0 with
                | gap => rcases hg1 with ⟨rfl, hgr⟩; simpa [initChainSegs] using ih0 sr0 hm1.2 hgr
                | sing a0 => rcases hm1 with ⟨rfl, hmr0⟩; simpa [initChainSegs, tokenIds] using ih0 sr0 hmr0 hg1
                | blk l0 u0 => rcases hm1 with ⟨⟨_, rfl⟩, hmr0⟩; simpa [initChainSegs, tokenIds] using ih0 sr0 hmr0 hg1
          intro p hp x hx
          rw [← hids rest srest hmr hg]
          exact List.mem_flatten.mpr ⟨p.2, List.mem_map_of_mem (f := Prod.snd) hp, hx⟩
        rcases hsub (blkRun, [l, u]) (by simp [initChainSegs, blkRun]) with hfwd_in | hrev_in
        · simp only [List.mem_cons] at hfwd_in
          rcases hfwd_in with hfwd_eq | hfwd_mid
          · -- Forward split block! `blkRun = qA ++ qB`, `l = eL`, `u = eR`!
            have hrun_eq : blkRun = qA ++ qB := (Prod.mk.inj hfwd_eq).1
            have hl_eq : l = eL := (List.cons.inj (Prod.mk.inj hfwd_eq).2).1
            have hu_eq : u = eR := (List.cons.inj (List.cons.inj (Prod.mk.inj hfwd_eq).2).2).1
            subst l; subst u
            have hsp_not_rest : ¬ ((qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten ∨
                revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten) := by
              rintro (h | h)
              · exact hl_not (List.mem_cons_of_mem _ (hmem_rest_ids _ h eL (by simp)))
              · exact hl_not (List.mem_cons_of_mem _ (hmem_rest_ids _ h eL (by simp [revAtomPair])))
            have hsp_cur : (qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk eL eR :: rest) ([env eL :: mid ++ [env eR]] :: srest)).flatten ∨
                revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk eL eR :: rest) ([env eL :: mid ++ [env eR]] :: srest)).flatten :=
              Or.inl (by simp [initChainSegs, show env eL :: mid ++ [env eR] = qA ++ qB from hrun_eq])
            let pL := (qsMid.map Prod.snd).flatten.length + 1
            have hpL_not : pL ∉ pieces.map (fun p => p.2.1) := by
              intro hm; rcases h6 pL hm with ⟨ep, hep, hi⟩
              exact hl_not (List.mem_cons_of_mem _ ((hidx_inj hidx_eL hi) ▸ hep))
            have hp0_not : 0 ∉ pieces.map (fun p => p.2.1) := by
              intro hm; rcases h6 0 hm with ⟨ep, hep, hi⟩
              exact hu_not ((hidx_inj hidx_eR hi) ▸ hep)
            have hpL_ne0 : pL ≠ 0 := by omega
            have hsum_pos : (List.map (List.length ∘ Prod.snd) qsMid).sum ≠ 0 := by
              have := List.length_flatten (L := qsMid.map Prod.snd)
              simp only [List.map_map] at this; omega
            have hsum_L : (List.map (List.length ∘ Prod.snd) qsMid).sum + 1 + 1 = L := by
              have := List.length_flatten (L := qsMid.map Prod.snd)
              simp only [List.map_map] at this; omega
            have h0neL : 0 ≠ L := by omega
            refine ⟨(pL, .pos) :: (0, .pos) :: pat, (qA, pL, .pos) :: (qB, 0, .pos) :: pieces,
              ?_, by simp [h2], ?_,
              by simp only [List.map_cons, List.flatten_cons, List.singleton_append, h4, ← List.append_assoc, ← hrun_eq]; rfl,
              List.nodup_cons.mpr ⟨by simp [hpL_ne0, hpL_not], List.nodup_cons.mpr ⟨hp0_not, h5⟩⟩,
              ?_, ?_, ?_⟩
            · simp [rawPiecesAux, hidx_eL, hidx_eR, h1, pL, hsum_pos, hsum_L, h0neL]
            · intro p hp; cases hp with
              | head => exact ⟨fun h => (by cases h), by simpa [orientSeg, pL] using hch_last.2.symm⟩
              | tail _ hp2 => cases hp2 with
                | head => exact ⟨fun h => (by cases h), by simpa [orientSeg] using hch_0.2.symm⟩
                | tail _ hmp => exact h3 p hmp
            · intro k hk; cases hk with
              | head => exact ⟨eL, by simp [tokenIds], hidx_eL⟩
              | tail _ hk2 => cases hk2 with
                | head => exact ⟨eR, by simp [tokenIds], hidx_eR⟩
                | tail _ hmk => rcases h6 k hmk with ⟨ep, hep, hi⟩; exact ⟨ep, by simp [tokenIds, hep], hi⟩
            · intro k hk; cases hk with
              | head => exact hch_last.1
              | tail _ hk2 => cases hk2 with
                | head => exact hch_0.1
                | tail _ hmk => exact h7 k hmk
            · simp only [List.length_cons, numTracked, h8, hsp_not_rest, hsp_cur, ↓reduceIte]; omega
          · rcases hmem_mid blkRun [l, u] hfwd_mid with ⟨pos, hpos_k, hch_b, _, hidx_b⟩
            have ⟨hidx_l, hidx_u⟩ := hidx_b l u rfl
            have hpos_not : pos ∉ pieces.map (fun p => p.2.1) := by
              intro hm; rcases h6 pos hm with ⟨ep, hep, hi⟩
              exact hl_not (List.mem_cons_of_mem _ ((hidx_inj hidx_l hi) ▸ hep))
            have hne_sp_l : l ≠ eL := fun heq => by
              have h1 := hidx_l; rw [heq, hidx_eL] at h1
              have h2 := hidx_u; rw [← Option.some.inj h1] at h2
              have hlt_u : pos + 1 < L := by
                have hlt_aux : ∀ (b : Nat) (xs : List Nat) (x q : Nat), idxOfNatAux b xs x = some q → q < b + xs.length := by
                  intro b xs; induction xs generalizing b with
                  | nil => intro _ _ h; cases h
                  | cons y ys ihy =>
                    intro x q h; simp only [idxOfNatAux] at h
                    split at h
                    · cases h; simp
                    · have := ihy (b + 1) x q h; simp; omega
                simpa [idxOfNat] using hlt_aux 0 lin u (pos + 1) hidx_u
              have hp_eq := Option.some.inj h1
              omega
            have hne_sp_u : l ≠ eR := fun heq => by
              have h1 := hidx_l; rw [heq, hidx_eR] at h1
              have : pos ≠ 0 := by
                intro _
                have hle : eR ∈ (qsMid.map Prod.snd).flatten :=
                  List.mem_flatten.mpr ⟨[l, u], List.mem_map_of_mem (f := Prod.snd) hfwd_mid, by simp [heq]⟩
                have hnd_lin : lin.Nodup := hqsP_nd
                rw [hlin_eq] at hnd_lin
                exact (List.nodup_cons.mp hnd_lin).1 (List.mem_append_left _ hle)
              exact this (Option.some.inj h1).symm
            have hiff_sp : ((qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk l u :: rest) ([env l :: mid ++ [env u]] :: srest)).flatten ∨
                revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk l u :: rest) ([env l :: mid ++ [env u]] :: srest)).flatten) ↔
                ((qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten ∨
                revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten) := by
              simp only [initChainSegs, List.flatten_cons, List.mem_cons, revAtomPair,
                         List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
              constructor
              · rintro ((h | h) | (h | h))
                · exfalso; exact hne_sp_l (List.cons.inj (Prod.mk.inj h).2).1.symm
                · exact Or.inl h
                · exfalso; exact hne_sp_u (List.cons.inj (Prod.mk.inj h).2).1.symm
                · exact Or.inr h
              · rintro (h | h)
                · exact Or.inl (Or.inr h)
                · exact Or.inr (Or.inr h)
            refine ⟨(pos, .pos) :: pat, (blkRun, pos, .pos) :: pieces, ?_, by simp [h2], ?_, by simp [blkRun, h4],
                    List.nodup_cons.mpr ⟨hpos_not, h5⟩, ?_, ?_, ?_⟩
            · simp [rawPiecesAux, hidx_l, hidx_u, h1]
            · intro p hp; cases hp with
              | head => exact ⟨fun h => (by cases h), by simpa [orientSeg] using hch_b.symm⟩
              | tail _ hmp => exact h3 p hmp
            · intro k hk; cases hk with
              | head => exact ⟨l, by simp [tokenIds], hidx_l⟩
              | tail _ hmk => rcases h6 k hmk with ⟨ep, hep, hi⟩; exact ⟨ep, by simp [tokenIds, hep], hi⟩
            · intro k hk; cases hk with | head => exact hpos_k | tail _ hmk => exact h7 k hmk
            · simp only [List.length_cons, numTracked, h8]
              by_cases hsp_r : (qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten ∨
                  revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten
              · have hsp_c := hiff_sp.mpr hsp_r
                simp only [hsp_r, hsp_c, ↓reduceIte]; omega
              · have hsp_c : ¬ ((qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk l u :: rest) ([env l :: mid ++ [env u]] :: srest)).flatten ∨
                    revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk l u :: rest) ([env l :: mid ++ [env u]] :: srest)).flatten) :=
                  fun h => hsp_r (hiff_sp.mp h)
                simp only [hsp_r, hsp_c, ↓reduceIte]; omega
        · simp only [List.mem_cons] at hrev_in
          rcases hrev_in with hrev_eq | hrev_mid
          · -- Reversed split block! `blkRun.reverse = qA ++ qB`, `[u, l] = [eL, eR]`!
            simp only [revAtomPair, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hrev_eq
            have hl_eq : l = eR := (List.cons.inj (List.cons.inj (Prod.mk.inj hrev_eq).2).2).1
            have hu_eq : u = eL := (List.cons.inj (Prod.mk.inj hrev_eq).2).1
            subst l; subst u
            have hrun_eq : blkRun = qB.reverse ++ qA.reverse := by
              have h1 : blkRun.reverse = qA ++ qB := (Prod.mk.inj hrev_eq).1
              have h2 := congrArg List.reverse h1
              simpa [List.reverse_append] using h2
            have hsp_not_rest : ¬ ((qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten ∨
                revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten) := by
              rintro (h | h)
              · exact hu_not (hmem_rest_ids _ h eL (by simp))
              · exact hu_not (hmem_rest_ids _ h eL (by simp [revAtomPair]))
            have hsp_cur : (qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk eR eL :: rest) ([env eR :: mid ++ [env eL]] :: srest)).flatten ∨
                revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk eR eL :: rest) ([env eR :: mid ++ [env eL]] :: srest)).flatten := by
              right
              simp only [initChainSegs, List.flatten_cons, List.singleton_append, List.mem_cons]
              left
              simp [revAtomPair, show env eR :: mid ++ [env eL] = qB.reverse ++ qA.reverse from hrun_eq]
            let pL := (qsMid.map Prod.snd).flatten.length + 1
            have hp0_not : 0 ∉ pieces.map (fun p => p.2.1) := by
              intro hm; rcases h6 0 hm with ⟨ep, hep, hi⟩
              exact hl_not (List.mem_cons_of_mem _ ((hidx_inj hidx_eR hi) ▸ hep))
            have hpL_not : pL ∉ pieces.map (fun p => p.2.1) := by
              intro hm; rcases h6 pL hm with ⟨ep, hep, hi⟩
              exact hu_not ((hidx_inj hidx_eL hi) ▸ hep)
            have hp0_neL : (0 : Nat) ≠ pL := by omega
            have hsum_pos : (List.map (List.length ∘ Prod.snd) qsMid).sum ≠ 0 := by
              have := List.length_flatten (L := qsMid.map Prod.snd)
              simp only [List.map_map] at this; omega
            have hsum_L : (List.map (List.length ∘ Prod.snd) qsMid).sum + 1 + 1 = L := by
              have := List.length_flatten (L := qsMid.map Prod.snd)
              simp only [List.map_map] at this; omega
            have h1neL : 1 ≠ L := by omega
            have h0neL : 0 ≠ L := by omega
            refine ⟨(0, .neg) :: (pL, .neg) :: pat, (qB.reverse, 0, .neg) :: (qA.reverse, pL, .neg) :: pieces,
              ?_, by simp [h2], ?_,
              by simp only [List.map_cons, List.flatten_cons, List.singleton_append, h4, ← List.append_assoc, ← hrun_eq]; rfl,
              List.nodup_cons.mpr ⟨by simp [hp0_neL, hp0_not], List.nodup_cons.mpr ⟨hpL_not, h5⟩⟩,
              ?_, ?_, ?_⟩
            · simp [rawPiecesAux, hidx_eR, hidx_eL, h1, pL, hsum_pos, hsum_L, h1neL, h0neL]
            · intro p hp; cases hp with
              | head => exact ⟨fun h => (by cases h), by simpa [orientSeg] using hch_0.2.symm⟩
              | tail _ hp2 => cases hp2 with
                | head => exact ⟨fun h => (by cases h), by simpa [orientSeg, pL] using hch_last.2.symm⟩
                | tail _ hmp => exact h3 p hmp
            · intro k hk; cases hk with
              | head => exact ⟨eR, by simp [tokenIds], hidx_eR⟩
              | tail _ hk2 => cases hk2 with
                | head => exact ⟨eL, by simp [tokenIds], hidx_eL⟩
                | tail _ hmk => rcases h6 k hmk with ⟨ep, hep, hi⟩; exact ⟨ep, by simp [tokenIds, hep], hi⟩
            · intro k hk; cases hk with
              | head => exact hch_0.1
              | tail _ hk2 => cases hk2 with
                | head => exact hch_last.1
                | tail _ hmk => exact h7 k hmk
            · simp only [List.length_cons, numTracked, h8, hsp_not_rest, hsp_cur, ↓reduceIte]; omega
          · have hrev_mid' : (blkRun.reverse, [u, l]) ∈ qsMid := by simpa [revAtomPair] using hrev_mid
            rcases hmem_mid blkRun.reverse [u, l] hrev_mid' with ⟨pos, hpos_k, hch_b, _, hidx_b⟩
            have ⟨hidx_u, hidx_l⟩ := hidx_b u l rfl
            have hpos_not : pos ∉ pieces.map (fun p => p.2.1) := by
              intro hm; rcases h6 pos hm with ⟨ep, hep, hi⟩
              exact hu_not ((hidx_inj hidx_u hi) ▸ hep)
            have hne_sp_l : l ≠ eL := fun heq => by
              have hle : eL ∈ (qsMid.map Prod.snd).flatten :=
                List.mem_flatten.mpr ⟨[u, l], List.mem_map_of_mem (f := Prod.snd) hrev_mid', by simp [heq]⟩
              have hnd_lin : lin.Nodup := hqsP_nd
              rw [hlin_eq] at hnd_lin
              have hnd2 := (List.nodup_cons.mp hnd_lin).2
              exact (List.nodup_append.mp hnd2).2.2 eL hle eL (List.mem_singleton.mpr rfl) rfl
            have hne_sp_u : l ≠ eR := fun heq => by
              have hle : eR ∈ (qsMid.map Prod.snd).flatten :=
                List.mem_flatten.mpr ⟨[u, l], List.mem_map_of_mem (f := Prod.snd) hrev_mid', by simp [heq]⟩
              have hnd_lin : lin.Nodup := hqsP_nd
              rw [hlin_eq] at hnd_lin
              exact (List.nodup_cons.mp hnd_lin).1 (List.mem_append_left _ hle)
            have hiff_sp : ((qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk l u :: rest) ([env l :: mid ++ [env u]] :: srest)).flatten ∨
                revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk l u :: rest) ([env l :: mid ++ [env u]] :: srest)).flatten) ↔
                ((qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten ∨
                revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten) := by
              simp only [initChainSegs, List.flatten_cons, List.mem_cons, revAtomPair,
                         List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
              constructor
              · rintro ((h | h) | (h | h))
                · exfalso; exact hne_sp_l (List.cons.inj (Prod.mk.inj h).2).1.symm
                · exact Or.inl h
                · exfalso; exact hne_sp_u (List.cons.inj (Prod.mk.inj h).2).1.symm
                · exact Or.inr h
              · rintro (h | h)
                · exact Or.inl (Or.inr h)
                · exact Or.inr (Or.inr h)
            have hbf : Nat.beq pos (pos + 1 + 1) = false := (natBeq_false_iff _ _).mpr (by omega)
            refine ⟨(pos, .neg) :: pat, (blkRun, pos, .neg) :: pieces, ?_, by simp [h2], ?_, by simp [blkRun, h4],
                    List.nodup_cons.mpr ⟨hpos_not, h5⟩, ?_, ?_, ?_⟩
            · simp [rawPiecesAux, hidx_l, hidx_u, h1, hbf]
            · intro p hp; cases hp with
              | head => exact ⟨fun h => (by cases h), by simpa [orientSeg] using hch_b.symm⟩
              | tail _ hmp => exact h3 p hmp
            · intro k hk; cases hk with
              | head => exact ⟨u, by simp [tokenIds], hidx_u⟩
              | tail _ hmk => rcases h6 k hmk with ⟨ep, hep, hi⟩; exact ⟨ep, by simp [tokenIds, hep], hi⟩
            · intro k hk; cases hk with | head => exact hpos_k | tail _ hmk => exact h7 k hmk
            · simp only [List.length_cons, numTracked, h8]
              by_cases hsp_r : (qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten ∨
                  revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs rest srest).flatten
              · have hsp_c := hiff_sp.mpr hsp_r
                simp only [hsp_r, hsp_c, ↓reduceIte]; omega
              · have hsp_c : ¬ ((qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk l u :: rest) ([env l :: mid ++ [env u]] :: srest)).flatten ∨
                    revAtomPair (qA ++ qB, [eL, eR]) ∈ (initChainSegs (.blk l u :: rest) ([env l :: mid ++ [env u]] :: srest)).flatten) :=
                  fun h => hsp_r (hiff_sp.mp h)
                simp only [hsp_r, hsp_c, ↓reduceIte]; omega

/-! ### Part 4: Master Tight Soundness for Ordinary & Smart Leaves -/

/-- Helper: when `m(pi') = 1` and `n ≥ 2`, `phiPerm n pi' = 17` and `one_maximalRun_canonicalize`
    gives `≤ 4` flips; so if `8 * fl.length + 23 ≤ phiPerm n pi`, `FinishBound n pi` holds! -/
theorem finish_of_one_run_slack6 {n : Nat} {pi : List Nat} {fl : List Nat}
    (hn : 2 ≤ n) (hperm : IsPerm n pi)
    (hm1 : (maximalRuns n (applyFlips fl pi)).length = 1)
    (hslack : 8 * fl.length + 23 ≤ phiPerm n pi) :
    FinishBound n pi := by
  have hperm' : IsPerm n (applyFlips fl pi) := isPerm_applyFlips fl hperm
  rcases one_maximalRun_canonicalize (by omega) hperm' hm1 with ⟨fl4, hlen4, hsort⟩
  refine ⟨fl ++ fl4, by rw [applyFlips_append]; exact hsort, ?_⟩
  simp only [List.length_append]; omega

theorem phiPerm_eq_17_of_one_run {n : Nat} {pi : List Nat}
    (hn : 2 ≤ n) (hperm : IsPerm n pi) (hm1 : (maximalRuns n pi).length = 1) :
    phiPerm n pi = 17 := by
  cases hmr : maximalRuns n pi with
  | nil => rw [hmr] at hm1; simp at hm1
  | cons r rest =>
    cases rest with
    | cons _ _ => rw [hmr] at hm1; simp at hm1
    | nil =>
      have hflat : r = pi := by have := maximalRuns_flatten n pi; rw [hmr] at this; simpa using this
      have hne1 : r.length ≠ 1 := by rw [hflat, isPerm_length hperm]; omega
      unfold phiPerm phiRuns potential A B
      rw [hmr]; simp [countS, countB, hne1]

theorem liveRuns_pos_of_replay {edges : List (Nat × Nat)} {os fin : List LiveObj} {cuts : List Nat}
    (hpos : 1 ≤ liveRuns os) (hrep : replayLive edges os cuts = some fin) :
    1 ≤ liveRuns fin := by
  have hcol : ∀ acc seq, 1 ≤ liveRuns acc + liveRuns seq → 1 ≤ liveRuns (collapseGo edges acc seq) := by
    intro acc seq
    induction seq generalizing acc with
    | nil =>
      intro h
      have hrev : ∀ xs, liveRuns xs.reverse = liveRuns xs := by
        intro xs; induction xs with | nil => rfl | cons x xt ih =>
          have happ : ∀ a b, liveRuns (a ++ b) = liveRuns a + liveRuns b := by
            intro a b; induction a with | nil => simp [liveRuns] | cons y yt ihy =>
              cases y <;> simp [liveRuns, ihy] <;> omega
          cases x <;> simp [liveRuns, happ, ih] <;> omega
      simpa [collapseGo, hrev] using h
    | cons o rest ih =>
      intro h
      cases acc with
      | nil =>
        cases o <;> apply ih <;> simp [liveRuns] at h ⊢ <;> omega
      | cons a atail =>
        cases a with
        | gap _ => cases o <;> apply ih <;> simp [liveRuns] at h ⊢ <;> omega
        | run l1 r1 =>
          cases o with
          | gap _ => apply ih; simp [liveRuns] at h ⊢; omega
          | run l2 r2 =>
            simp only [collapseGo]
            split
            · apply ih; simp [liveRuns] at h ⊢; omega
            · apply ih; simp [liveRuns] at h ⊢; omega
  have hstep : ∀ os0 os1 c, 1 ≤ liveRuns os0 → stepLive edges os0 c = some os1 → 1 ≤ liveRuns os1 := by
    intro os0 os1 c hp hs
    unfold stepLive at hs
    split at hs
    · cases hs
      apply hcol
      have hrt : ∀ k acc xs, liveRuns (revTakeObj k acc xs).1 + liveRuns (revTakeObj k acc xs).2 =
          liveRuns acc + liveRuns xs := by
        intro k; induction k with
        | zero => intro acc xs; simp [revTakeObj]
        | succ k ihk =>
          intro acc xs; cases xs with
          | nil => simp [revTakeObj]
          | cons x xt =>
            simp only [revTakeObj, ihk]
            cases x <;> simp [revObj, liveRuns] <;> omega
      have happ : ∀ a b, liveRuns (a ++ b) = liveRuns a + liveRuns b := by
        intro a b; induction a with | nil => simp [liveRuns] | cons y yt ihy =>
          cases y <;> simp [liveRuns, ihy] <;> omega
      rw [happ, hrt]; simp [liveRuns]; omega
    · cases hs
  induction cuts generalizing os with
  | nil => simp only [replayLive, Option.some.injEq] at hrep; subst hrep; exact hpos
  | cons c cs ih =>
    simp only [replayLive] at hrep
    cases hs : stepLive edges os c with
    | none => rw [hs] at hrep; cases hrep
    | some os1 => rw [hs] at hrep; exact ih (hstep os os1 c hpos hs) hrep

theorem liveRuns_initLiveAux (base : Nat) (ts : List SymTok) :
    liveRuns (initLiveAux base ts) = numTracked ts := by
  induction ts generalizing base with
  | nil => rfl
  | cons t rest ih => cases t <;> simp [initLiveAux, liveRuns, numTracked, ih]

/-- **Soundness of `checkLeafNoWords`**: ordinary leaves yield `TightPayingStep n pi`! -/
theorem leafNoWords_tight_sound {n : Nat} {pi : List Nat} {st : SymState} {cuts : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (hwf : WFState st)
    (hreal : Realizes n pi st) (hchk : checkLeafNoWords st cuts = true) :
    TightPayingStep n pi := by
  rcases hreal with ⟨r⟩
  unfold checkLeafNoWords at hchk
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
        rcases hchk with ⟨⟨⟨hgap_perm, hruns_lt⟩, hphi_le⟩, htight⟩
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
        have ⟨hinitS, hinitB⟩ := liveMatch_countSB hinit_m
        have ⟨hfinS, hfinB⟩ := liveMatch_countSB hfin_m
        have hinit_gaps : liveGaps (initLive st.tokens) = List.range (numGaps st.tokens) := by
          unfold initLive; simpa using liveGaps_initLiveAux 0 st.tokens
        have hperm_gaps : (liveGaps fin).Perm (liveGaps (initLive st.tokens)) := by
          rw [hinit_gaps]; exact isRangePerm_perm hgap_perm
        have hgS_eq : gapSumS gSB (liveGaps fin) = gapSumS gSB (liveGaps (initLive st.tokens)) :=
          gapSumS_perm gSB hperm_gaps
        have hgB_eq : gapSumB gSB (liveGaps fin) = gapSumB gSB (liveGaps (initLive st.tokens)) :=
          gapSumB_perm gSB hperm_gaps
        have hinit_len : (maximalRuns n pi).length =
            liveRuns (initLive st.tokens) + gapSumS gSB (liveGaps (initLive st.tokens)) +
            gapSumB gSB (liveGaps (initLive st.tokens)) := by
          rw [← r.hruns, ← countS_add_countB, hinitS, hinitB, ← liveS_add_liveB]; omega
        have hfin_len : segFin.flatten.length =
            liveRuns fin + gapSumS gSB (liveGaps fin) + gapSumB gSB (liveGaps fin) := by
          rw [← countS_add_countB, hfinS, hfinB, ← liveS_add_liveB]; omega
        have hphi_init : phiPerm n pi = livePhi (initLive st.tokens) +
            A * gapSumS gSB (liveGaps (initLive st.tokens)) +
            B * gapSumB gSB (liveGaps (initLive st.tokens)) := by
          unfold phiPerm phiRuns
          rw [← r.hruns, hinitS, hinitB]
          have hp := potential_liveSB (initLive st.tokens)
          unfold potential at hp ⊢
          rw [Nat.mul_add, Nat.mul_add]
          omega
        have hphi_fin : phiRuns segFin.flatten = livePhi fin +
            A * gapSumS gSB (liveGaps fin) + B * gapSumB gSB (liveGaps fin) := by
          unfold phiRuns
          rw [hfinS, hfinB]
          have hp := potential_liveSB fin
          unfold potential at hp ⊢
          rw [Nat.mul_add, Nat.mul_add]
          omega
        rw [hgS_eq, hgB_eq] at hphi_fin
        refine ⟨flips, by dsimp only [pi'] at hlen_coarse; omega,
                by dsimp only [pi'] at hphi_coarse; unfold C at *; omega, ?_⟩
        intro hm1
        change (maximalRuns n pi').length = 1 at hm1
        have hphi17 : phiPerm n pi' = 17 := phiPerm_eq_17_of_one_run (by omega) hperm' hm1
        by_cases hextra : 1 < segFin.flatten.length
        · -- Extra concrete merge! Gives `+9` slack, so `8 * flips.length + 26 ≤ phiPerm n pi`!
          have hstrict := coarsening_bridge_strict_phi hperm' hfin_eq_pi' hfin_valid (by omega)
          exact finish_of_one_run_slack6 (by omega) hperm hm1 (by unfold C at *; omega)
        · -- No extra merge: `segFin.flatten.length = 1`!
          have hfin1 : segFin.flatten.length = 1 := by omega
          have hlr_pos : 1 ≤ liveRuns fin :=
            liveRuns_pos_of_replay (by unfold initLive; rw [liveRuns_initLiveAux]; have := hwf.ntracked; omega) hrep
          have hlr1 : liveRuns fin = 1 := by omega
          have hgS0 : gapSumS gSB (liveGaps fin) = 0 := by omega
          have hgB0 : gapSumB gSB (liveGaps fin) = 0 := by omega
          have hgS0_init : gapSumS gSB (liveGaps (initLive st.tokens)) = 0 := hgS_eq.symm.trans hgS0
          have hgB0_init : gapSumB gSB (liveGaps (initLive st.tokens)) = 0 := hgB_eq.symm.trans hgB0
          rw [hgS0_init, hgB0_init] at hphi_init hphi_fin
          by_cases hslack6 : C * (c0 :: cs).length + livePhi fin + 6 ≤ livePhi (initLive st.tokens)
          · have hphi_fin_ge : 17 ≤ livePhi fin := by omega
            exact finish_of_one_run_slack6 (by omega) hperm hm1 (by unfold C at *; omega)
          · -- Low slack (`< 6`) AND `liveRuns fin = 1` AND all gaps empty!
            -- `htight` guarantees wraparound adjacent edge → contradiction to `NoAdjBoundary`!
            exfalso
            have hlt_phi : livePhi (initLive st.tokens) < C * (c0 :: cs).length + livePhi fin + 6 := by omega
            simp only [hlr1, hlt_phi] at htight
            rcases single_live_run_extract hfin_m hlr1 hgS0 hgB0 with ⟨lF, rF, run, hflr, hrun_flat, hcyc, hne, hh, hl⟩
            rw [hflr] at htight
            dsimp only at htight
            have hrun_eq : run = pi' := by
              have := hfin_eq_pi'; rw [hrun_flat] at this; simpa using this
            have hwrap_adj : cycAdj n (r.env rF) (r.env lF) := by
              rw [← hl, ← hh]
              exact full_cycRun_wraparound_adj (by omega) (hrun_eq ▸ hperm') hcyc
            have hge : AllGapsEmpty st.tokens r.segs := by
              apply allGapsEmpty_of_gapSum_zero 0 r.hmatch
              · have := hgS_eq.symm.trans hgS0; rw [hinit_gaps] at this
                simpa using this
              · have := hgB_eq.symm.trans hgB0; rw [hinit_gaps] at this
                simpa using this
            have hmatch_ng := stripGapSegs_match r.hmatch
            have hna_ng : NoAdjBoundary n (stripGapSegs st.tokens r.segs).flatten := by
              rw [stripGapSegs_flatten_of_allGapsEmpty hge, r.hruns]
              exact maximalRuns_noAdj n pi
            have hedges_full : ∀ e ∈ (normEdge lF rF :: st.edges), cycAdj n (r.env e.1) (r.env e.2) := by
              intro e he; cases he with
              | head =>
                rw [normEdge_eq]; split
                · exact cycAdj_symm hwrap_adj
                · exact hwrap_adj
              | tail _ hm => exact r.hedges e hm
            exact hasAdjacentEdgeAux_impossible hmatch_ng hedges_full hna_ng htight
    · simp only [hadj, ↓reduceIte] at hchk; cases hchk

/-- **Soundness of `.smartLeaf cuts words`**: yields `TightPayingStep n pi`, lifting the
    verified piece-sorting word directly to concrete prefix reversals whenever `m' = 1` with no extra merge! -/
theorem smartLeaf_tight_sound {n : Nat} {pi : List Nat} {st : SymState}
    {cuts : List Nat} {words : List (List Nat)}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (hwf : WFState st)
    (hreal : Realizes n pi st)
    (hleaf : checkLeafCuts st cuts = true)
    (hsmart : checkSmartFinish st cuts words = true) :
    TightPayingStep n pi := by
  rcases hreal with ⟨r⟩
  unfold checkLeafCuts at hleaf
  cases cuts with
  | nil => simp at hleaf
  | cons c0 cs =>
    cases hadj : hasAdjacentEdge st
    · simp only [hadj, Bool.false_eq_true, ↓reduceIte] at hleaf
      cases hrep : replayLive st.edges (initLive st.tokens) (c0 :: cs) with
      | none => rw [hrep] at hleaf; simp at hleaf
      | some fin =>
        rw [hrep] at hleaf
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hleaf
        rcases hleaf with ⟨⟨hgap_perm, hruns_lt⟩, hphi_le⟩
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
        have ⟨hinitS, hinitB⟩ := liveMatch_countSB hinit_m
        have ⟨hfinS, hfinB⟩ := liveMatch_countSB hfin_m
        have hinit_gaps : liveGaps (initLive st.tokens) = List.range (numGaps st.tokens) := by
          unfold initLive; simpa using liveGaps_initLiveAux 0 st.tokens
        have hperm_gaps : (liveGaps fin).Perm (liveGaps (initLive st.tokens)) := by
          rw [hinit_gaps]; exact isRangePerm_perm hgap_perm
        have hgS_eq : gapSumS gSB (liveGaps fin) = gapSumS gSB (liveGaps (initLive st.tokens)) :=
          gapSumS_perm gSB hperm_gaps
        have hgB_eq : gapSumB gSB (liveGaps fin) = gapSumB gSB (liveGaps (initLive st.tokens)) :=
          gapSumB_perm gSB hperm_gaps
        have hinit_len : (maximalRuns n pi).length =
            liveRuns (initLive st.tokens) + gapSumS gSB (liveGaps (initLive st.tokens)) +
            gapSumB gSB (liveGaps (initLive st.tokens)) := by
          rw [← r.hruns, ← countS_add_countB, hinitS, hinitB, ← liveS_add_liveB]; omega
        have hfin_len : segFin.flatten.length =
            liveRuns fin + gapSumS gSB (liveGaps fin) + gapSumB gSB (liveGaps fin) := by
          rw [← countS_add_countB, hfinS, hfinB, ← liveS_add_liveB]; omega
        have hphi_init : phiPerm n pi = livePhi (initLive st.tokens) +
            A * gapSumS gSB (liveGaps (initLive st.tokens)) +
            B * gapSumB gSB (liveGaps (initLive st.tokens)) := by
          unfold phiPerm phiRuns
          rw [← r.hruns, hinitS, hinitB]
          have hp := potential_liveSB (initLive st.tokens)
          unfold potential at hp ⊢
          rw [Nat.mul_add, Nat.mul_add]
          omega
        have hphi_fin : phiRuns segFin.flatten = livePhi fin +
            A * gapSumS gSB (liveGaps fin) + B * gapSumB gSB (liveGaps fin) := by
          unfold phiRuns
          rw [hfinS, hfinB]
          have hp := potential_liveSB fin
          unfold potential at hp ⊢
          rw [Nat.mul_add, Nat.mul_add]
          omega
        rw [hgS_eq, hgB_eq] at hphi_fin
        refine ⟨flips, by dsimp only [pi'] at hlen_coarse; omega,
                by dsimp only [pi'] at hphi_coarse; unfold C at *; omega, ?_⟩
        intro hm1
        change (maximalRuns n pi').length = 1 at hm1
        have hphi17 : phiPerm n pi' = 17 := phiPerm_eq_17_of_one_run (by omega) hperm' hm1
        by_cases hextra : 1 < segFin.flatten.length
        · have hstrict := coarsening_bridge_strict_phi hperm' hfin_eq_pi' hfin_valid (by omega)
          exact finish_of_one_run_slack6 (by omega) hperm hm1 (by unfold C at *; omega)
        · -- No extra merge: `segFin.flatten.length = 1`, `liveRuns fin = 1`, ALL gaps empty!
          have hfin1 : segFin.flatten.length = 1 := by omega
          have hlr_pos : 1 ≤ liveRuns fin :=
            liveRuns_pos_of_replay (by unfold initLive; rw [liveRuns_initLiveAux]; have := hwf.ntracked; omega) hrep
          have hlr1 : liveRuns fin = 1 := by omega
          have hgS0 : gapSumS gSB (liveGaps fin) = 0 := by omega
          have hgB0 : gapSumB gSB (liveGaps fin) = 0 := by omega
          have hgS0_init : gapSumS gSB (liveGaps (initLive st.tokens)) = 0 := hgS_eq.symm.trans hgS0
          have hgB0_init : gapSumB gSB (liveGaps (initLive st.tokens)) = 0 := hgB_eq.symm.trans hgB0
          rw [hgS0_init, hgB0_init] at hphi_init hphi_fin
          have hphi_eq_init : phiPerm n pi = livePhi (initLive st.tokens) := by omega
          have h2_init : 2 ≤ (maximalRuns n pi).length := by omega
          have hge : AllGapsEmpty st.tokens r.segs := by
            apply allGapsEmpty_of_gapSum_zero 0 r.hmatch
            · have := hgS_eq.symm.trans hgS0; rw [hinit_gaps] at this; simpa using this
            · have := hgB_eq.symm.trans hgB0; rw [hinit_gaps] at this; simpa using this
          -- Unpack `checkSmartFinish`!
          unfold checkSmartFinish at hsmart
          cases hrepC : replayChain st.edges (initChain st.tokens) (c0 :: cs) with
          | none => rw [hrepC] at hsmart; dsimp only at hsmart; cases hsmart
          | some finC =>
            rw [hrepC] at hsmart
            dsimp only at hsmart
            cases hfc : firstChainRun finC with
            | none => rw [hfc] at hsmart; dsimp only at hsmart; cases hsmart
            | some chain =>
              rw [hfc] at hsmart
              dsimp only at hsmart
              simp only [Bool.and_eq_true, natBeq_true_iff] at hsmart
              rcases hsmart with ⟨⟨_, hchkFwd⟩, hchkRev⟩
              -- Run `replayChain_sound`!
              have ⟨hcm0, hflat0, htoks0, hlen0⟩ := initChainSegs_spec 0 r.hmatch hge hval
              have hnd0 : (flatElems (initChainSegs st.tokens r.segs)).Nodup := by
                rw [hflat0]; exact hnd
              rcases replayChain_sound r.hedges hcm0 hnd0 hrepC with
                ⟨flC, qssFin, hcmFin, hflatFin, hlenFin, hmemFin, hpermFin⟩
              have htoLive : finC.map LiveChainObj.toLive = fin := by
                have h := toLive_replayChain st.edges (initChain st.tokens) (c0 :: cs)
                rw [hrepC, Option.map_some] at h
                have hinitL : (initChain st.tokens).map LiveChainObj.toLive = initLive st.tokens :=
                  toLive_initChainAux 0 st.tokens
                rw [hinitL, hrep] at h
                exact Option.some.inj h
              have hlr1C : liveRuns (finC.map LiveChainObj.toLive) = 1 := htoLive ▸ hlr1
              rcases single_chain_run_extract hcmFin hlr1C hfc with ⟨lF, rF, hobjFin⟩
              rcases hobjFin with ⟨hne_qs, hatoms, hch_eq, hcycFin, _, _, _⟩
              have hperm_R : IsPerm n (qssFin.flatten.map Prod.fst).flatten := by
                have heq : (qssFin.flatten.map Prod.fst).flatten = applyFlips flC pi := by
                  change flatElems qssFin = _
                  rw [hflatFin, hflat0, r.hruns, maximalRuns_flatten]
                rw [heq]; exact isPerm_applyFlips flC hperm
              have hch_perm : chain.Perm (tokenIds st.tokens) := by
                rw [← hch_eq, ← htoks0]; exact hpermFin
              have hch_nd : chain.Nodup := hch_perm.nodup_iff.mpr hwf.ids_nd
              have hch_len3 : 3 ≤ chain.length := by
                rw [hch_perm.length_eq]
                exact length_tokenIds_ge_three hn hperm h2_init r hge
              -- Orient `qssFin.flatten` forward so `IsStepRun n true` holds!
              rcases hcycFin with ⟨fwd, hstepFin⟩
              have horient : ∃ (qsFwd : List (List Nat × List Nat)) (cycOrd : List Nat),
                  (∀ p ∈ qsFwd, AtomRunMatch r.env p) ∧
                  IsPerm n (qsFwd.map Prod.fst).flatten ∧
                  IsStepRun n true (qsFwd.map Prod.fst).flatten ∧
                  (qsFwd.map Prod.snd).flatten = cycOrd ∧
                  cycOrd.Nodup ∧ 3 ≤ cycOrd.length ∧
                  qsFwd.length = numTracked st.tokens ∧
                  (∀ p, (p ∈ qsFwd ∨ revAtomPair p ∈ qsFwd) ↔
                        (p ∈ (initChainSegs st.tokens r.segs).flatten ∨
                         revAtomPair p ∈ (initChainSegs st.tokens r.segs).flatten)) ∧
                  (∀ brk, brk < cycOrd.length →
                    ∃ pat w, rawPiecesForBreak st.tokens cycOrd brk = some pat ∧
                      checkPieceWord pat w ((livePhi (initLive st.tokens) + 9) / C) = true) := by
                cases fwd
                · -- `fwd = false`: reverse `qssFin.flatten` → `revAtomList qssFin.flatten`, `cycOrd = chain.reverse`!
                  refine ⟨revAtomList qssFin.flatten, chain.reverse, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro p hp
                    simp only [revAtomList, List.mem_reverse, List.mem_map] at hp
                    rcases hp with ⟨q, hq, rfl⟩; exact atomRunMatch_rev (hatoms q hq)
                  · rw [revAtomList_flatten_fst]; exact (List.reverse_perm _).trans hperm_R
                  · rw [revAtomList_flatten_fst]; simpa using isStepRun_reverse hstepFin
                  · rw [revAtomList_flatten_snd, hch_eq]
                  · exact (List.reverse_perm _).nodup_iff.mpr hch_nd
                  · simpa using hch_len3
                  · rw [revAtomList, List.length_reverse, List.length_map, hlenFin, hlen0]
                  · intro p; exact (revAtomList_mem_iff _ p).trans (hmemFin p)
                  · intro brk hbrk
                    exact checkOrientWords_get hchkRev brk (Nat.zero_le _) hbrk
                · -- `fwd = true`: use `qssFin.flatten`, `cycOrd = chain`!
                  refine ⟨qssFin.flatten, chain, hatoms, hperm_R, hstepFin, hch_eq, hch_nd, hch_len3,
                          hlenFin.trans hlen0, hmemFin, ?_⟩
                  intro brk hbrk
                  exact checkOrientWords_get hchkFwd brk (Nat.zero_le _) hbrk
              rcases horient with ⟨qsFwd, cycOrd, hatomsF, hpermF, hstepF, hcycF, hcycNd, hcycL3, hlenF, hmemF, hgetWord⟩
              -- Find `0` inside `(qsFwd.map Prod.fst).flatten`!
              have h0_in : 0 ∈ (qsFwd.map Prod.fst).flatten := (isPerm_mem_iff hpermF 0).mpr (by omega)
              rcases List.mem_flatten.mp h0_in with ⟨Qj, hQj_in, h0_Qj⟩
              rcases List.mem_map.mp hQj_in with ⟨⟨Qj', cj⟩, hpair_in, hQeq⟩
              dsimp only at hQeq; rw [hQeq] at hpair_in; clear hQeq Qj'
              rcases List.append_of_mem hpair_in with ⟨qsPre, qsPost, hqs_eq⟩
              rcases List.append_of_mem h0_Qj with ⟨qA, qB_tl, hQj_eq⟩
              have hflat_pi : r.segs.flatten.flatten = pi := by rw [r.hruns, maximalRuns_flatten]
              cases qA with
              | nil =>
                -- Subcase A: `0` is the HEAD of `Qj` (`Qj = 0 :: qB_tl`)! No block split!
                simp only [List.nil_append] at hQj_eq
                let brk := (qsPre.map Prod.snd).flatten.length
                let qsRot := (Qj, cj) :: (qsPost ++ qsPre)
                have hcyc_sp : cycOrd = (qsPre.map Prod.snd).flatten ++ (((Qj, cj) :: qsPost).map Prod.snd).flatten := by
                  rw [← hcycF, hqs_eq]; simp
                have hbrk_lt : brk < cycOrd.length := by
                  have hcpos : 1 ≤ cj.length := atomRunMatch_snd_pos (hatomsF (Qj, cj) (by rw [hqs_eq]; simp))
                  dsimp only [brk]; rw [hcyc_sp]; simp; omega
                have hlin_eq : cycOrd.drop brk ++ cycOrd.take brk = (qsRot.map Prod.snd).flatten := by
                  dsimp only [brk, qsRot]
                  rw [hcyc_sp, List.drop_left, List.take_left]
                  simp [List.append_assoc]
                have hlin_perm : (qsRot.map Prod.snd).flatten.Perm cycOrd := by
                  rw [← hlin_eq]
                  exact (List.perm_append_comm).trans (by rw [List.take_append_drop])
                have hlin_nd : (qsRot.map Prod.snd).flatten.Nodup := hlin_perm.nodup_iff.mpr hcycNd
                have hposR : ∀ p ∈ qsRot, 1 ≤ p.2.length := by
                  intro p hp
                  dsimp only [qsRot] at hp
                  have hpin : p ∈ qsFwd := by
                    rw [hqs_eq]; simp only [List.mem_cons, List.mem_append] at hp ⊢
                    rcases hp with rfl | h1 | h2
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr h1)
                    · exact Or.inl h2
                  exact atomRunMatch_snd_pos (hatomsF p hpin)
                have hmemR : ∀ p ∈ (initChainSegs st.tokens r.segs).flatten, p ∈ qsRot ∨ revAtomPair p ∈ qsRot := by
                  intro p hp
                  have h1 := (hmemF p).mpr (Or.inl hp)
                  have hiff : ∀ q, q ∈ qsFwd ↔ q ∈ qsRot := by
                    intro q; dsimp only [qsRot]; rw [hqs_eq]
                    simp only [List.mem_cons, List.mem_append]
                    constructor
                    · rintro (h | rfl | h)
                      · exact Or.inr (Or.inr h)
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inl h)
                    · rintro (rfl | h | h)
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inr (Or.inr h)
                      · exact Or.inl h
                  rcases h1 with h | h
                  · exact Or.inl ((hiff _).mp h)
                  · exact Or.inr ((hiff _).mp h)
                rcases build_pieces_unsplit r.hmatch hge hwf.ids_nd hlin_nd hposR hmemR with
                  ⟨pat, pieces, hraw, hpat, hvalP, hflatP, hndP, hsubP, hlenP⟩
                rcases hgetWord brk hbrk_lt with ⟨patW, w, hrawW, hchkW⟩
                have hpat_eq : pat = patW := by
                  unfold rawPiecesForBreak at hrawW
                  rw [hlin_eq, ← hlin_perm.length_eq] at hrawW
                  exact Option.some.inj (hraw.symm.trans hrawW)
                subst hpat_eq
                have hsortedK : StrictlySorted (startKeys 0 qsRot) := startKeys_strictlySorted 0 qsRot hposR
                have hlenK : (pieces.map (fun p => p.2.1)).length = (startKeys 0 qsRot).length := by
                  rw [List.length_map, hlenP, startKeys_length]
                  have : qsRot.length = qsFwd.length := by dsimp only [qsRot]; rw [hqs_eq]; simp; omega
                  omega
                have hpermK : (pieces.map (fun p => p.2.1)).Perm (startKeys 0 qsRot) :=
                  perm_of_nodup_subset_length hndP hsubP hlenK
                have hrangeK : (startKeys 0 qsRot).flatMap (chunkOfList 0 qsRot) = List.range n := by
                  rw [startKeys_flatMap_chunk 0 qsRot hposR]
                  have hR_sp : (qsFwd.map Prod.fst).flatten =
                      (qsPre.map Prod.fst).flatten ++ 0 :: (qB_tl ++ (qsPost.map Prod.fst).flatten) := by
                    rw [hqs_eq]; simp [hQj_eq]
                  have hrot := forward_rotation_at_zero' (by omega) hpermF hstepF hR_sp
                  simpa [qsRot, hQj_eq, List.append_assoc] using hrot
                rcases pieceWord_lift_sound hpat hvalP hsortedK hpermK hrangeK hchkW with ⟨flF, hlenF_le, hsortF⟩
                refine ⟨flF, ?_, ?_⟩
                · rw [hflatP, hflat_pi] at hsortF; exact hsortF
                · rw [hphi_eq_init]; unfold C at hlenF_le; omega
              | cons a0 qA_tl =>
                -- Subcase B: `Qj = (a0 :: qA_tl) ++ (0 :: qB_tl)` wraps around `n-1 → 0`!
                let qA' := a0 :: qA_tl
                let qB' := 0 :: qB_tl
                have hQj_len2 : 2 ≤ Qj.length := by rw [hQj_eq]; simp; omega
                have hcj_blk : ∃ eL eR, cj = [eL, eR] := by
                  rcases hatomsF (Qj, cj) (by rw [hqs_eq]; simp) with ⟨a, _, hq1⟩ | ⟨l, u, _, hc2, _⟩
                  · dsimp only at hq1; simp [hq1] at hQj_len2
                  · exact ⟨l, u, hc2⟩
                rcases hcj_blk with ⟨eL, eR, hcj_eq⟩
                subst hcj_eq
                let brk := (qsPre.map Prod.snd).flatten.length + 1
                let qsMid := qsPost ++ qsPre
                let qsPieces := (qB', [eR]) :: (qsMid ++ [(qA', [eL])])
                have hcyc_sp : cycOrd = ((qsPre.map Prod.snd).flatten ++ [eL]) ++
                    (eR :: (qsPost.map Prod.snd).flatten) := by
                  rw [← hcycF, hqs_eq]; simp [List.append_assoc]
                have hbrk_lt : brk < cycOrd.length := by
                  dsimp only [brk]; rw [hcyc_sp]; simp
                have hlin_eq : cycOrd.drop brk ++ cycOrd.take brk = (qsPieces.map Prod.snd).flatten := by
                  have hlen_p : ((qsPre.map Prod.snd).flatten ++ [eL]).length = brk := by simp [brk]
                  rw [hcyc_sp, ← hlen_p, List.drop_left, List.take_left]
                  dsimp only [qsPieces, qsMid]; simp [List.append_assoc]
                have hlin_perm : (qsPieces.map Prod.snd).flatten.Perm cycOrd := by
                  rw [← hlin_eq]
                  exact (List.perm_append_comm).trans (by rw [List.take_append_drop])
                have hlin_nd : (qsPieces.map Prod.snd).flatten.Nodup := hlin_perm.nodup_iff.mpr hcycNd
                have hlin_L3 : 3 ≤ (qsPieces.map Prod.snd).flatten.length := by
                  rw [hlin_perm.length_eq]; exact hcycL3
                have hposM : ∀ p ∈ qsMid, 1 ≤ p.2.length := by
                  intro p hp
                  have hpin : p ∈ qsFwd := by
                    rw [hqs_eq]; dsimp only [qsMid] at hp
                    rcases List.mem_append.mp hp with h1 | h2
                    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)
                    · exact List.mem_append_left _ h2
                  exact atomRunMatch_snd_pos (hatomsF p hpin)
                have hiff_fwd : ∀ q, q ∈ qsFwd ↔ q ∈ ((qA' ++ qB', [eL, eR]) :: qsMid) := by
                  intro q; dsimp only [qsMid]; rw [hqs_eq, ← hQj_eq]
                  simp only [List.mem_cons, List.mem_append]
                  constructor
                  · rintro (h | rfl | h)
                    · exact Or.inr (Or.inr h)
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl h)
                  · rintro (rfl | h | h)
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr h)
                    · exact Or.inl h
                have hmemS : ∀ p ∈ (initChainSegs st.tokens r.segs).flatten,
                    p ∈ ((qA' ++ qB', [eL, eR]) :: qsMid) ∨ revAtomPair p ∈ ((qA' ++ qB', [eL, eR]) :: qsMid) := by
                  intro p hp
                  rcases (hmemF p).mpr (Or.inl hp) with h | h
                  · exact Or.inl ((hiff_fwd _).mp h)
                  · exact Or.inr ((hiff_fwd _).mp h)
                have hsplit_in : (qA' ++ qB', [eL, eR]) ∈ (initChainSegs st.tokens r.segs).flatten ∨
                    revAtomPair (qA' ++ qB', [eL, eR]) ∈ (initChainSegs st.tokens r.segs).flatten :=
                  (hmemF (qA' ++ qB', [eL, eR])).mp (Or.inl ((hiff_fwd _).mpr (List.mem_cons_self ..)))
                rcases build_pieces_split r.hmatch hge hwf.ids_nd hlin_nd hlin_L3 hposM hmemS hsplit_in with
                  ⟨pat, pieces, hraw, hpat, hvalP, hflatP, hndP, hsubP, hlenP⟩
                rcases hgetWord brk hbrk_lt with ⟨patW, w, hrawW, hchkW⟩
                have hpat_eq : pat = patW := by
                  unfold rawPiecesForBreak at hrawW
                  rw [hlin_eq, ← hlin_perm.length_eq] at hrawW
                  exact Option.some.inj (hraw.symm.trans hrawW)
                subst hpat_eq
                have hposP : ∀ p ∈ qsPieces, 1 ≤ p.2.length := by
                  intro p hp; dsimp only [qsPieces] at hp
                  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
                  rcases hp with h | hm | h
                  · rw [h]; simp
                  · exact hposM p hm
                  · rw [h]; simp
                have hsortedK : StrictlySorted (startKeys 0 qsPieces) := startKeys_strictlySorted 0 qsPieces hposP
                have hlenK : (pieces.map (fun p => p.2.1)).length = (startKeys 0 qsPieces).length := by
                  rw [List.length_map, hlenP, startKeys_length]
                  have : qsPieces.length = qsFwd.length + 1 := by
                    dsimp only [qsPieces, qsMid]; rw [hqs_eq]; simp; omega
                  omega
                have hpermK : (pieces.map (fun p => p.2.1)).Perm (startKeys 0 qsPieces) :=
                  perm_of_nodup_subset_length hndP hsubP hlenK
                have hrangeK : (startKeys 0 qsPieces).flatMap (chunkOfList 0 qsPieces) = List.range n := by
                  rw [startKeys_flatMap_chunk 0 qsPieces hposP]
                  have hR_sp : (qsFwd.map Prod.fst).flatten =
                      ((qsPre.map Prod.fst).flatten ++ qA') ++ 0 :: (qB_tl ++ (qsPost.map Prod.fst).flatten) := by
                    rw [hqs_eq]; simp [hQj_eq, qA', List.append_assoc]
                  have hrot := forward_rotation_at_zero' (by omega) hpermF hstepF hR_sp
                  simpa [qsPieces, qsMid, qB', List.append_assoc] using hrot
                rcases pieceWord_lift_sound hpat hvalP hsortedK hpermK hrangeK hchkW with ⟨flF, hlenF_le, hsortF⟩
                refine ⟨flF, ?_, ?_⟩
                · rw [hflatP, hflat_pi] at hsortF; exact hsortF
                · rw [hphi_eq_init]; unfold C at hlenF_le; omega
    · rw [hadj] at hleaf; simp at hleaf

end Pancake.Proof
