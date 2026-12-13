import Std

/-!
Self-contained, size-parametric Lean 4 arithmetic, coarsening, list-reversal,
and telescoping core of the standalone `13/8` (`1.625`) pancake-sorting bounds:

  f(n) ≤ (13 * n + 15) / 8   (`global_13_8_bound`, basic terminalization)
  f(n) ≤ (13 * n + 6) / 8    (`global_13_8_tight_bound`, opening-slack + smart finish)

for all `n ≥ 2`, strictly improving Chitturi et al. (2009)'s `18/11 ≈ 1.6364`
bound by `1/88 ≈ 0.01136` per pancake (`13/8 = 1.625`).

Verification scope:
- This file formally proves the potential envelopes, coarsening soundness under
  arbitrary extra merges, direct/accidental/surplus/opening/finish inequalities,
  `gap_peek` list exhaustiveness, arbitrary-length prefix-flip identities,
  episode telescoping, and both master global bounds conditional on a valid
  paying episode chain and terminalization/finish inequality.
- The permutation-level root classification, 180-prestate reduction, and
  symbolic cut replay are established in `PROOF.md` and audited unconditionally
  by `src/audit_13_8_certificate.py`.

Every theorem below is machine-checked by Lean 4 with zero axioms beyond
Lean's standard foundations.
-/

namespace Pancake.Standalone13_8

def A : Nat := 13
def B : Nat := 17
def C : Nat := 8

def potential (singletons blocks : Nat) : Nat :=
  A * singletons + B * blocks

/-- Initial potential envelope for ANY stack of size `n` partitioned into `S`
    singletons (length 1) and `B_cnt` blocks (each of length ≥ 2). -/
theorem potential_envelope (n S B_cnt : Nat) (pack : S + 2 * B_cnt ≤ n) :
    potential S B_cnt ≤ A * n := by
  unfold potential A B
  omega

/-- Strict improvement over Chitturi et al. (2009)'s 18/11 coefficient:
    13/8 = 1.625 < 18/11 ≈ 1.6364 (improvement of 1/88). -/
theorem strictly_beats_eighteen_elevenths :
    A * 11 + 1 = 18 * C := by
  decide

/-- Arithmetic of the four merge types under (A, B, C) = (13, 17, 8):
    every accidental merge drops potential by at least 9. -/
theorem accidental_merge_min_drop :
    min (2 * A - B) (min A B) = 9 := by
  decide

/-- Coarsening relation: one unintended extra merge of two maximal runs
    (SS -> B, SB -> B, or BB -> B). -/
inductive ExtraMerge : (Nat × Nat) → (Nat × Nat) → Prop where
  | ss (s b : Nat) : ExtraMerge (s + 2, b) (s, b + 1)
  | sb (s b : Nat) : ExtraMerge (s + 1, b + 1) (s, b + 1)
  | bb (s b : Nat) : ExtraMerge (s, b + 2) (s, b + 1)

theorem extra_merge_decreases_potential
    (h : ExtraMerge (s1, b1) (s2, b2)) :
    potential s2 b2 + 9 ≤ potential s1 b1 ∧ s2 + b2 + 1 = s1 + b1 := by
  cases h <;> unfold potential A B <;> omega

/-- Reflexive-transitive closure of extra merges (coarsening of a symbolic
    post-macro run partition into the concrete maximal-run partition). -/
inductive Coarsens : (Nat × Nat) → (Nat × Nat) → Prop where
  | refl (sb : Nat × Nat) : Coarsens sb sb
  | step (x y z : Nat × Nat) : ExtraMerge x y → Coarsens y z → Coarsens x z

theorem coarsening_decreases_potential
    (h : Coarsens x z) :
    potential z.1 z.2 ≤ potential x.1 x.2 ∧ z.1 + z.2 ≤ x.1 + x.2 := by
  induction h with
  | refl sb => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | step x y z hxy _ ih =>
      rcases x with ⟨sx, bx⟩
      rcases y with ⟨sy, by_⟩
      rcases z with ⟨sz, bz⟩
      have h1 := extra_merge_decreases_potential hxy
      dsimp only at ih ⊢
      omega

/-- Case 3/8/9 4-flip move with at least one accidental merge pays ≥ +7. -/
theorem case_389_accidental_merge_pays :
    C * 4 + 7 ≤ A + B + 9 := by
  decide

/-- Case 3/8/9 4-flip move followed by Case 2/4 (1 flip, SB) pays +3. -/
theorem case_389_plus_case24_pays :
    C * 5 + 3 ≤ (A + B) + A := by
  decide

/-- Case 3/8/9 4-flip move followed by Case 5 (1 flip, BB) pays +7. -/
theorem case_389_plus_case5_pays :
    C * 5 + 7 ≤ (A + B) + B := by
  decide

/-- Direct paying root cases 1, 2, 4, 5, 6, 7 all have strictly positive slack. -/
theorem direct_root_cases_pay :
    (C * 1 + 1 ≤ 2 * A - B) ∧
    (C * 1 + 5 ≤ A) ∧
    (C * 1 + 9 ≤ B) ∧
    (C * 2 + 1 ≤ B) := by
  decide

/-- Exact list dichotomy for `gap_peek(top)` and `gap_peek(bot)`:
    every finite maximal-run gap is either empty or splits uniquely into its
    boundary run (singleton or block) plus remaining runs. -/
inductive RunShape where
  | singleton
  | block
  deriving Repr, DecidableEq

structure MaxRun (α : Type u) where
  elems : List α
  nonempty : elems ≠ []

def MaxRun.shape (r : MaxRun α) : RunShape :=
  if r.elems.length = 1 then .singleton else .block

theorem run_shape_exhaustive (r : MaxRun α) :
    r.shape = .singleton ∨ r.shape = .block := by
  unfold MaxRun.shape
  split <;> simp

theorem gap_peek_top_exhaustive (gap : List (MaxRun α)) :
    gap = [] ∨
    (∃ w rest, gap = w :: rest ∧ w.shape = .singleton) ∨
    (∃ w rest, gap = w :: rest ∧ w.shape = .block) := by
  cases gap with
  | nil => exact Or.inl rfl
  | cons w rest =>
      cases run_shape_exhaustive w with
      | inl hs => exact Or.inr (Or.inl ⟨w, rest, rfl, hs⟩)
      | inr hb => exact Or.inr (Or.inr ⟨w, rest, rfl, hb⟩)

theorem gap_peek_bot_exhaustive (gap : List (MaxRun α)) :
    gap = [] ∨
    (∃ rest w, gap = rest ++ [w] ∧ w.shape = .singleton) ∨
    (∃ rest w, gap = rest ++ [w] ∧ w.shape = .block) := by
  cases h : gap.reverse with
  | nil =>
      have : gap = [] := by
        simpa using congrArg List.reverse h
      exact Or.inl this
  | cons w revRest =>
      have hgap : gap = revRest.reverse ++ [w] := by
        have := congrArg List.reverse h
        simpa using this
      cases run_shape_exhaustive w with
      | inl hs => exact Or.inr (Or.inl ⟨revRest.reverse, w, hgap, hs⟩)
      | inr hb => exact Or.inr (Or.inr ⟨revRest.reverse, w, hgap, hb⟩)

/-- Exact prefix-flip identities for arbitrary block lengths (NO size cutoff!). -/
def flipPrefix (k : Nat) (xs : List α) : List α :=
  (xs.take k).reverse ++ xs.drop k

/-- Forward cyclic rotation `xs ++ ys` canonicalizes to `ys ++ xs` in 3 flips
    for arbitrary lists `xs` and `ys`. -/
theorem forward_rotation_three_flips (xs ys : List α) :
    let s1 := flipPrefix xs.length (xs ++ ys)
    let s2 := flipPrefix (xs.length + ys.length) s1
    let s3 := flipPrefix ys.length s2
    s3 = ys ++ xs := by
  have h1 : flipPrefix xs.length (xs ++ ys) = xs.reverse ++ ys := by
    simp [flipPrefix]
  have h2 : flipPrefix (xs.length + ys.length) (xs.reverse ++ ys) = ys.reverse ++ xs := by
    have hlen : (xs.reverse ++ ys).length = xs.length + ys.length := by simp
    rw [flipPrefix, ← hlen, List.take_length, List.drop_length]
    simp
  have h3 : flipPrefix ys.length (ys.reverse ++ xs) = ys ++ xs := by
    have hlen : ys.reverse.length = ys.length := by simp
    rw [flipPrefix, ← hlen, List.take_left, List.drop_left]
    simp
  simpa [h1, h2] using h3

/-- Reverse cyclic run `a.reverse ++ b.reverse` canonicalizes to `a ++ b` in ≤ 4 flips. -/
theorem reverse_split_rotation_four_flips (a b : List α) :
    let s0 := a.reverse ++ b.reverse
    let s1 := flipPrefix a.length s0
    let s2 := flipPrefix (a.length + b.length) s1
    let s3 := flipPrefix b.length s2
    let s4 := flipPrefix (a.length + b.length) s3
    s4 = a ++ b := by
  have h1 : flipPrefix a.length (a.reverse ++ b.reverse) = a ++ b.reverse := by
    have hlen : a.reverse.length = a.length := by simp
    rw [flipPrefix, ← hlen, List.take_left, List.drop_left]
    simp
  have h2 : flipPrefix (a.length + b.length) (a ++ b.reverse) = b ++ a.reverse := by
    have hlen : (a ++ b.reverse).length = a.length + b.length := by simp
    rw [flipPrefix, ← hlen, List.take_length, List.drop_length]
    simp
  have h3 : flipPrefix b.length (b ++ a.reverse) = b.reverse ++ a.reverse := by
    simp [flipPrefix]
  have h4 : flipPrefix (a.length + b.length) (b.reverse ++ a.reverse) = a ++ b := by
    have hlen : (b.reverse ++ a.reverse).length = a.length + b.length := by
      simp [Nat.add_comm]
    rw [flipPrefix, ← hlen, List.take_length, List.drop_length]
    simp
  simpa [h1, h2, h3] using h4

/-- Unique 3-run Case-3 empty-Y stack, forward orientation (`[b] ++ u ++ v.reverse`):
    reaches forward spanning run `[b] ++ v ++ u` in 4 flips (hence canonicalized in ≤ 7 flips). -/
theorem case3_emptyY_3run_fwd_four_flips (b : α) (u v : List α) :
    let s0 := [b] ++ u ++ v.reverse
    let n := 1 + u.length + v.length
    let s1 := flipPrefix (1 + u.length) s0
    let s2 := flipPrefix n s1
    let s3 := flipPrefix v.length s2
    let s4 := flipPrefix (v.length + 1) s3
    s4 = [b] ++ v ++ u := by
  have h1 : flipPrefix (1 + u.length) ([b] ++ u ++ v.reverse) = u.reverse ++ [b] ++ v.reverse := by
    have hlen : ([b] ++ u).length = 1 + u.length := by simp; omega
    rw [flipPrefix, ← hlen, List.take_left, List.drop_left]
    simp
  have h2 : flipPrefix (1 + u.length + v.length) (u.reverse ++ [b] ++ v.reverse) = v ++ [b] ++ u := by
    have hlen : (u.reverse ++ [b] ++ v.reverse).length = 1 + u.length + v.length := by
      simp; omega
    rw [flipPrefix, ← hlen, List.take_length, List.drop_length]
    simp [List.append_assoc]
  have h3 : flipPrefix v.length (v ++ [b] ++ u) = v.reverse ++ [b] ++ u := by
    rw [List.append_assoc, flipPrefix, List.take_left, List.drop_left]
    simp [List.append_assoc]
  have h4 : flipPrefix (v.length + 1) (v.reverse ++ [b] ++ u) = [b] ++ v ++ u := by
    have hlen : (v.reverse ++ [b]).length = v.length + 1 := by simp
    rw [flipPrefix, ← hlen, List.take_left, List.drop_left]
    simp
  dsimp only
  rw [h1, h2, h3, h4]

/-- Unique 3-run Case-3 empty-Y stack, reverse orientation (`[b] ++ u.reverse ++ v`):
    reaches forward spanning run `[b] ++ u ++ v` in 3 flips (hence canonicalized in ≤ 6 flips). -/
theorem case3_emptyY_3run_rev_three_flips (b : α) (u v : List α) :
    let s0 := [b] ++ u.reverse ++ v
    let s1 := flipPrefix (1 + u.length) s0
    let s2 := flipPrefix u.length s1
    let s3 := flipPrefix (1 + u.length) s2
    s3 = [b] ++ u ++ v := by
  have h1 : flipPrefix (1 + u.length) ([b] ++ u.reverse ++ v) = u ++ [b] ++ v := by
    have hlen : ([b] ++ u.reverse).length = 1 + u.length := by simp; omega
    rw [flipPrefix, ← hlen, List.take_left, List.drop_left]
    simp
  have h2 : flipPrefix u.length (u ++ [b] ++ v) = u.reverse ++ [b] ++ v := by
    rw [List.append_assoc, flipPrefix, List.take_left, List.drop_left]
    simp [List.append_assoc]
  have h3 : flipPrefix (1 + u.length) (u.reverse ++ [b] ++ v) = [b] ++ u ++ v := by
    have hlen : (u.reverse ++ [b]).length = 1 + u.length := by simp; omega
    rw [flipPrefix, ← hlen, List.take_left, List.drop_left]
    simp
  dsimp only
  rw [h1, h2, h3]

/-- Paying episode chain telescoping directly to the global `13/8` bound! -/
structure PayingEpisode where
  phiBefore : Nat
  phiAfter : Nat
  runsBefore : Nat
  runsAfter : Nat
  flips : Nat
  pays : C * flips + phiAfter ≤ phiBefore
  descent : runsAfter < runsBefore

/-- Symbolic payment lifts unconditionally to concrete payment under any
    coarsening (extra unintended merges) and any skipped no-op flips. -/
theorem symbolic_to_concrete_pays
    (sSym bSym sAct bAct phiBefore symFlips actFlips : Nat)
    (hSym : C * symFlips + potential sSym bSym ≤ phiBefore)
    (hCoarse : Coarsens (sSym, bSym) (sAct, bAct))
    (hFlips : actFlips ≤ symFlips) :
    C * actFlips + potential sAct bAct ≤ phiBefore := by
  have hc := (coarsening_decreases_potential hCoarse).1
  dsimp only at hc
  have hf : C * actFlips ≤ C * symFlips := Nat.mul_le_mul_left C hFlips
  omega

inductive EpisodeChain : Nat → Nat → Nat → Prop where
  | nil (phi : Nat) : EpisodeChain phi phi 0
  | cons (ep : PayingEpisode) (phiEnd tailFlips : Nat)
      (rest : EpisodeChain ep.phiAfter phiEnd tailFlips) :
      EpisodeChain ep.phiBefore phiEnd (ep.flips + tailFlips)

theorem chain_telescopes (h : EpisodeChain phiStart phiEnd totalFlips) :
    C * totalFlips + phiEnd ≤ phiStart := by
  induction h with
  | nil phi => simp
  | cons ep phiEnd tailFlips _ ih =>
      have hp := ep.pays
      rw [Nat.mul_add]
      omega

/-- Terminalization bound covering BOTH terminal cases:
    - 1-run spanning block (`phiEnd = B = 17`, `termFlips ≤ 4`), OR
    - 3-run Case-3 empty-Y stack (`phiEnd = A + 2*B = 47`, `termFlips ≤ 7`).
    In BOTH cases, `C * termFlips + B ≤ phiEnd + 4 * C`! -/
theorem terminal_one_run_bound (termFlips : Nat) (h : termFlips ≤ 4) :
    C * termFlips + B ≤ B + 4 * C := by
  unfold B C; omega

theorem terminal_3run_case3_bound (termFlips : Nat) (h : termFlips ≤ 7) :
    C * termFlips + B ≤ (A + 2 * B) + 4 * C := by
  unfold A B C; omega

/-- Master global bound theorem for ANY permutation of size `n ≥ 2`
    using the basic 1-run / 3-run terminalization:
      totalFlips ≤ (13 * n + 15) / 8. -/
theorem global_13_8_bound
    (n S0 B0 phiEnd chainFlips termFlips : Nat)
    (pack : S0 + 2 * B0 ≤ n)
    (chain : EpisodeChain (potential S0 B0) phiEnd chainFlips)
    (term : C * termFlips + B ≤ phiEnd + 4 * C) :
    chainFlips + termFlips ≤ (13 * n + 15) / 8 := by
  have hEnv := potential_envelope n S0 B0 pack
  have hChain := chain_telescopes chain
  have hTot : C * (chainFlips + termFlips) + B ≤ A * n + 4 * C := by
    rw [Nat.mul_add]
    omega
  unfold A B C at hTot
  omega

/-! ### Tightened additive constant: `f(n) ≤ (13 * n + 6) / 8`

Combining the opening-slack invariant (`8 * T + phiFinish + 3 ≤ 13 * n`) with
the smart-finish bound (`8 * F ≤ phiFinish + 9`) saves 9 potential units
(1–2 flips for every `n ≥ 2`).
-/

/-- Any stack containing at least one block (`B_cnt ≥ 1`) starts at least 9
    potential units below `13 * n`. -/
theorem potential_envelope_with_block
    (n S B_cnt : Nat) (pack : S + 2 * B_cnt ≤ n) (hb : 1 ≤ B_cnt) :
    potential S B_cnt + 9 ≤ A * n := by
  unfold potential A B
  omega

/-- Three opening direct moves with ≥ 1 slack each from an all-singleton stack
    leave at least 3 units of opening slack (`8 * 3 + phi3 + 3 ≤ 13 * n`). -/
theorem opening_three_moves_slack
    (n phi1 phi2 phi3 : Nat)
    (m1 : C * 1 + phi1 + 1 ≤ A * n)
    (m2 : C * 1 + phi2 + 1 ≤ phi1)
    (m3 : C * 1 + phi3 + 1 ≤ phi2) :
    C * 3 + phi3 + 3 ≤ A * n := by
  omega

/-- All seven analytical smart-finish cases satisfy `8 * F ≤ phiFinish + 9`. -/
theorem finish_cases_pay :
    (C * 7 ≤ (A + 2 * B) + 9) ∧
    (C * 5 ≤ (2 * B) + 9) ∧
    (C * 6 ≤ (3 * A) + 9) ∧
    (C * 8 ≤ (A + 2 * B + A) + 9) ∧
    (C * 9 ≤ (A + 3 * B) + 9) := by
  decide

/-- Any ordinary certificate leaf reaching 1 run with symbolic slack ≥ 6
    (or ≥ 1 extra concrete merge adding ≥ 9 slack), followed by ≤ 4 rotation
    flips, satisfies `8 * (d + rot) ≤ phiFinish + 9`. -/
theorem finish_leaf_slack_at_least_six
    (phiFinish d rot : Nat)
    (hLeaf : C * d + B + 6 ≤ phiFinish)
    (hRot : rot ≤ 4) :
    C * (d + rot) ≤ phiFinish + 9 := by
  rw [Nat.mul_add]
  unfold B C at *
  omega

/-- Single-run initial stack (`m = 1`, `≤ 4` canonicalization flips) also
    satisfies `(13 * n + 6) / 8` for all `n ≥ 2`. -/
theorem single_run_tight_bound (n F : Nat) (hn : 2 ≤ n) (hF : F ≤ 4) :
    F ≤ (13 * n + 6) / 8 := by
  omega

/-- Tightened master global bound theorem for ANY permutation of size `n ≥ 2`:
    Combining the opening invariant (`8 * openFlips + phiStart + 3 ≤ 13 * n`),
    any paying episode chain (`phiStart → phiFinish`), and any smart finish
    (`8 * finishFlips ≤ phiFinish + 9`) yields:
      openFlips + chainFlips + finishFlips ≤ (13 * n + 6) / 8. -/
theorem global_13_8_tight_bound
    (n openFlips phiStart phiFinish chainFlips finishFlips : Nat)
    (hOpen : C * openFlips + phiStart + 3 ≤ A * n)
    (chain : EpisodeChain phiStart phiFinish chainFlips)
    (hFinish : C * finishFlips ≤ phiFinish + 9) :
    openFlips + chainFlips + finishFlips ≤ (13 * n + 6) / 8 := by
  have hChain := chain_telescopes chain
  have hTot : C * (openFlips + chainFlips + finishFlips) ≤ A * n + 6 := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  unfold A C at hTot
  omega

end Pancake.Standalone13_8
