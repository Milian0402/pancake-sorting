import PancakeProof.OpeningSlack
import PancakeProof.RootStates

/-!
Cases 3, 8, and 9:
- Empty-`Y` realization into `rootState (.emptyY sec)`
- 4-flip probe identities (`four_flips_3_9`, `four_flips_8`)
- Accidental merge (4 flips, potential drop ≥ 39 ≥ 32)
- Post-4-flip Case 2 / 4 / 5 direct surplus move (5 flips, potential drop ≥ 43 ≥ 40)
- Post-4-flip Case 1 / 3 / 6 / 7 / 8 / 9 exact realization lifting into one of the 204
  typed symbolic prestates `RootId`
- Master theorem `root_step_or_prestate`
-/

namespace Pancake.Proof

open Standalone13_8

/-! ### Basic helper lemmas for `revSeg`, `normEdge`, and `extEnv` -/

theorem revSeg_append (xs ys : List (List Nat)) :
    revSeg (xs ++ ys) = revSeg ys ++ revSeg xs := by
  simp [revSeg, List.map_append, List.reverse_append]

theorem revSeg_cons (r : List Nat) (xs : List (List Nat)) :
    revSeg (r :: xs) = revSeg xs ++ [r.reverse] := by
  simp [revSeg]

theorem revSeg_revSeg (xs : List (List Nat)) :
    revSeg (revSeg xs) = xs := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    rw [revSeg_cons, revSeg_append, ih]
    simp [revSeg]

theorem revSeg_length (xs : List (List Nat)) : (revSeg xs).length = xs.length := by
  simp [revSeg]

theorem revSeg_split_one {X a b : List (List Nat)} {t : List Nat}
    (h : revSeg X = a ++ t :: b) :
    X = revSeg b ++ t.reverse :: revSeg a := by
  have h1 := congrArg revSeg h
  rw [revSeg_revSeg, revSeg_append, revSeg_cons, List.append_assoc] at h1
  simpa using h1

theorem revSeg_split_two {X a b c : List (List Nat)} {t1 t2 : List Nat}
    (h : revSeg X = a ++ t1 :: (b ++ t2 :: c)) :
    X = revSeg c ++ t2.reverse :: (revSeg b ++ t1.reverse :: revSeg a) := by
  have h1 := congrArg revSeg h
  rw [revSeg_revSeg, revSeg_append, revSeg_cons, revSeg_append, revSeg_cons] at h1
  simpa [List.append_assoc] using h1

theorem reverse_blk (a b : Nat) (mid : List Nat) :
    (a :: mid ++ [b]).reverse = b :: mid.reverse ++ [a] := by
  simp [List.reverse_append]

theorem blk_endpoints_eq {a1 a2 b1 b2 : Nat} {m1 m2 : List Nat}
    (h : a1 :: m1 ++ [a2] = b1 :: m2 ++ [b2]) : a1 = b1 ∧ a2 = b2 := by
  have hh : a1 = b1 := (List.cons.inj h).1
  have hl := congrArg List.getLast? h
  rw [getLast?_cons_append_singleton, getLast?_cons_append_singleton] at hl
  exact ⟨hh, Option.some.inj hl⟩

theorem cycAdj_normEdge {n : Nat} {env : Nat → Nat} {u v : Nat}
    (h : cycAdj n (env u) (env v)) :
    cycAdj n (env (normEdge u v).1) (env (normEdge u v).2) := by
  rw [normEdge_eq]
  split
  · exact h
  · exact cycAdj_symm h

def extEnv (env0 : Nat → Nat) (v5 v6 v7 v8 v9 v10 : Nat) (id : Nat) : Nat :=
  match id with
  | 5 => v5
  | 6 => v6
  | 7 => v7
  | 8 => v8
  | 9 => v9
  | 10 => v10
  | k => env0 k

theorem extEnv_base_edges {n : Nat} {sec : Sec389} {env0 : Nat → Nat} {v5 v6 v7 v8 v9 v10 : Nat}
    (hb : ∀ e ∈ baseEdges sec, cycAdj n (env0 e.1) (env0 e.2)) :
    ∀ e ∈ baseEdges sec,
      cycAdj n (extEnv env0 v5 v6 v7 v8 v9 v10 e.1) (extEnv env0 v5 v6 v7 v8 v9 v10 e.2) := by
  intro e he
  cases sec with
  | s3 =>
    simp only [baseEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hb (0, 2) (by simp [baseEdges])
    · exact hb (0, 4) (by simp [baseEdges])
  | s8 =>
    simp only [baseEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hb (0, 3) (by simp [baseEdges])
    · exact hb (1, 4) (by simp [baseEdges])
  | s9 =>
    simp only [baseEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hb (0, 4) (by simp [baseEdges])
    · exact hb (1, 2) (by simp [baseEdges])

theorem extEnv_mL {sec : Sec389} {env0 : Nat → Nat} {v5 v6 v7 v8 v9 v10 : Nat} :
    extEnv env0 v5 v6 v7 v8 v9 v10 (mLOf sec) = env0 (mLOf sec) := by
  cases sec <;> rfl

theorem extEnv_mR {sec : Sec389} {env0 : Nat → Nat} {v5 v6 v7 v8 v9 v10 : Nat} :
    extEnv env0 v5 v6 v7 v8 v9 v10 (mROf sec) = env0 (mROf sec) := by
  cases sec <;> rfl

/-! ### 4-flip probe list identities -/

def fl39 (r0 xf r1 ry yf r2 : List Nat) : List Nat :=
  [ (r0 ++ xf ++ r1).length,
    (r1 ++ xf).length,
    (xf ++ r1 ++ r0 ++ ry ++ yf ++ r2).length,
    (r2 ++ yf ++ ry).length ]

theorem four_flips_3_9 (r0 xf r1 ry yf r2 zf : List Nat) :
    applyFlips (fl39 r0 xf r1 ry yf r2) (r0 ++ xf ++ r1 ++ ry ++ yf ++ r2 ++ zf) =
    ry ++ yf ++ (r2 ++ r0 ++ r1.reverse) ++ xf.reverse ++ zf := by
  simp only [fl39, applyFlips]
  -- Flip 1: cut after r1
  have h1 : r0 ++ xf ++ r1 ++ ry ++ yf ++ r2 ++ zf =
      (r0 ++ xf ++ r1) ++ (ry ++ yf ++ r2 ++ zf) := by simp [List.append_assoc]
  rw [h1, flipPrefix_append_left]
  -- Flip 2: cut after xf.reverse
  have h2 : (r0 ++ xf ++ r1).reverse ++ (ry ++ yf ++ r2 ++ zf) =
      (r1.reverse ++ xf.reverse) ++ (r0.reverse ++ ry ++ yf ++ r2 ++ zf) := by
    simp [List.reverse_append, List.append_assoc]
  have hl2 : (r1.reverse ++ xf.reverse).length = (r1 ++ xf).length := by simp
  rw [h2, ← hl2, flipPrefix_append_left]
  -- Flip 3: cut after r2
  have h3 : (r1.reverse ++ xf.reverse).reverse ++ (r0.reverse ++ ry ++ yf ++ r2 ++ zf) =
      (xf ++ r1 ++ r0.reverse ++ ry ++ yf ++ r2) ++ zf := by
    simp [List.reverse_append, List.append_assoc]
  have hl3 : (xf ++ r1 ++ r0.reverse ++ ry ++ yf ++ r2).length =
      (xf ++ r1 ++ r0 ++ ry ++ yf ++ r2).length := by simp
  rw [h3, ← hl3, flipPrefix_append_left]
  -- Flip 4: cut after ry.reverse
  have h4 : (xf ++ r1 ++ r0.reverse ++ ry ++ yf ++ r2).reverse ++ zf =
      (r2.reverse ++ yf.reverse ++ ry.reverse) ++ (r0 ++ r1.reverse ++ xf.reverse ++ zf) := by
    simp [List.reverse_append, List.append_assoc]
  have hl4 : (r2.reverse ++ yf.reverse ++ ry.reverse).length = (r2 ++ yf ++ ry).length := by simp
  rw [h4, ← hl4, flipPrefix_append_left]
  simp [List.reverse_append, List.append_assoc]

def fl8 (r0 xf r1 ry yf r2 : List Nat) : List Nat :=
  [ (r0 ++ xf ++ r1 ++ ry ++ yf ++ r2).length,
    (r2 ++ yf ++ ry ++ r1 ++ xf).length,
    (xf ++ r1 ++ ry ++ yf ++ r2 ++ r0).length,
    (r0 ++ r2 ++ yf ++ ry).length ]

theorem four_flips_8 (r0 xf r1 ry yf r2 zf : List Nat) :
    applyFlips (fl8 r0 xf r1 ry yf r2) (r0 ++ xf ++ r1 ++ ry ++ yf ++ r2 ++ zf) =
    ry ++ yf ++ (r2 ++ r0.reverse ++ r1.reverse) ++ xf.reverse ++ zf := by
  simp only [fl8, applyFlips]
  -- Flip 1: cut after r2
  have h1 : r0 ++ xf ++ r1 ++ ry ++ yf ++ r2 ++ zf =
      (r0 ++ xf ++ r1 ++ ry ++ yf ++ r2) ++ zf := by simp [List.append_assoc]
  rw [h1, flipPrefix_append_left]
  -- Flip 2: cut after xf.reverse
  have h2 : (r0 ++ xf ++ r1 ++ ry ++ yf ++ r2).reverse ++ zf =
      (r2.reverse ++ yf.reverse ++ ry.reverse ++ r1.reverse ++ xf.reverse) ++ (r0.reverse ++ zf) := by
    simp [List.reverse_append, List.append_assoc]
  have hl2 : (r2.reverse ++ yf.reverse ++ ry.reverse ++ r1.reverse ++ xf.reverse).length =
      (r2 ++ yf ++ ry ++ r1 ++ xf).length := by simp
  rw [h2, ← hl2, flipPrefix_append_left]
  -- Flip 3: cut after r0.reverse
  have h3 : (r2.reverse ++ yf.reverse ++ ry.reverse ++ r1.reverse ++ xf.reverse).reverse ++
      (r0.reverse ++ zf) =
      (xf ++ r1 ++ ry ++ yf ++ r2 ++ r0.reverse) ++ zf := by
    simp [List.reverse_append, List.append_assoc]
  have hl3 : (xf ++ r1 ++ ry ++ yf ++ r2 ++ r0.reverse).length =
      (xf ++ r1 ++ ry ++ yf ++ r2 ++ r0).length := by simp
  rw [h3, ← hl3, flipPrefix_append_left]
  -- Flip 4: cut after ry.reverse
  have h4 : (xf ++ r1 ++ ry ++ yf ++ r2 ++ r0.reverse).reverse ++ zf =
      (r0 ++ r2.reverse ++ yf.reverse ++ ry.reverse) ++ (r1.reverse ++ xf.reverse ++ zf) := by
    simp [List.reverse_append, List.append_assoc]
  have hl4 : (r0 ++ r2.reverse ++ yf.reverse ++ ry.reverse).length =
      (r0 ++ r2 ++ yf ++ ry).length := by simp
  rw [h4, ← hl4, flipPrefix_append_left]
  simp [List.reverse_append, List.append_assoc]

/-! ### Locating runs inside `Y' ++ M_new :: (revSeg X ++ Z)` -/

theorem split_append_elem {α : Type u} {A B pre post : List α} {t : α}
    (h : A ++ B = pre ++ t :: post) :
    (∃ a b, A = a ++ t :: b ∧ pre = a ∧ pre.length < A.length) ∨
    (∃ a b, B = a ++ t :: b ∧ pre = A ++ a ∧ pre.length = A.length + a.length) := by
  by_cases hlt : pre.length < A.length
  · left
    have htake : A.take pre.length = pre := by
      have ht := congrArg (List.take pre.length) h
      rw [List.take_append_of_le_length (by omega), List.take_left] at ht
      exact ht
    have hdrop : A.drop pre.length ++ B = t :: post := by
      have hd := congrArg (List.drop pre.length) h
      rw [List.drop_append_of_le_length (by omega), List.drop_left] at hd
      exact hd
    have hdne : A.drop pre.length ≠ [] := by
      intro hnil
      have := List.length_drop (l := A) (i := pre.length)
      rw [hnil] at this; simp at this; omega
    cases hda : A.drop pre.length with
    | nil => exact False.elim (hdne hda)
    | cons x xs =>
      rw [hda, List.cons_append] at hdrop
      cases hdrop
      refine ⟨pre, xs, ?_, rfl, hlt⟩
      have := List.take_append_drop pre.length A
      rw [htake, hda] at this
      exact this.symm
  · right
    have hle : A.length ≤ pre.length := by omega
    have htake : pre.take A.length = A := by
      have ht := congrArg (List.take A.length) h
      rw [List.take_left, List.take_append_of_le_length hle] at ht
      exact ht.symm
    have hdrop : B = pre.drop A.length ++ t :: post := by
      have hd := congrArg (List.drop A.length) h
      rw [List.drop_left, List.drop_append_of_le_length hle] at hd
      exact hd
    refine ⟨pre.drop A.length, post, hdrop, ?_, by simp; omega⟩
    have := List.take_append_drop A.length pre
    rw [htake] at this
    exact this.symm

/-- Exact position of a run `t` inside `Y' ++ M_new :: (revSeg X ++ Z)`. -/
inductive LocInP (X Y' Z : List (List Nat)) (M_new : List Nat) (t : List Nat) (pre : List (List Nat)) : Prop where
  | inG1 (a b : List (List Nat)) : Y' = a ++ t :: b → pre.length = a.length → a.length < Y'.length → LocInP X Y' Z M_new t pre
  | isM : t = M_new → pre.length = Y'.length → LocInP X Y' Z M_new t pre
  | inG0 (a b : List (List Nat)) : revSeg X = a ++ t :: b → pre.length = Y'.length + 1 + a.length → a.length < X.length → LocInP X Y' Z M_new t pre
  | inG2 (a b : List (List Nat)) : Z = a ++ t :: b → pre.length = Y'.length + 1 + X.length + a.length → LocInP X Y' Z M_new t pre

theorem locate_in_P {X Y' Z : List (List Nat)} {M_new t : List Nat} {pre post : List (List Nat)}
    (h : Y' ++ M_new :: (revSeg X ++ Z) = pre ++ t :: post) :
    LocInP X Y' Z M_new t pre := by
  rcases split_append_elem h with ⟨a, b, hY, hpre, hlt⟩ | ⟨a, b, hrest, hpre, hlen⟩
  · exact LocInP.inG1 a b hY (by rw [hpre]) (by rw [← hpre]; exact hlt)
  · cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hrest
      exact LocInP.isM hrest.1.symm (by simp [hlen])
    | cons m a' =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      rcases split_append_elem hrest.2 with ⟨c, d, hX, ha', hlt⟩ | ⟨c, d, hZ, ha', hlen'⟩
      · have hclt : c.length < X.length := by
          rw [revSeg_length] at hlt; rw [← ha']; exact hlt
        exact LocInP.inG0 c d hX (by simp [hlen, ha']; omega) hclt
      · rw [revSeg_length] at hlen'
        exact LocInP.inG2 c d hZ (by simp [hlen, hlen']; omega)

/-! ### Realization builders for `baseToksB` and `baseToksS` -/

theorem segsMatch_insert_base {env : Nat → Nat}
    {tok0 tok1 tokY tok2 : SymTok} {r0 r1 ry r2 : List Nat}
    {X Y' Z : List (List Nat)}
    {tsX tsY tsZ : List SymTok} {ssX ssY ssZ : List (List (List Nat))}
    (ht0 : TokMatches env tok0 [r0])
    (ht1 : TokMatches env tok1 [r1])
    (htY : TokMatches env tokY [ry])
    (ht2 : TokMatches env tok2 [r2])
    (hmX : SegsMatch env tsX ssX) (hfX : ssX.flatten = X)
    (hmY : SegsMatch env tsY ssY) (hfY : ssY.flatten = Y')
    (hmZ : SegsMatch env tsZ ssZ) (hfZ : ssZ.flatten = Z) :
    let ts := [tok0] ++ tsX ++ [tok1, tokY] ++ tsY ++ [tok2] ++ tsZ
    let ss := [[r0]] ++ ssX ++ [[r1], [ry]] ++ ssY ++ [[r2]] ++ ssZ
    SegsMatch env ts ss ∧
    ss.flatten = r0 :: (X ++ r1 :: (ry :: Y' ++ r2 :: Z)) := by
  dsimp only
  constructor
  · have hA : SegsMatch env [tok0] [[r0]] := ⟨ht0, trivial⟩
    have hB : SegsMatch env [tok1, tokY] [[r1], [ry]] := ⟨ht1, htY, trivial⟩
    have hC : SegsMatch env [tok2] [[r2]] := ⟨ht2, trivial⟩
    have h1 := segsMatch_append hA hmX
    have h2 := segsMatch_append h1 hB
    have h3 := segsMatch_append h2 hmY
    have h4 := segsMatch_append h3 hC
    exact segsMatch_append h4 hmZ
  · simp [List.flatten_append, hfX, hfY, hfZ, List.append_assoc]

theorem gap_match_empty (env : Nat → Nat) (G : List (List Nat)) :
    SegsMatch env [.gap] [G] ∧ [G].flatten = G :=
  ⟨⟨trivial, trivial⟩, by simp⟩

theorem gap_match_one {env : Nat → Nat} {t : SymTok} {r : List Nat} {A B : List (List Nat)}
    (ht : TokMatches env t [r]) :
    SegsMatch env [.gap, t, .gap] [A, [r], B] ∧ [A, [r], B].flatten = A ++ r :: B :=
  ⟨⟨trivial, ht, trivial, trivial⟩, by simp⟩

theorem gap_match_two {env : Nat → Nat} {t1 t2 : SymTok} {r1 r2 : List Nat}
    {A B C : List (List Nat)}
    (ht1 : TokMatches env t1 [r1]) (ht2 : TokMatches env t2 [r2]) :
    SegsMatch env [.gap, t1, .gap, t2, .gap] [A, [r1], B, [r2], C] ∧
    [A, [r1], B, [r2], C].flatten = A ++ r1 :: (B ++ r2 :: C) :=
  ⟨⟨trivial, ht1, trivial, ht2, trivial, trivial⟩, by simp⟩

/-- Helper matching `baseToksB` / `baseToksS` shape:
    `[tok0, .gap, tok1, tokY, .gap, tok2, .gap]` with non-gap `tok0, tok1, tokY, tok2`. -/
def baseLayout (sec : Sec389) (tokY : SymTok) : List SymTok :=
  match sec with
  | .s3 => [.sing 0, .gap, .blk 1 2, tokY, .gap, .blk 3 4, .gap]
  | .s8 => [.blk 0 1, .gap, .blk 2 3, tokY, .gap, .sing 4, .gap]
  | .s9 => [.blk 0 1, .gap, .sing 2, tokY, .gap, .blk 3 4, .gap]

theorem baseLayout_B (sec : Sec389) : baseLayout sec (.blk 5 6) = baseToksB sec := by
  cases sec <;> rfl

theorem baseLayout_S (sec : Sec389) : baseLayout sec (.sing 5) = baseToksS sec := by
  cases sec <;> rfl

def tok0Of : Sec389 → SymTok | .s3 => .sing 0 | .s8 => .blk 0 1 | .s9 => .blk 0 1
def tok1Of : Sec389 → SymTok | .s3 => .blk 1 2 | .s8 => .blk 2 3 | .s9 => .sing 2
def tok2Of : Sec389 → SymTok | .s3 => .blk 3 4 | .s8 => .sing 4 | .s9 => .blk 3 4

theorem insertOne_baseLayout (sec : Sec389) (tokY t : SymTok) (hY : tokY ≠ .gap) (g : Gap3) :
    insertOneInGap (baseLayout sec tokY) g t =
    match g with
    | .g0 => [tok0Of sec] ++ [.gap, t, .gap] ++ [tok1Of sec, tokY] ++ [.gap] ++ [tok2Of sec] ++ [.gap]
    | .g1 => [tok0Of sec] ++ [.gap] ++ [tok1Of sec, tokY] ++ [.gap, t, .gap] ++ [tok2Of sec] ++ [.gap]
    | .g2 => [tok0Of sec] ++ [.gap] ++ [tok1Of sec, tokY] ++ [.gap] ++ [tok2Of sec] ++ [.gap, t, .gap] := by
  cases tokY with
  | gap => exact False.elim (hY rfl)
  | sing _ => cases sec <;> cases g <;> rfl
  | blk _ _ => cases sec <;> cases g <;> rfl

theorem insertTwo_baseLayout (sec : Sec389) (tokY t1 t2 : SymTok) (hY : tokY ≠ .gap) (g : Gap3) :
    insertTwoInGap (baseLayout sec tokY) g t1 t2 =
    match g with
    | .g0 => [tok0Of sec] ++ [.gap, t1, .gap, t2, .gap] ++ [tok1Of sec, tokY] ++ [.gap] ++ [tok2Of sec] ++ [.gap]
    | .g1 => [tok0Of sec] ++ [.gap] ++ [tok1Of sec, tokY] ++ [.gap, t1, .gap, t2, .gap] ++ [tok2Of sec] ++ [.gap]
    | .g2 => [tok0Of sec] ++ [.gap] ++ [tok1Of sec, tokY] ++ [.gap] ++ [tok2Of sec] ++ [.gap, t1, .gap, t2, .gap] := by
  cases tokY with
  | gap => exact False.elim (hY rfl)
  | sing _ => cases sec <;> cases g <;> rfl
  | blk _ _ => cases sec <;> cases g <;> rfl

theorem insertTwoDiff_baseLayout (sec : Sec389) (tokY tA tB : SymTok) (hY : tokY ≠ .gap)
    (gA gB : Gap3) (hne : gA ≠ gB) (htA : tA ≠ .gap) (htB : tB ≠ .gap) :
    insertTwoDiffGaps (baseLayout sec tokY) gA gB tA tB =
    match gA, gB with
    | .g0, .g1 => [tok0Of sec] ++ [.gap, tA, .gap] ++ [tok1Of sec, tokY] ++ [.gap, tB, .gap] ++ [tok2Of sec] ++ [.gap]
    | .g0, .g2 => [tok0Of sec] ++ [.gap, tA, .gap] ++ [tok1Of sec, tokY] ++ [.gap] ++ [tok2Of sec] ++ [.gap, tB, .gap]
    | .g1, .g0 => [tok0Of sec] ++ [.gap, tB, .gap] ++ [tok1Of sec, tokY] ++ [.gap, tA, .gap] ++ [tok2Of sec] ++ [.gap]
    | .g1, .g2 => [tok0Of sec] ++ [.gap] ++ [tok1Of sec, tokY] ++ [.gap, tA, .gap] ++ [tok2Of sec] ++ [.gap, tB, .gap]
    | .g2, .g0 => [tok0Of sec] ++ [.gap, tB, .gap] ++ [tok1Of sec, tokY] ++ [.gap] ++ [tok2Of sec] ++ [.gap, tA, .gap]
    | .g2, .g1 => [tok0Of sec] ++ [.gap] ++ [tok1Of sec, tokY] ++ [.gap, tB, .gap] ++ [tok2Of sec] ++ [.gap, tA, .gap]
    | _, _ => [] := by
  cases tokY with
  | gap => exact False.elim (hY rfl)
  | sing _ =>
    cases tA with
    | gap => exact False.elim (htA rfl)
    | sing _ | blk _ _ =>
      cases tB with
      | gap => exact False.elim (htB rfl)
      | sing _ | blk _ _ =>
        cases sec <;> cases gA <;> cases gB <;> first | exact False.elim (hne rfl) | rfl
  | blk _ _ =>
    cases tA with
    | gap => exact False.elim (htA rfl)
    | sing _ | blk _ _ =>
      cases tB with
      | gap => exact False.elim (htB rfl)
      | sing _ | blk _ _ =>
        cases sec <;> cases gA <;> cases gB <;> first | exact False.elim (hne rfl) | rfl

/-! ### Unified post-4-flip probe context (`ProbeCtx`) and master dispatcher -/

structure ProbeCtx (n : Nat) (pi : List Nat) (sec : Sec389) where
  X : List (List Nat)
  Y' : List (List Nat)
  Z : List (List Nat)
  r0 : List Nat
  r1 : List Nat
  r2 : List Nat
  ry : List Nat
  M_new : List Nat
  fl4 : List Nat
  env0 : Nat → Nat
  hfl4_len : fl4.length = 4
  hmr_pi : maximalRuns n pi = r0 :: (X ++ r1 :: (ry :: Y' ++ r2 :: Z))
  hM_ends : ∃ midM, M_new = env0 (mLOf sec) :: midM ++ [env0 (mROf sec)]
  ht0 : TokMatches env0 (tok0Of sec) [r0]
  ht1 : TokMatches env0 (tok1Of sec) [r1]
  ht2 : TokMatches env0 (tok2Of sec) [r2]
  hbase : ∀ e ∈ baseEdges sec, cycAdj n (env0 e.1) (env0 e.2)
  hflatP : (ry :: (Y' ++ M_new :: (revSeg X ++ Z))).flatten = applyFlips fl4 pi
  hvalP : ∀ r ∈ ry :: (Y' ++ M_new :: (revSeg X ++ Z)), IsCycRun n r
  hphiP : phiRuns (ry :: (Y' ++ M_new :: (revSeg X ++ Z))) + 30 = phiPerm n pi
  hlenP : (ry :: (Y' ++ M_new :: (revSeg X ++ Z))).length + 2 = (maximalRuns n pi).length

theorem tokMatches_extEnv_base {sec : Sec389} {env0 : Nat → Nat} {v5 v6 v7 v8 v9 v10 : Nat}
    {r0 r1 r2 : List Nat}
    (ht0 : TokMatches env0 (tok0Of sec) [r0])
    (ht1 : TokMatches env0 (tok1Of sec) [r1])
    (ht2 : TokMatches env0 (tok2Of sec) [r2]) :
    let env := extEnv env0 v5 v6 v7 v8 v9 v10
    TokMatches env (tok0Of sec) [r0] ∧
    TokMatches env (tok1Of sec) [r1] ∧
    TokMatches env (tok2Of sec) [r2] := by
  cases sec <;> exact ⟨ht0, ht1, ht2⟩

/-- Lift a single concrete block `h1 :: midH ++ [h2]` from `P` back to gap `g` in `pi`. -/
theorem blk_in_gap_match {env : Nat → Nat} {g : Gap3} {uL uR h1 h2 : Nat} {midH : List Nat}
    {X Y' Z a b : List (List Nat)}
    (huR : env uR = h2) (huL : env uL = h1) :
    let tok := match g with | .g0 => SymTok.blk uR uL | _ => SymTok.blk uL uR
    (g = .g0 → revSeg X = a ++ (h1 :: midH ++ [h2]) :: b →
      ∃ A B r, X = A ++ r :: B ∧ TokMatches env tok [r]) ∧
    (g = .g1 → Y' = a ++ (h1 :: midH ++ [h2]) :: b →
      ∃ A B r, Y' = A ++ r :: B ∧ TokMatches env tok [r]) ∧
    (g = .g2 → Z = a ++ (h1 :: midH ++ [h2]) :: b →
      ∃ A B r, Z = A ++ r :: B ∧ TokMatches env tok [r]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hg hX; subst hg
    refine ⟨revSeg b, revSeg a, (h1 :: midH ++ [h2]).reverse, revSeg_split_one hX, ?_⟩
    exact ⟨midH.reverse, by simp [huR, huL]⟩
  · intro hg hY; subst hg
    exact ⟨a, b, h1 :: midH ++ [h2], hY, ⟨midH, by simp [huL, huR]⟩⟩
  · intro hg hZ; subst hg
    exact ⟨a, b, h1 :: midH ++ [h2], hZ, ⟨midH, by simp [huL, huR]⟩⟩

/-- Build `Realizes n pi st` when `st.tokens = baseLayout sec tokY` (no gap splits). -/
theorem realize_no_split {n : Nat} {pi : List Nat} {sec : Sec389}
    (ctx : ProbeCtx n pi sec) {st : SymState} {tokY : SymTok} {v5 v6 v7 v8 v9 v10 : Nat}
    (htoks : st.tokens = baseLayout sec tokY)
    (htY : TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) tokY [ctx.ry])
    (hedg : ∀ e ∈ st.edges,
      cycAdj n (extEnv ctx.env0 v5 v6 v7 v8 v9 v10 e.1) (extEnv ctx.env0 v5 v6 v7 v8 v9 v10 e.2)) :
    Realizes n pi st := by
  let env := extEnv ctx.env0 v5 v6 v7 v8 v9 v10
  have ⟨ht0, ht1, ht2⟩ := tokMatches_extEnv_base (v5 := v5) (v6 := v6) (v7 := v7) (v8 := v8) (v9 := v9) (v10 := v10) ctx.ht0 ctx.ht1 ctx.ht2
  have ⟨hm, hf⟩ := segsMatch_insert_base ht0 ht1 htY ht2
    (gap_match_empty env ctx.X).1 (gap_match_empty env ctx.X).2
    (gap_match_empty env ctx.Y').1 (gap_match_empty env ctx.Y').2
    (gap_match_empty env ctx.Z).1 (gap_match_empty env ctx.Z).2
  have hts : st.tokens = [tok0Of sec] ++ [.gap] ++ [tok1Of sec, tokY] ++ [.gap] ++ [tok2Of sec] ++ [.gap] := by
    rw [htoks]; cases sec <;> rfl
  exact ⟨⟨env, _, hts ▸ hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩

/-- Build `Realizes n pi st` when `st.tokens = insertOneInGap (baseLayout sec tokY) g t`. -/
theorem realize_one_gap {n : Nat} {pi : List Nat} {sec : Sec389}
    (ctx : ProbeCtx n pi sec) {st : SymState} {tokY t : SymTok} {g : Gap3}
    {v5 v6 v7 v8 v9 v10 : Nat}
    (hYne : tokY ≠ .gap)
    (htoks : st.tokens = insertOneInGap (baseLayout sec tokY) g t)
    (htY : TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) tokY [ctx.ry])
    (hgap : match g with
      | .g0 => ∃ A B r, ctx.X = A ++ r :: B ∧ TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) t [r]
      | .g1 => ∃ A B r, ctx.Y' = A ++ r :: B ∧ TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) t [r]
      | .g2 => ∃ A B r, ctx.Z = A ++ r :: B ∧ TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) t [r])
    (hedg : ∀ e ∈ st.edges,
      cycAdj n (extEnv ctx.env0 v5 v6 v7 v8 v9 v10 e.1) (extEnv ctx.env0 v5 v6 v7 v8 v9 v10 e.2)) :
    Realizes n pi st := by
  let env := extEnv ctx.env0 v5 v6 v7 v8 v9 v10
  have ⟨ht0, ht1, ht2⟩ := tokMatches_extEnv_base (v5 := v5) (v6 := v6) (v7 := v7) (v8 := v8) (v9 := v9) (v10 := v10) ctx.ht0 ctx.ht1 ctx.ht2
  rw [insertOne_baseLayout sec tokY t hYne g] at htoks
  cases g with
  | g0 =>
    rcases hgap with ⟨A, B, r, hEq, htr⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_one (A := A) (B := B) htr).1 (by rw [(gap_match_one (A := A) (B := B) htr).2, ← hEq])
      (gap_match_empty env ctx.Y').1 (gap_match_empty env ctx.Y').2
      (gap_match_empty env ctx.Z).1 (gap_match_empty env ctx.Z).2
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩
  | g1 =>
    rcases hgap with ⟨A, B, r, hEq, htr⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_empty env ctx.X).1 (gap_match_empty env ctx.X).2
      (gap_match_one (A := A) (B := B) htr).1 (by rw [(gap_match_one (A := A) (B := B) htr).2, ← hEq])
      (gap_match_empty env ctx.Z).1 (gap_match_empty env ctx.Z).2
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩
  | g2 =>
    rcases hgap with ⟨A, B, r, hEq, htr⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_empty env ctx.X).1 (gap_match_empty env ctx.X).2
      (gap_match_empty env ctx.Y').1 (gap_match_empty env ctx.Y').2
      (gap_match_one (A := A) (B := B) htr).1 (by rw [(gap_match_one (A := A) (B := B) htr).2, ← hEq])
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩

/-- Build `Realizes n pi st` when `st.tokens = insertTwoInGap (baseLayout sec tokY) g t1 t2`. -/
theorem realize_two_same_gap {n : Nat} {pi : List Nat} {sec : Sec389}
    (ctx : ProbeCtx n pi sec) {st : SymState} {tokY t1 t2 : SymTok} {g : Gap3}
    {v5 v6 v7 v8 v9 v10 : Nat}
    (hYne : tokY ≠ .gap)
    (htoks : st.tokens = insertTwoInGap (baseLayout sec tokY) g t1 t2)
    (htY : TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) tokY [ctx.ry])
    (hgap : match g with
      | .g0 => ∃ A B C r1 r2, ctx.X = A ++ r1 :: (B ++ r2 :: C) ∧
          TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) t1 [r1] ∧
          TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) t2 [r2]
      | .g1 => ∃ A B C r1 r2, ctx.Y' = A ++ r1 :: (B ++ r2 :: C) ∧
          TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) t1 [r1] ∧
          TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) t2 [r2]
      | .g2 => ∃ A B C r1 r2, ctx.Z = A ++ r1 :: (B ++ r2 :: C) ∧
          TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) t1 [r1] ∧
          TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) t2 [r2])
    (hedg : ∀ e ∈ st.edges,
      cycAdj n (extEnv ctx.env0 v5 v6 v7 v8 v9 v10 e.1) (extEnv ctx.env0 v5 v6 v7 v8 v9 v10 e.2)) :
    Realizes n pi st := by
  let env := extEnv ctx.env0 v5 v6 v7 v8 v9 v10
  have ⟨ht0, ht1, ht2⟩ := tokMatches_extEnv_base (v5 := v5) (v6 := v6) (v7 := v7) (v8 := v8) (v9 := v9) (v10 := v10) ctx.ht0 ctx.ht1 ctx.ht2
  rw [insertTwo_baseLayout sec tokY t1 t2 hYne g] at htoks
  cases g with
  | g0 =>
    rcases hgap with ⟨A, B, C, r1, r2, hEq, htr1, htr2⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_two (A := A) (B := B) (C := C) htr1 htr2).1 (by rw [(gap_match_two (A := A) (B := B) (C := C) htr1 htr2).2, ← hEq])
      (gap_match_empty env ctx.Y').1 (gap_match_empty env ctx.Y').2
      (gap_match_empty env ctx.Z).1 (gap_match_empty env ctx.Z).2
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩
  | g1 =>
    rcases hgap with ⟨A, B, C, r1, r2, hEq, htr1, htr2⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_empty env ctx.X).1 (gap_match_empty env ctx.X).2
      (gap_match_two (A := A) (B := B) (C := C) htr1 htr2).1 (by rw [(gap_match_two (A := A) (B := B) (C := C) htr1 htr2).2, ← hEq])
      (gap_match_empty env ctx.Z).1 (gap_match_empty env ctx.Z).2
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩
  | g2 =>
    rcases hgap with ⟨A, B, C, r1, r2, hEq, htr1, htr2⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_empty env ctx.X).1 (gap_match_empty env ctx.X).2
      (gap_match_empty env ctx.Y').1 (gap_match_empty env ctx.Y').2
      (gap_match_two (A := A) (B := B) (C := C) htr1 htr2).1 (by rw [(gap_match_two (A := A) (B := B) (C := C) htr1 htr2).2, ← hEq])
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩

/-- Build `Realizes n pi st` when `st.tokens = insertTwoDiffGaps (baseLayout sec tokY) gA gB tA tB`. -/
theorem realize_two_diff_gaps {n : Nat} {pi : List Nat} {sec : Sec389}
    (ctx : ProbeCtx n pi sec) {st : SymState} {tokY tA tB : SymTok} {gA gB : Gap3}
    {v5 v6 v7 v8 v9 v10 : Nat}
    (hne : gA ≠ gB) (hYne : tokY ≠ .gap) (htA : tA ≠ .gap) (htB : tB ≠ .gap)
    (htoks : st.tokens = insertTwoDiffGaps (baseLayout sec tokY) gA gB tA tB)
    (htY : TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) tokY [ctx.ry])
    (hgapA : match gA with
      | .g0 => ∃ A B r, ctx.X = A ++ r :: B ∧ TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) tA [r]
      | .g1 => ∃ A B r, ctx.Y' = A ++ r :: B ∧ TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) tA [r]
      | .g2 => ∃ A B r, ctx.Z = A ++ r :: B ∧ TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) tA [r])
    (hgapB : match gB with
      | .g0 => ∃ A B r, ctx.X = A ++ r :: B ∧ TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) tB [r]
      | .g1 => ∃ A B r, ctx.Y' = A ++ r :: B ∧ TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) tB [r]
      | .g2 => ∃ A B r, ctx.Z = A ++ r :: B ∧ TokMatches (extEnv ctx.env0 v5 v6 v7 v8 v9 v10) tB [r])
    (hedg : ∀ e ∈ st.edges,
      cycAdj n (extEnv ctx.env0 v5 v6 v7 v8 v9 v10 e.1) (extEnv ctx.env0 v5 v6 v7 v8 v9 v10 e.2)) :
    Realizes n pi st := by
  let env := extEnv ctx.env0 v5 v6 v7 v8 v9 v10
  have ⟨ht0, ht1, ht2⟩ := tokMatches_extEnv_base (v5 := v5) (v6 := v6) (v7 := v7) (v8 := v8) (v9 := v9) (v10 := v10) ctx.ht0 ctx.ht1 ctx.ht2
  rw [insertTwoDiff_baseLayout sec tokY tA tB hYne gA gB hne htA htB] at htoks
  cases gA <;> cases gB
  · exact False.elim (hne rfl)
  · rcases hgapA with ⟨A1, B1, r1, h1, hm1⟩
    rcases hgapB with ⟨A2, B2, r2, h2, hm2⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_one (A := A1) (B := B1) hm1).1 (by rw [(gap_match_one (A := A1) (B := B1) hm1).2, ← h1])
      (gap_match_one (A := A2) (B := B2) hm2).1 (by rw [(gap_match_one (A := A2) (B := B2) hm2).2, ← h2])
      (gap_match_empty env ctx.Z).1 (gap_match_empty env ctx.Z).2
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩
  · rcases hgapA with ⟨A1, B1, r1, h1, hm1⟩
    rcases hgapB with ⟨A2, B2, r2, h2, hm2⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_one (A := A1) (B := B1) hm1).1 (by rw [(gap_match_one (A := A1) (B := B1) hm1).2, ← h1])
      (gap_match_empty env ctx.Y').1 (gap_match_empty env ctx.Y').2
      (gap_match_one (A := A2) (B := B2) hm2).1 (by rw [(gap_match_one (A := A2) (B := B2) hm2).2, ← h2])
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩
  · rcases hgapA with ⟨A1, B1, r1, h1, hm1⟩
    rcases hgapB with ⟨A2, B2, r2, h2, hm2⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_one (A := A2) (B := B2) hm2).1 (by rw [(gap_match_one (A := A2) (B := B2) hm2).2, ← h2])
      (gap_match_one (A := A1) (B := B1) hm1).1 (by rw [(gap_match_one (A := A1) (B := B1) hm1).2, ← h1])
      (gap_match_empty env ctx.Z).1 (gap_match_empty env ctx.Z).2
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩
  · exact False.elim (hne rfl)
  · rcases hgapA with ⟨A1, B1, r1, h1, hm1⟩
    rcases hgapB with ⟨A2, B2, r2, h2, hm2⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_empty env ctx.X).1 (gap_match_empty env ctx.X).2
      (gap_match_one (A := A1) (B := B1) hm1).1 (by rw [(gap_match_one (A := A1) (B := B1) hm1).2, ← h1])
      (gap_match_one (A := A2) (B := B2) hm2).1 (by rw [(gap_match_one (A := A2) (B := B2) hm2).2, ← h2])
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩
  · rcases hgapA with ⟨A1, B1, r1, h1, hm1⟩
    rcases hgapB with ⟨A2, B2, r2, h2, hm2⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_one (A := A2) (B := B2) hm2).1 (by rw [(gap_match_one (A := A2) (B := B2) hm2).2, ← h2])
      (gap_match_empty env ctx.Y').1 (gap_match_empty env ctx.Y').2
      (gap_match_one (A := A1) (B := B1) hm1).1 (by rw [(gap_match_one (A := A1) (B := B1) hm1).2, ← h1])
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩
  · rcases hgapA with ⟨A1, B1, r1, h1, hm1⟩
    rcases hgapB with ⟨A2, B2, r2, h2, hm2⟩
    have ⟨hm, hf⟩ := segsMatch_insert_base (X := ctx.X) (Y' := ctx.Y') (Z := ctx.Z) ht0 ht1 htY ht2
      (gap_match_empty env ctx.X).1 (gap_match_empty env ctx.X).2
      (gap_match_one (A := A2) (B := B2) hm2).1 (by rw [(gap_match_one (A := A2) (B := B2) hm2).2, ← h2])
      (gap_match_one (A := A1) (B := B1) hm1).1 (by rw [(gap_match_one (A := A1) (B := B1) hm1).2, ← h1])
    exact ⟨⟨env, _, by rw [htoks]; exact hm, by rw [hf, ctx.hmr_pi], hedg⟩⟩
  · exact False.elim (hne rfl)

/-- Helper: combine two distinct blocks in reversed gap `g0` (`revSeg X`). -/
theorem same_gap_two_blks_g0 {env : Nat → Nat}
    {hL hR kL kR h1 h2 k1 k2 : Nat} {midH midK : List Nat}
    {X a1 b1 a2 b2 : List (List Nat)}
    (hhL : env hL = h1) (hhR : env hR = h2) (hkL : env kL = k1) (hkR : env kR = k2)
    (hne : a1.length ≠ a2.length)
    (h1eq : revSeg X = a1 ++ (h1 :: midH ++ [h2]) :: b1)
    (h2eq : revSeg X = a2 ++ (k1 :: midK ++ [k2]) :: b2) :
    ∃ ord : Bool, ∃ A B C r1 r2, X = A ++ r1 :: (B ++ r2 :: C) ∧
      TokMatches env (if ord then SymTok.blk hR hL else SymTok.blk kR kL) [r1] ∧
      TokMatches env (if ord then SymTok.blk kR kL else SymTok.blk hR hL) [r2] := by
  rcases two_distinct_runs_split h1eq h2eq hne with ⟨A, B, C, hsp, _, _⟩ | ⟨A, B, C, hsp, _, _⟩
  · refine ⟨false, revSeg C, revSeg B, revSeg A, (k1 :: midK ++ [k2]).reverse, (h1 :: midH ++ [h2]).reverse,
      revSeg_split_two hsp, ⟨midK.reverse, by simp [hkR, hkL]⟩,
      ⟨midH.reverse, by simp [hhR, hhL]⟩⟩
  · refine ⟨true, revSeg C, revSeg B, revSeg A, (h1 :: midH ++ [h2]).reverse, (k1 :: midK ++ [k2]).reverse,
      revSeg_split_two hsp, ⟨midH.reverse, by simp [hhR, hhL]⟩,
      ⟨midK.reverse, by simp [hkR, hkL]⟩⟩

/-- Helper: combine two distinct blocks in unreversed gap `g1`/`g2` (`G = Y'` or `Z`). -/
theorem same_gap_two_blks_dir {env : Nat → Nat}
    {hL hR kL kR h1 h2 k1 k2 : Nat} {midH midK : List Nat}
    {G a1 b1 a2 b2 : List (List Nat)}
    (hhL : env hL = h1) (hhR : env hR = h2) (hkL : env kL = k1) (hkR : env kR = k2)
    (hne : a1.length ≠ a2.length)
    (h1eq : G = a1 ++ (h1 :: midH ++ [h2]) :: b1)
    (h2eq : G = a2 ++ (k1 :: midK ++ [k2]) :: b2) :
    ∃ ord : Bool, ∃ A B C r1 r2, G = A ++ r1 :: (B ++ r2 :: C) ∧
      TokMatches env (if ord then SymTok.blk hL hR else SymTok.blk kL kR) [r1] ∧
      TokMatches env (if ord then SymTok.blk kL kR else SymTok.blk hL hR) [r2] := by
  rcases two_distinct_runs_split h1eq h2eq hne with ⟨A, B, C, hsp, _, _⟩ | ⟨A, B, C, hsp, _, _⟩
  · exact ⟨true, A, B, C, h1 :: midH ++ [h2], k1 :: midK ++ [k2], hsp,
      ⟨midH, by simp [hhL, hhR]⟩, ⟨midK, by simp [hkL, hkR]⟩⟩
  · exact ⟨false, A, B, C, k1 :: midK ++ [k2], h1 :: midH ++ [h2], hsp,
      ⟨midK, by simp [hkL, hkR]⟩, ⟨midH, by simp [hhL, hhR]⟩⟩

/-- Direct proof of ordered split from `a1.length < a2.length` (without Nodup). -/
theorem ordered_split_of_lt {α : Type u} {L a1 b1 a2 b2 : List α} {r1 r2 : α}
    (h1 : L = a1 ++ r1 :: b1) (h2 : L = a2 ++ r2 :: b2) (hlt : a1.length < a2.length) :
    ∃ A B C, L = A ++ r1 :: (B ++ r2 :: C) := by
  have heq := h1.symm.trans h2
  have htake : a2.take a1.length = a1 := by
    have ht := congrArg (List.take a1.length) heq
    rw [List.take_left, List.take_append_of_le_length (by omega)] at ht
    exact ht.symm
  have hrem : r1 :: b1 = a2.drop a1.length ++ r2 :: b2 := by
    have hd := congrArg (List.drop a1.length) heq
    rw [List.drop_left, List.drop_append_of_le_length (by omega)] at hd
    exact hd
  have hne : a2.drop a1.length ≠ [] := by
    intro hnil
    have := List.length_drop (l := a2) (i := a1.length)
    rw [hnil] at this; simp at this; omega
  cases hpd : a2.drop a1.length with
  | nil => exact False.elim (hne hpd)
  | cons x xs =>
    rw [hpd, List.cons_append] at hrem
    cases hrem
    have ha2 : a2 = a1 ++ r1 :: xs := by
      have htd := List.take_append_drop a1.length a2
      rw [htake, hpd] at htd
      exact htd.symm
    exact ⟨a1, xs, b2, by rw [h2, ha2, List.append_assoc, List.cons_append]⟩

/-- Helper: upgrade any paying flip sequence whose finish satisfies `8*|fl| + 32 ≤ Phi + 9`
    (when landing on `m' = 1`) into a `TightPayingStep`. -/
theorem tight_of_paying_finish {n : Nat} {pi : List Nat} {fl : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi)
    (hdesc : (maximalRuns n (applyFlips fl pi)).length < (maximalRuns n pi).length)
    (hphi : C * fl.length + phiPerm n (applyFlips fl pi) ≤ phiPerm n pi)
    (hfin : (maximalRuns n (applyFlips fl pi)).length = 1 → 8 * fl.length + 32 ≤ phiPerm n pi + 9) :
    TightPayingStep n pi := by
  refine ⟨fl, hdesc, hphi, fun hm1 => ?_⟩
  have hperm' := isPerm_applyFlips fl hperm
  rcases one_maximalRun_canonicalize (by omega) hperm' hm1 with ⟨fl4, hlen4, hsort⟩
  refine ⟨fl ++ fl4, by rw [applyFlips_append]; exact hsort, ?_⟩
  have := hfin hm1
  simp only [List.length_append]; omega

/-- Helper: surplus 1-flip move on `P` (`phi' + 13 ≤ phiP`, exact `-1` run count) gives `TightPayingStep` for `fl4 ++ [k]`! -/
theorem surplus5_pays {n : Nat} {pi : List Nat} {sec : Sec389}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (ctx : ProbeCtx n pi sec)
    (hmrP : maximalRuns n (applyFlips ctx.fl4 pi) = ctx.ry :: (ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z)))
    {k : Nat}
    (hlen_exact : (maximalRuns n (flipPrefix k (applyFlips ctx.fl4 pi))).length + 1 =
                  (maximalRuns n (applyFlips ctx.fl4 pi)).length)
    (hdrop : phiPerm n (flipPrefix k (applyFlips ctx.fl4 pi)) + 13 ≤
             phiPerm n (applyFlips ctx.fl4 pi)) :
    TightPayingStep n pi := by
  have hlen5 : (ctx.fl4 ++ [k]).length = 5 := by simp [ctx.hfl4_len]
  have hphiP_eq : phiPerm n (applyFlips ctx.fl4 pi) =
      phiRuns (ctx.ry :: (ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z))) := by
    unfold phiPerm; rw [hmrP]
  apply tight_of_paying_finish (fl := ctx.fl4 ++ [k]) hn hperm
  · simp only [applyFlips_append, applyFlips]
    rw [hmrP] at hlen_exact
    have := ctx.hlenP
    omega
  · simp only [applyFlips_append, applyFlips]
    rw [hlen5]
    unfold C
    have := ctx.hphiP
    omega
  · intro hm1
    simp only [applyFlips_append, applyFlips] at hm1
    have hm2P : (maximalRuns n (applyFlips ctx.fl4 pi)).length = 2 := by omega
    have hpermP : IsPerm n (applyFlips ctx.fl4 pi) := isPerm_applyFlips ctx.fl4 hperm
    have hphi34 : phiPerm n (applyFlips ctx.fl4 pi) = 34 := phiPerm_eq_34_of_two_runs hn hpermP hm2P
    have := ctx.hphiP
    rw [hlen5]
    omega

/-- Helper to check `hedges` for `e1 :: e2 :: baseEdges sec`. -/
theorem hedges_two {n : Nat} {sec : Sec389} {env0 : Nat → Nat} {v5 v6 v7 v8 v9 v10 u1 w1 u2 w2 : Nat}
    (hb : ∀ e ∈ baseEdges sec, cycAdj n (env0 e.1) (env0 e.2))
    (h1 : cycAdj n (extEnv env0 v5 v6 v7 v8 v9 v10 u1) (extEnv env0 v5 v6 v7 v8 v9 v10 w1))
    (h2 : cycAdj n (extEnv env0 v5 v6 v7 v8 v9 v10 u2) (extEnv env0 v5 v6 v7 v8 v9 v10 w2)) :
    ∀ e ∈ (normEdge u1 w1 :: normEdge u2 w2 :: baseEdges sec),
      cycAdj n (extEnv env0 v5 v6 v7 v8 v9 v10 e.1) (extEnv env0 v5 v6 v7 v8 v9 v10 e.2) := by
  intro e he
  simp only [List.mem_cons] at he
  rcases he with rfl | rfl | he
  · exact cycAdj_normEdge h1
  · exact cycAdj_normEdge h2
  · exact extEnv_base_edges hb e he

/-- Master dispatcher for any non-empty-`Y` Case 3/8/9 probe context:
    either pays immediately (accidental merge or 4+1 surplus) or realizes one of the 204 `RootId`s! -/
theorem probe_ctx_dispatch {n : Nat} {pi : List Nat} {sec : Sec389}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (ctx : ProbeCtx n pi sec) :
    TightPayingStep n pi ∨ ∃ id : RootId, Realizes n pi (rootState id) := by
  let P := applyFlips ctx.fl4 pi
  let rsP := ctx.ry :: (ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z))
  have hpermP : IsPerm n P := isPerm_applyFlips ctx.fl4 hperm
  have hlen_le : (maximalRuns n P).length ≤ rsP.length :=
    (coarsening_bridge_phi hpermP ctx.hflatP ctx.hvalP).2
  by_cases hacc : (maximalRuns n P).length < rsP.length
  · -- Accidental merge during the 4-flip probe! Drop ≥ 30 + 9 = 39 ≥ 32 = 8 * 4, Phi ≥ 56!
    left
    have hstrict := coarsening_bridge_strict_phi hpermP ctx.hflatP ctx.hvalP hacc
    dsimp only [P, rsP] at hacc hstrict
    have hrsP_ge2 : 2 ≤ rsP.length := by dsimp only [rsP]; simp; omega
    have hphi_rsP : 26 ≤ phiRuns rsP := by have := phiRuns_ge_13_mul rsP; omega
    apply tight_of_paying_finish (fl := ctx.fl4) hn hperm
    · have := ctx.hlenP; omega
    · rw [ctx.hfl4_len]; unfold C; have := ctx.hphiP; omega
    · intro _; rw [ctx.hfl4_len]; have := ctx.hphiP; dsimp only [rsP] at hphi_rsP; omega
  · -- No accidental merge: `maximalRuns n P = rsP`!
    have hlen_eq : (maximalRuns n P).length = rsP.length := by omega
    have hmrP : maximalRuns n P = rsP := maximalRuns_eq_of_length_eq hpermP ctx.hflatP ctx.hvalP hlen_eq
    have h2P : 2 ≤ (maximalRuns n P).length := by
      rw [hmrP]; simp [rsP]; omega
    have hcls := classify_root hn hpermP h2P
    rcases ctx.hM_ends with ⟨midM, hM_eq⟩
    cases hcls with
    | c2 b w q mid pre post hmr hadj =>
      left
      have ⟨_, hmr3, hlen3⟩ := one_flip_merge_noAdjBoundary hpermP hmr
        (List.cons_ne_nil b []) (List.cons_ne_nil w (mid ++ [q])) hadj
      have hdrop : phiPerm n (flipPrefix ([b] ++ pre.flatten).length P) + 13 ≤ phiPerm n P := by
        unfold phiPerm phiRuns potential A B
        rw [hmr3, hmr]
        have hne1 : (w :: mid ++ [q]).length ≠ 1 := by simp
        have hne2 : ([b].reverse ++ (w :: mid ++ [q])).length ≠ 1 := by simp
        simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                   List.length_singleton, ↓reduceIte, hne1, hne2]
        omega
      exact surplus5_pays hn hperm ctx hmrP hlen3 hdrop
    | c4 b c w mid0 pre post hmr hadj =>
      left
      have ⟨_, hmr3, hlen3⟩ := one_flip_merge_noAdjBoundary hpermP hmr
        (List.cons_ne_nil b (mid0 ++ [c])) (List.cons_ne_nil w []) hadj
      have hdrop : phiPerm n (flipPrefix ((b :: mid0 ++ [c]) ++ pre.flatten).length P) + 13 ≤ phiPerm n P := by
        unfold phiPerm phiRuns potential A B
        rw [hmr3, hmr]
        have hne1 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
        have hne2 : ((b :: mid0 ++ [c]).reverse ++ [w]).length ≠ 1 := by simp
        simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                   List.length_singleton, ↓reduceIte, hne1, hne2]
        omega
      exact surplus5_pays hn hperm ctx hmrP hlen3 hdrop
    | c5 b c w q mid0 mid1 pre post hmr hadj =>
      left
      have ⟨_, hmr3, hlen3⟩ := one_flip_merge_noAdjBoundary hpermP hmr
        (List.cons_ne_nil b (mid0 ++ [c])) (List.cons_ne_nil w (mid1 ++ [q])) hadj
      have hdrop : phiPerm n (flipPrefix ((b :: mid0 ++ [c]) ++ pre.flatten).length P) + 13 ≤ phiPerm n P := by
        unfold phiPerm phiRuns potential A B
        rw [hmr3, hmr]
        have hne1 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
        have hne2 : (w :: mid1 ++ [q]).length ≠ 1 := by simp
        have hne3 : ((b :: mid0 ++ [c]).reverse ++ (w :: mid1 ++ [q])).length ≠ 1 := by simp
        simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                   hne1, hne2, hne3, ↓reduceIte]
        omega
      exact surplus5_pays hn hperm ctx hmrP hlen3 hdrop
    | c1 e5 e7 pre post hmr hadj =>
      right
      have hcons := hmrP.symm.trans hmr
      have hry : ctx.ry = [e5] := (List.cons.inj hcons).1
      have hrest : ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z) = pre ++ [e7] :: post := (List.cons.inj hcons).2
      have hloc := locate_in_P hrest
      have hedg : ∀ e ∈ (normEdge 5 7 :: baseEdges sec),
          cycAdj n (extEnv ctx.env0 e5 0 e7 0 0 0 e.1) (extEnv ctx.env0 e5 0 e7 0 0 0 e.2) := by
        intro e he; simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact cycAdj_normEdge hadj
        · exact extEnv_base_edges ctx.hbase e he
      cases hloc with
      | isM hMeq _ =>
        exfalso; have := congrArg List.length (hMeq.trans hM_eq); simp at this
      | inG0 a b hX _ _ =>
        refine ⟨.sec1 sec .g0, realize_one_gap ctx (tokY := .sing 5) (t := .sing 7) (g := .g0)
          (v5 := e5) (v6 := 0) (v7 := e7) (v8 := 0) (v9 := 0) (v10 := 0) (by simp)
          (by simp [rootState, baseLayout_S]) (by simp [TokMatches, extEnv, hry])
          ⟨revSeg b, revSeg a, [e7], by simpa using revSeg_split_one hX, by simp [TokMatches, extEnv]⟩ hedg⟩
      | inG1 a b hY _ _ =>
        refine ⟨.sec1 sec .g1, realize_one_gap ctx (tokY := .sing 5) (t := .sing 7) (g := .g1)
          (v5 := e5) (v6 := 0) (v7 := e7) (v8 := 0) (v9 := 0) (v10 := 0) (by simp)
          (by simp [rootState, baseLayout_S]) (by simp [TokMatches, extEnv, hry])
          ⟨a, b, [e7], hY, by simp [TokMatches, extEnv]⟩ hedg⟩
      | inG2 a b hZ _ =>
        refine ⟨.sec1 sec .g2, realize_one_gap ctx (tokY := .sing 5) (t := .sing 7) (g := .g2)
          (v5 := e5) (v6 := 0) (v7 := e7) (v8 := 0) (v9 := 0) (v10 := 0) (by simp)
          (by simp [rootState, baseLayout_S]) (by simp [TokMatches, extEnv, hry])
          ⟨a, b, [e7], hZ, by simp [TokMatches, extEnv]⟩ hedg⟩
    | c6 e5 e6 h1 h2 k1 k2 midY midH midK preH postH preK postK hmrH hmrK hadjH hadjK =>
      right
      have hconsH := hmrP.symm.trans hmrH
      have hconsK := hmrP.symm.trans hmrK
      have hry : ctx.ry = e5 :: midY ++ [e6] := (List.cons.inj hconsH).1
      have hrestH : ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z) =
          preH ++ (h1 :: midH ++ [h2]) :: postH := (List.cons.inj hconsH).2
      have hrestK : ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z) =
          preK ++ (k1 :: midK ++ [k2]) :: postK := (List.cons.inj hconsK).2
      have hlocH := locate_in_P hrestH
      have hlocK := locate_in_P hrestK
      have htY : ∀ v7 v8 v9 v10, TokMatches (extEnv ctx.env0 e5 e6 v7 v8 v9 v10) (.blk 5 6) [ctx.ry] :=
        fun _ _ _ _ => ⟨midY, by simp [extEnv, hry]⟩
      by_cases hsame : preH.length = preK.length
      · have hHK : h1 :: midH ++ [h2] = k1 :: midK ++ [k2] :=
          (List.cons.inj (List.append_inj (hrestH.symm.trans hrestK) hsame).2).1
        have ⟨hk1, hk2⟩ := blk_endpoints_eq hHK
        cases hlocH with
        | isM hMeq _ =>
          have ⟨hmL, hmR⟩ := blk_endpoints_eq (hMeq.trans hM_eq)
          refine ⟨.sec6SameM sec, realize_no_split ctx (tokY := .blk 5 6)
            (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := 0) (v10 := 0)
            (by simp [rootState, baseLayout_B]) (htY 0 0 0 0) ?_⟩
          exact hedges_two ctx.hbase
            (by rw [extEnv_mR, ← hmR]; exact hadjH)
            (by rw [extEnv_mL, ← hmL, hk1]; exact hadjK)
        | inG0 a b hX _ _ =>
          refine ⟨.sec6SameBlk sec .g0, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 7 9) (g := .g0)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := 0) (v9 := k1) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 0 k1 0)
            ⟨revSeg b, revSeg a, (h1 :: midH ++ [h2]).reverse, revSeg_split_one hX,
              ⟨midH.reverse, by simp [extEnv, hk1]⟩⟩
            (hedges_two ctx.hbase hadjH hadjK)⟩
        | inG1 a b hY _ _ =>
          refine ⟨.sec6SameBlk sec .g1, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 9 7) (g := .g1)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := 0) (v9 := k1) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 0 k1 0)
            ⟨a, b, h1 :: midH ++ [h2], hY, ⟨midH, by simp [extEnv, hk1]⟩⟩
            (hedges_two ctx.hbase hadjH hadjK)⟩
        | inG2 a b hZ _ =>
          refine ⟨.sec6SameBlk sec .g2, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 9 7) (g := .g2)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := 0) (v9 := k1) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 0 k1 0)
            ⟨a, b, h1 :: midH ++ [h2], hZ, ⟨midH, by simp [extEnv, hk1]⟩⟩
            (hedges_two ctx.hbase hadjH hadjK)⟩
      · -- `H` and `K` are DISTINCT runs (`preH.length ≠ preK.length`)!
        cases hlocH with
        | isM hMeqH hpH =>
          have ⟨_, hmR⟩ := blk_endpoints_eq (hMeqH.trans hM_eq)
          have hedg := hedges_two (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := k1) (v10 := k2)
            (u1 := 5) (w1 := mROf sec) (u2 := 6) (w2 := 9)
            ctx.hbase (by rw [extEnv_mR, ← hmR]; exact hadjH) hadjK
          cases hlocK with
          | isM _ hpK => exfalso; omega
          | inG0 a b hX _ _ =>
            refine ⟨.sec6H_mR sec .g0, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 10 9) (g := .g0)
              (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := k1) (v10 := k2) (by simp)
              (by simp [rootState, baseLayout_B]) (htY 0 0 k1 k2)
              ⟨revSeg b, revSeg a, (k1 :: midK ++ [k2]).reverse, revSeg_split_one hX,
                ⟨midK.reverse, by simp [extEnv]⟩⟩ hedg⟩
          | inG1 a b hY _ _ =>
            refine ⟨.sec6H_mR sec .g1, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 9 10) (g := .g1)
              (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := k1) (v10 := k2) (by simp)
              (by simp [rootState, baseLayout_B]) (htY 0 0 k1 k2)
              ⟨a, b, k1 :: midK ++ [k2], hY, ⟨midK, by simp [extEnv]⟩⟩ hedg⟩
          | inG2 a b hZ _ =>
            refine ⟨.sec6H_mR sec .g2, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 9 10) (g := .g2)
              (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := k1) (v10 := k2) (by simp)
              (by simp [rootState, baseLayout_B]) (htY 0 0 k1 k2)
              ⟨a, b, k1 :: midK ++ [k2], hZ, ⟨midK, by simp [extEnv]⟩⟩ hedg⟩
        | inG0 aH bH hXH hpH _ =>
          cases hlocK with
          | isM hMeqK _ =>
            have ⟨hmL, _⟩ := blk_endpoints_eq (hMeqK.trans hM_eq)
            refine ⟨.sec6K_mL sec .g0, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 7 8) (g := .g0)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := 0) (v10 := 0) (by simp)
              (by simp [rootState, baseLayout_B]) (htY h2 h1 0 0)
              ⟨revSeg bH, revSeg aH, (h1 :: midH ++ [h2]).reverse, revSeg_split_one hXH,
                ⟨midH.reverse, by simp [extEnv]⟩⟩
              (hedges_two ctx.hbase hadjH (by rw [extEnv_mL, ← hmL]; exact hadjK))⟩
          | inG0 aK bK hXK hpK _ =>
            have hnea : aH.length ≠ aK.length := by omega
            have ⟨ord, A, B, C, r1, r2, hX2, hm1, hm2⟩ :=
              same_gap_two_blks_g0 (env := extEnv ctx.env0 e5 e6 h2 h1 k1 k2)
                (hL := 8) (hR := 7) (kL := 9) (kR := 10) rfl rfl rfl rfl hnea hXH hXK
            refine ⟨.sec6SameGapTwo sec .g0 ord, realize_two_same_gap ctx (tokY := .blk 5 6)
              (t1 := if ord then .blk 7 8 else .blk 10 9)
              (t2 := if ord then .blk 10 9 else .blk 7 8) (g := .g0)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k1) (v10 := k2) (by simp)
              (by cases ord <;> simp [rootState, baseLayout_B]) (htY h2 h1 k1 k2)
              ⟨A, B, C, r1, r2, hX2, hm1, hm2⟩ (hedges_two ctx.hbase hadjH hadjK)⟩
          | inG1 aK bK hYK _ _ =>
            refine ⟨.sec6DiffGap sec .g0 .g1 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
              (tA := .blk 7 8) (tB := .blk 9 10) (gA := .g0) (gB := .g1)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k1) (v10 := k2)
              (by decide) (by simp) (by simp) (by simp)
              (by simp [rootState, baseLayout_B]) (htY h2 h1 k1 k2)
              ⟨revSeg bH, revSeg aH, (h1 :: midH ++ [h2]).reverse, revSeg_split_one hXH,
                ⟨midH.reverse, by simp [extEnv]⟩⟩
              ⟨aK, bK, k1 :: midK ++ [k2], hYK, ⟨midK, by simp [extEnv]⟩⟩
              (hedges_two ctx.hbase hadjH hadjK)⟩
          | inG2 aK bK hZK _ =>
            refine ⟨.sec6DiffGap sec .g0 .g2 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
              (tA := .blk 7 8) (tB := .blk 9 10) (gA := .g0) (gB := .g2)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k1) (v10 := k2)
              (by decide) (by simp) (by simp) (by simp)
              (by simp [rootState, baseLayout_B]) (htY h2 h1 k1 k2)
              ⟨revSeg bH, revSeg aH, (h1 :: midH ++ [h2]).reverse, revSeg_split_one hXH,
                ⟨midH.reverse, by simp [extEnv]⟩⟩
              ⟨aK, bK, k1 :: midK ++ [k2], hZK, ⟨midK, by simp [extEnv]⟩⟩
              (hedges_two ctx.hbase hadjH hadjK)⟩
        | inG1 aH bH hYH hpH _ =>
          cases hlocK with
          | isM hMeqK _ =>
            have ⟨hmL, _⟩ := blk_endpoints_eq (hMeqK.trans hM_eq)
            refine ⟨.sec6K_mL sec .g1, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 8 7) (g := .g1)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := 0) (v10 := 0) (by simp)
              (by simp [rootState, baseLayout_B]) (htY h2 h1 0 0)
              ⟨aH, bH, h1 :: midH ++ [h2], hYH, ⟨midH, by simp [extEnv]⟩⟩
              (hedges_two ctx.hbase hadjH (by rw [extEnv_mL, ← hmL]; exact hadjK))⟩
          | inG0 aK bK hXK _ _ =>
            refine ⟨.sec6DiffGap sec .g1 .g0 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
              (tA := .blk 8 7) (tB := .blk 10 9) (gA := .g1) (gB := .g0)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k1) (v10 := k2)
              (by decide) (by simp) (by simp) (by simp)
              (by simp [rootState, baseLayout_B]) (htY h2 h1 k1 k2)
              ⟨aH, bH, h1 :: midH ++ [h2], hYH, ⟨midH, by simp [extEnv]⟩⟩
              ⟨revSeg bK, revSeg aK, (k1 :: midK ++ [k2]).reverse, revSeg_split_one hXK,
                ⟨midK.reverse, by simp [extEnv]⟩⟩
              (hedges_two ctx.hbase hadjH hadjK)⟩
          | inG1 aK bK hYK hpK _ =>
            have hnea : aH.length ≠ aK.length := by omega
            have ⟨ord, A, B, C, r1, r2, hY2, hm1, hm2⟩ :=
              same_gap_two_blks_dir (env := extEnv ctx.env0 e5 e6 h2 h1 k1 k2)
                (hL := 8) (hR := 7) (kL := 9) (kR := 10) rfl rfl rfl rfl hnea hYH hYK
            refine ⟨.sec6SameGapTwo sec .g1 ord, realize_two_same_gap ctx (tokY := .blk 5 6)
              (t1 := if ord then .blk 8 7 else .blk 9 10)
              (t2 := if ord then .blk 9 10 else .blk 8 7) (g := .g1)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k1) (v10 := k2) (by simp)
              (by cases ord <;> simp [rootState, baseLayout_B]) (htY h2 h1 k1 k2)
              ⟨A, B, C, r1, r2, hY2, hm1, hm2⟩ (hedges_two ctx.hbase hadjH hadjK)⟩
          | inG2 aK bK hZK _ =>
            refine ⟨.sec6DiffGap sec .g1 .g2 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
              (tA := .blk 8 7) (tB := .blk 9 10) (gA := .g1) (gB := .g2)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k1) (v10 := k2)
              (by decide) (by simp) (by simp) (by simp)
              (by simp [rootState, baseLayout_B]) (htY h2 h1 k1 k2)
              ⟨aH, bH, h1 :: midH ++ [h2], hYH, ⟨midH, by simp [extEnv]⟩⟩
              ⟨aK, bK, k1 :: midK ++ [k2], hZK, ⟨midK, by simp [extEnv]⟩⟩
              (hedges_two ctx.hbase hadjH hadjK)⟩
        | inG2 aH bH hZH hpH =>
          cases hlocK with
          | isM hMeqK _ =>
            have ⟨hmL, _⟩ := blk_endpoints_eq (hMeqK.trans hM_eq)
            refine ⟨.sec6K_mL sec .g2, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 8 7) (g := .g2)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := 0) (v10 := 0) (by simp)
              (by simp [rootState, baseLayout_B]) (htY h2 h1 0 0)
              ⟨aH, bH, h1 :: midH ++ [h2], hZH, ⟨midH, by simp [extEnv]⟩⟩
              (hedges_two ctx.hbase hadjH (by rw [extEnv_mL, ← hmL]; exact hadjK))⟩
          | inG0 aK bK hXK _ _ =>
            refine ⟨.sec6DiffGap sec .g2 .g0 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
              (tA := .blk 8 7) (tB := .blk 10 9) (gA := .g2) (gB := .g0)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k1) (v10 := k2)
              (by decide) (by simp) (by simp) (by simp)
              (by simp [rootState, baseLayout_B]) (htY h2 h1 k1 k2)
              ⟨aH, bH, h1 :: midH ++ [h2], hZH, ⟨midH, by simp [extEnv]⟩⟩
              ⟨revSeg bK, revSeg aK, (k1 :: midK ++ [k2]).reverse, revSeg_split_one hXK,
                ⟨midK.reverse, by simp [extEnv]⟩⟩
              (hedges_two ctx.hbase hadjH hadjK)⟩
          | inG1 aK bK hYK _ _ =>
            refine ⟨.sec6DiffGap sec .g2 .g1 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
              (tA := .blk 8 7) (tB := .blk 9 10) (gA := .g2) (gB := .g1)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k1) (v10 := k2)
              (by decide) (by simp) (by simp) (by simp)
              (by simp [rootState, baseLayout_B]) (htY h2 h1 k1 k2)
              ⟨aH, bH, h1 :: midH ++ [h2], hZH, ⟨midH, by simp [extEnv]⟩⟩
              ⟨aK, bK, k1 :: midK ++ [k2], hYK, ⟨midK, by simp [extEnv]⟩⟩
              (hedges_two ctx.hbase hadjH hadjK)⟩
          | inG2 aK bK hZK hpK =>
            have hnea : aH.length ≠ aK.length := by omega
            have ⟨ord, A, B, C, r1, r2, hZ2, hm1, hm2⟩ :=
              same_gap_two_blks_dir (env := extEnv ctx.env0 e5 e6 h2 h1 k1 k2)
                (hL := 8) (hR := 7) (kL := 9) (kR := 10) rfl rfl rfl rfl hnea hZH hZK
            refine ⟨.sec6SameGapTwo sec .g2 ord, realize_two_same_gap ctx (tokY := .blk 5 6)
              (t1 := if ord then .blk 8 7 else .blk 9 10)
              (t2 := if ord then .blk 9 10 else .blk 8 7) (g := .g2)
              (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k1) (v10 := k2) (by simp)
              (by cases ord <;> simp [rootState, baseLayout_B]) (htY h2 h1 k1 k2)
              ⟨A, B, C, r1, r2, hZ2, hm1, hm2⟩ (hedges_two ctx.hbase hadjH hadjK)⟩
    | c7 e5 e6 h1 h2 k1 k2 midY midH midK preH postH preK postK hmrH hmrK hneHK hadjH hadjK =>
      right
      have hconsH := hmrP.symm.trans hmrH
      have hconsK := hmrP.symm.trans hmrK
      have hry : ctx.ry = e5 :: midY ++ [e6] := (List.cons.inj hconsH).1
      have hrestH : ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z) =
          preH ++ (h1 :: midH ++ [h2]) :: postH := (List.cons.inj hconsH).2
      have hrestK : ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z) =
          preK ++ (k1 :: midK ++ [k2]) :: postK := (List.cons.inj hconsK).2
      have hlocH := locate_in_P hrestH
      have hlocK := locate_in_P hrestK
      have htY : ∀ v7 v8 v9 v10, TokMatches (extEnv ctx.env0 e5 e6 v7 v8 v9 v10) (.blk 5 6) [ctx.ry] :=
        fun _ _ _ _ => ⟨midY, by simp [extEnv, hry]⟩
      cases hlocH with
      | isM hMeqH hpH =>
        have ⟨_, hmR⟩ := blk_endpoints_eq (hMeqH.trans hM_eq)
        have hedg := hedges_two (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := k2) (v10 := k1)
          (u1 := 5) (w1 := mROf sec) (u2 := 6) (w2 := 9)
          ctx.hbase (by rw [extEnv_mR, ← hmR]; exact hadjH) hadjK
        cases hlocK with
        | isM _ hpK => exfalso; omega
        | inG0 a b hX _ _ =>
          refine ⟨.sec7H_mR sec .g0, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 9 10) (g := .g0)
            (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := k2) (v10 := k1) (by simp)
            (by simp [rootState, baseLayout_B]) (htY 0 0 k2 k1)
            ⟨revSeg b, revSeg a, (k1 :: midK ++ [k2]).reverse, revSeg_split_one hX,
              ⟨midK.reverse, by simp [extEnv]⟩⟩ hedg⟩
        | inG1 a b hY _ _ =>
          refine ⟨.sec7H_mR sec .g1, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 10 9) (g := .g1)
            (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := k2) (v10 := k1) (by simp)
            (by simp [rootState, baseLayout_B]) (htY 0 0 k2 k1)
            ⟨a, b, k1 :: midK ++ [k2], hY, ⟨midK, by simp [extEnv]⟩⟩ hedg⟩
        | inG2 a b hZ _ =>
          refine ⟨.sec7H_mR sec .g2, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 10 9) (g := .g2)
            (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := k2) (v10 := k1) (by simp)
            (by simp [rootState, baseLayout_B]) (htY 0 0 k2 k1)
            ⟨a, b, k1 :: midK ++ [k2], hZ, ⟨midK, by simp [extEnv]⟩⟩ hedg⟩
      | inG0 aH bH hXH hpH _ =>
        cases hlocK with
        | isM hMeqK _ =>
          have ⟨_, hmR⟩ := blk_endpoints_eq (hMeqK.trans hM_eq)
          refine ⟨.sec7K_mR sec .g0, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 7 8) (g := .g0)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := 0) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 0 0)
            ⟨revSeg bH, revSeg aH, (h1 :: midH ++ [h2]).reverse, revSeg_split_one hXH,
              ⟨midH.reverse, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH (by rw [extEnv_mR, ← hmR]; exact hadjK))⟩
        | inG0 aK bK hXK hpK _ =>
          have hnea : aH.length ≠ aK.length := by omega
          have ⟨ord, A, B, C, r1, r2, hX2, hm1, hm2⟩ :=
            same_gap_two_blks_g0 (env := extEnv ctx.env0 e5 e6 h2 h1 k2 k1)
              (hL := 8) (hR := 7) (kL := 10) (kR := 9) rfl rfl rfl rfl hnea hXH hXK
          refine ⟨.sec7SameGapTwo sec .g0 ord, realize_two_same_gap ctx (tokY := .blk 5 6)
            (t1 := if ord then .blk 7 8 else .blk 9 10)
            (t2 := if ord then .blk 9 10 else .blk 7 8) (g := .g0)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k2) (v10 := k1) (by simp)
            (by cases ord <;> simp [rootState, baseLayout_B]) (htY h2 h1 k2 k1)
            ⟨A, B, C, r1, r2, hX2, hm1, hm2⟩ (hedges_two ctx.hbase hadjH hadjK)⟩
        | inG1 aK bK hYK _ _ =>
          refine ⟨.sec7DiffGap sec .g0 .g1 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 7 8) (tB := .blk 10 9) (gA := .g0) (gB := .g1)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k2) (v10 := k1)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 k2 k1)
            ⟨revSeg bH, revSeg aH, (h1 :: midH ++ [h2]).reverse, revSeg_split_one hXH,
              ⟨midH.reverse, by simp [extEnv]⟩⟩
            ⟨aK, bK, k1 :: midK ++ [k2], hYK, ⟨midK, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjK)⟩
        | inG2 aK bK hZK _ =>
          refine ⟨.sec7DiffGap sec .g0 .g2 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 7 8) (tB := .blk 10 9) (gA := .g0) (gB := .g2)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k2) (v10 := k1)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 k2 k1)
            ⟨revSeg bH, revSeg aH, (h1 :: midH ++ [h2]).reverse, revSeg_split_one hXH,
              ⟨midH.reverse, by simp [extEnv]⟩⟩
            ⟨aK, bK, k1 :: midK ++ [k2], hZK, ⟨midK, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjK)⟩
      | inG1 aH bH hYH hpH _ =>
        cases hlocK with
        | isM hMeqK _ =>
          have ⟨_, hmR⟩ := blk_endpoints_eq (hMeqK.trans hM_eq)
          refine ⟨.sec7K_mR sec .g1, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 8 7) (g := .g1)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := 0) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 0 0)
            ⟨aH, bH, h1 :: midH ++ [h2], hYH, ⟨midH, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH (by rw [extEnv_mR, ← hmR]; exact hadjK))⟩
        | inG0 aK bK hXK _ _ =>
          refine ⟨.sec7DiffGap sec .g1 .g0 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 8 7) (tB := .blk 9 10) (gA := .g1) (gB := .g0)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k2) (v10 := k1)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 k2 k1)
            ⟨aH, bH, h1 :: midH ++ [h2], hYH, ⟨midH, by simp [extEnv]⟩⟩
            ⟨revSeg bK, revSeg aK, (k1 :: midK ++ [k2]).reverse, revSeg_split_one hXK,
              ⟨midK.reverse, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjK)⟩
        | inG1 aK bK hYK hpK _ =>
          have hnea : aH.length ≠ aK.length := by omega
          have ⟨ord, A, B, C, r1, r2, hY2, hm1, hm2⟩ :=
            same_gap_two_blks_dir (env := extEnv ctx.env0 e5 e6 h2 h1 k2 k1)
              (hL := 8) (hR := 7) (kL := 10) (kR := 9) rfl rfl rfl rfl hnea hYH hYK
          refine ⟨.sec7SameGapTwo sec .g1 ord, realize_two_same_gap ctx (tokY := .blk 5 6)
            (t1 := if ord then .blk 8 7 else .blk 10 9)
            (t2 := if ord then .blk 10 9 else .blk 8 7) (g := .g1)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k2) (v10 := k1) (by simp)
            (by cases ord <;> simp [rootState, baseLayout_B]) (htY h2 h1 k2 k1)
            ⟨A, B, C, r1, r2, hY2, hm1, hm2⟩ (hedges_two ctx.hbase hadjH hadjK)⟩
        | inG2 aK bK hZK _ =>
          refine ⟨.sec7DiffGap sec .g1 .g2 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 8 7) (tB := .blk 10 9) (gA := .g1) (gB := .g2)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k2) (v10 := k1)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 k2 k1)
            ⟨aH, bH, h1 :: midH ++ [h2], hYH, ⟨midH, by simp [extEnv]⟩⟩
            ⟨aK, bK, k1 :: midK ++ [k2], hZK, ⟨midK, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjK)⟩
      | inG2 aH bH hZH hpH =>
        cases hlocK with
        | isM hMeqK _ =>
          have ⟨_, hmR⟩ := blk_endpoints_eq (hMeqK.trans hM_eq)
          refine ⟨.sec7K_mR sec .g2, realize_one_gap ctx (tokY := .blk 5 6) (t := .blk 8 7) (g := .g2)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := 0) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 0 0)
            ⟨aH, bH, h1 :: midH ++ [h2], hZH, ⟨midH, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH (by rw [extEnv_mR, ← hmR]; exact hadjK))⟩
        | inG0 aK bK hXK _ _ =>
          refine ⟨.sec7DiffGap sec .g2 .g0 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 8 7) (tB := .blk 9 10) (gA := .g2) (gB := .g0)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k2) (v10 := k1)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 k2 k1)
            ⟨aH, bH, h1 :: midH ++ [h2], hZH, ⟨midH, by simp [extEnv]⟩⟩
            ⟨revSeg bK, revSeg aK, (k1 :: midK ++ [k2]).reverse, revSeg_split_one hXK,
              ⟨midK.reverse, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjK)⟩
        | inG1 aK bK hYK _ _ =>
          refine ⟨.sec7DiffGap sec .g2 .g1 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 8 7) (tB := .blk 10 9) (gA := .g2) (gB := .g1)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k2) (v10 := k1)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 k2 k1)
            ⟨aH, bH, h1 :: midH ++ [h2], hZH, ⟨midH, by simp [extEnv]⟩⟩
            ⟨aK, bK, k1 :: midK ++ [k2], hYK, ⟨midK, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjK)⟩
        | inG2 aK bK hZK hpK =>
          have hnea : aH.length ≠ aK.length := by omega
          have ⟨ord, A, B, C, r1, r2, hZ2, hm1, hm2⟩ :=
            same_gap_two_blks_dir (env := extEnv ctx.env0 e5 e6 h2 h1 k2 k1)
              (hL := 8) (hR := 7) (kL := 10) (kR := 9) rfl rfl rfl rfl hnea hZH hZK
          refine ⟨.sec7SameGapTwo sec .g2 ord, realize_two_same_gap ctx (tokY := .blk 5 6)
            (t1 := if ord then .blk 8 7 else .blk 10 9)
            (t2 := if ord then .blk 10 9 else .blk 8 7) (g := .g2)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := k2) (v10 := k1) (by simp)
            (by cases ord <;> simp [rootState, baseLayout_B]) (htY h2 h1 k2 k1)
            ⟨A, B, C, r1, r2, hZ2, hm1, hm2⟩ (hedges_two ctx.hbase hadjH hadjK)⟩
    | c3 e5 h1 h2 j1 j2 midH midJ XP YP ZP hmr hadjH hadjJ =>
      right
      have hcons := hmrP.symm.trans hmr
      have hry : ctx.ry = [e5] := (List.cons.inj hcons).1
      have hrest : ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z) =
          XP ++ (h1 :: midH ++ [h2]) :: (YP ++ (j1 :: midJ ++ [j2]) :: ZP) := (List.cons.inj hcons).2
      have hrestJ : ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z) =
          (XP ++ (h1 :: midH ++ [h2]) :: YP) ++ (j1 :: midJ ++ [j2]) :: ZP := by
        simpa [List.append_assoc] using hrest
      have hlocH := locate_in_P hrest
      have hlocJ := locate_in_P hrestJ
      have hltHJ : XP.length < (XP ++ (h1 :: midH ++ [h2]) :: YP).length := by simp
      have htY : ∀ v7 v8 v9 v10, TokMatches (extEnv ctx.env0 e5 0 v7 v8 v9 v10) (.sing 5) [ctx.ry] :=
        fun _ _ _ _ => by simp [TokMatches, extEnv, hry]
      cases hlocH with
      | isM hMeqH hpH =>
        have ⟨_, hmR⟩ := blk_endpoints_eq (hMeqH.trans hM_eq)
        have hedg := hedges_two (v5 := e5) (v6 := 0) (v7 := 0) (v8 := 0) (v9 := j2) (v10 := j1)
          (u1 := 5) (w1 := mROf sec) (u2 := 5) (w2 := 9)
          ctx.hbase (by rw [extEnv_mR, ← hmR]; exact hadjH) hadjJ
        cases hlocJ with
        | inG1 _ _ _ hpJ hlt => exfalso; omega
        | isM _ hpJ => exfalso; omega
        | inG0 aJ bJ hXJ _ _ =>
          refine ⟨.sec3One_mR sec .g0, realize_one_gap ctx (tokY := .sing 5) (t := .blk 9 10) (g := .g0)
            (v5 := e5) (v6 := 0) (v7 := 0) (v8 := 0) (v9 := j2) (v10 := j1) (by simp)
            (by simp [rootState, baseLayout_S]) (htY 0 0 j2 j1)
            ⟨revSeg bJ, revSeg aJ, (j1 :: midJ ++ [j2]).reverse, revSeg_split_one hXJ,
              ⟨midJ.reverse, by simp [extEnv]⟩⟩ hedg⟩
        | inG2 aJ bJ hZJ _ =>
          refine ⟨.sec3One_mR sec .g2, realize_one_gap ctx (tokY := .sing 5) (t := .blk 10 9) (g := .g2)
            (v5 := e5) (v6 := 0) (v7 := 0) (v8 := 0) (v9 := j2) (v10 := j1) (by simp)
            (by simp [rootState, baseLayout_S]) (htY 0 0 j2 j1)
            ⟨aJ, bJ, j1 :: midJ ++ [j2], hZJ, ⟨midJ, by simp [extEnv]⟩⟩ hedg⟩
      | inG1 aH bH hYH hpH hltH =>
        cases hlocJ with
        | isM hMeqJ _ =>
          -- Swap H and J! `J = M_new`, `H` in `g1` → `sec3One_mR sec .g1`!
          have ⟨_, hmR⟩ := blk_endpoints_eq (hMeqJ.trans hM_eq)
          refine ⟨.sec3One_mR sec .g1, realize_one_gap ctx (tokY := .sing 5) (t := .blk 10 9) (g := .g1)
            (v5 := e5) (v6 := 0) (v7 := 0) (v8 := 0) (v9 := h2) (v10 := h1) (by simp)
            (by simp [rootState, baseLayout_S]) (htY 0 0 h2 h1)
            ⟨aH, bH, h1 :: midH ++ [h2], hYH, ⟨midH, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase (by rw [extEnv_mR, ← hmR]; exact hadjJ) hadjH)⟩
        | inG1 aJ bJ hYJ hpJ _ =>
          have ⟨A, B, C, hY2⟩ := ordered_split_of_lt hYH hYJ (by omega)
          refine ⟨.sec3SameGapTwo sec .g1, realize_two_same_gap ctx (tokY := .sing 5)
            (t1 := .blk 8 7) (t2 := .blk 10 9) (g := .g1)
            (v5 := e5) (v6 := 0) (v7 := h2) (v8 := h1) (v9 := j2) (v10 := j1) (by simp)
            (by simp [rootState, baseLayout_S]) (htY h2 h1 j2 j1)
            ⟨A, B, C, h1 :: midH ++ [h2], j1 :: midJ ++ [j2], hY2,
              ⟨midH, by simp [extEnv]⟩, ⟨midJ, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjJ)⟩
        | inG0 aJ bJ hXJ _ _ =>
          -- Swap H (g1) and J (g0) so `hg = g0 < g1 = jg`!
          refine ⟨.sec3DiffGap sec .g0 .g1 (by decide), realize_two_diff_gaps ctx (tokY := .sing 5)
            (tA := .blk 7 8) (tB := .blk 10 9) (gA := .g0) (gB := .g1)
            (v5 := e5) (v6 := 0) (v7 := j2) (v8 := j1) (v9 := h2) (v10 := h1)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_S]) (htY j2 j1 h2 h1)
            ⟨revSeg bJ, revSeg aJ, (j1 :: midJ ++ [j2]).reverse, revSeg_split_one hXJ,
              ⟨midJ.reverse, by simp [extEnv]⟩⟩
            ⟨aH, bH, h1 :: midH ++ [h2], hYH, ⟨midH, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjJ hadjH)⟩
        | inG2 aJ bJ hZJ _ =>
          refine ⟨.sec3DiffGap sec .g1 .g2 (by decide), realize_two_diff_gaps ctx (tokY := .sing 5)
            (tA := .blk 8 7) (tB := .blk 10 9) (gA := .g1) (gB := .g2)
            (v5 := e5) (v6 := 0) (v7 := h2) (v8 := h1) (v9 := j2) (v10 := j1)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_S]) (htY h2 h1 j2 j1)
            ⟨aH, bH, h1 :: midH ++ [h2], hYH, ⟨midH, by simp [extEnv]⟩⟩
            ⟨aJ, bJ, j1 :: midJ ++ [j2], hZJ, ⟨midJ, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjJ)⟩
      | inG0 aH bH hXH hpH hltH =>
        cases hlocJ with
        | inG1 _ _ _ hpJ hltJ => exfalso; omega
        | isM _ hpJ => exfalso; omega
        | inG0 aJ bJ hXJ hpJ _ =>
          have ⟨A, B, C, hX2⟩ := ordered_split_of_lt hXH hXJ (by omega)
          -- In `X = revSeg C ++ J^R :: (revSeg B ++ H^R :: revSeg A)`, `J^R` comes FIRST!
          -- Swap `(7,8) ↔ (9,10)` so `J^R` matches `.blk 7 8` and `H^R` matches `.blk 9 10`!
          refine ⟨.sec3SameGapTwo sec .g0, realize_two_same_gap ctx (tokY := .sing 5)
            (t1 := .blk 7 8) (t2 := .blk 9 10) (g := .g0)
            (v5 := e5) (v6 := 0) (v7 := j2) (v8 := j1) (v9 := h2) (v10 := h1) (by simp)
            (by simp [rootState, baseLayout_S]) (htY j2 j1 h2 h1)
            ⟨revSeg C, revSeg B, revSeg A, (j1 :: midJ ++ [j2]).reverse, (h1 :: midH ++ [h2]).reverse,
              revSeg_split_two hX2,
              ⟨midJ.reverse, by simp [extEnv]⟩,
              ⟨midH.reverse, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjJ hadjH)⟩
        | inG2 aJ bJ hZJ _ =>
          refine ⟨.sec3DiffGap sec .g0 .g2 (by decide), realize_two_diff_gaps ctx (tokY := .sing 5)
            (tA := .blk 7 8) (tB := .blk 10 9) (gA := .g0) (gB := .g2)
            (v5 := e5) (v6 := 0) (v7 := h2) (v8 := h1) (v9 := j2) (v10 := j1)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_S]) (htY h2 h1 j2 j1)
            ⟨revSeg bH, revSeg aH, (h1 :: midH ++ [h2]).reverse, revSeg_split_one hXH,
              ⟨midH.reverse, by simp [extEnv]⟩⟩
            ⟨aJ, bJ, j1 :: midJ ++ [j2], hZJ, ⟨midJ, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjJ)⟩
      | inG2 aH bH hZH hpH =>
        cases hlocJ with
        | inG1 _ _ _ hpJ hltJ => exfalso; omega
        | isM _ hpJ => exfalso; omega
        | inG0 _ _ _ hpJ hltJ => exfalso; omega
        | inG2 aJ bJ hZJ hpJ =>
          have ⟨A, B, C, hZ2⟩ := ordered_split_of_lt hZH hZJ (by omega)
          refine ⟨.sec3SameGapTwo sec .g2, realize_two_same_gap ctx (tokY := .sing 5)
            (t1 := .blk 8 7) (t2 := .blk 10 9) (g := .g2)
            (v5 := e5) (v6 := 0) (v7 := h2) (v8 := h1) (v9 := j2) (v10 := j1) (by simp)
            (by simp [rootState, baseLayout_S]) (htY h2 h1 j2 j1)
            ⟨A, B, C, h1 :: midH ++ [h2], j1 :: midJ ++ [j2], hZ2,
              ⟨midH, by simp [extEnv]⟩, ⟨midJ, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjJ)⟩
    | c8 e5 e6 h1 h2 d midY midH XP YP ZP hmr hadjH hadjD =>
      right
      have hcons := hmrP.symm.trans hmr
      have hry : ctx.ry = e5 :: midY ++ [e6] := (List.cons.inj hcons).1
      have hrest : ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z) =
          XP ++ (h1 :: midH ++ [h2]) :: (YP ++ [d] :: ZP) := (List.cons.inj hcons).2
      have hrestD : ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z) =
          (XP ++ (h1 :: midH ++ [h2]) :: YP) ++ [d] :: ZP := by
        simpa [List.append_assoc] using hrest
      have hlocH := locate_in_P hrest
      have hlocD := locate_in_P hrestD
      have hltHD : XP.length < (XP ++ (h1 :: midH ++ [h2]) :: YP).length := by simp
      have htY : ∀ v7 v8 v9, TokMatches (extEnv ctx.env0 e5 e6 v7 v8 v9 0) (.blk 5 6) [ctx.ry] :=
        fun _ _ _ => ⟨midY, by simp [extEnv, hry]⟩
      cases hlocD with
      | isM hMeq _ =>
        exfalso; have := congrArg List.length (hMeq.trans hM_eq); simp at this
      | inG1 aD bD hYD hpD hltD =>
        cases hlocH with
        | isM _ hpH => exfalso; omega
        | inG0 _ _ _ hpH _ => exfalso; omega
        | inG2 _ _ _ hpH => exfalso; omega
        | inG1 aH bH hYH hpH _ =>
          have ⟨A, B, C, hY2⟩ := ordered_split_of_lt hYH hYD (by omega)
          refine ⟨.sec8SameGap sec .g1, realize_two_same_gap ctx (tokY := .blk 5 6)
            (t1 := .blk 8 7) (t2 := .sing 9) (g := .g1)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨A, B, C, h1 :: midH ++ [h2], [d], hY2,
              ⟨midH, by simp [extEnv]⟩, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩
      | inG0 aD bD hXD hpD hltD =>
        cases hlocH with
        | inG2 _ _ _ hpH => exfalso; omega
        | isM hMeqH _ =>
          have ⟨_, hmR⟩ := blk_endpoints_eq (hMeqH.trans hM_eq)
          refine ⟨.sec8H_mR sec .g0 (Or.inl rfl), realize_one_gap ctx (tokY := .blk 5 6)
            (t := .sing 9) (g := .g0)
            (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := d) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY 0 0 d)
            ⟨revSeg bD, revSeg aD, [d], by simpa using revSeg_split_one hXD, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase (by rw [extEnv_mR, ← hmR]; exact hadjH) hadjD)⟩
        | inG1 aH bH hYH _ _ =>
          refine ⟨.sec8DiffGap sec .g1 .g0 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 8 7) (tB := .sing 9) (gA := .g1) (gB := .g0)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨aH, bH, h1 :: midH ++ [h2], hYH, ⟨midH, by simp [extEnv]⟩⟩
            ⟨revSeg bD, revSeg aD, [d], by simpa using revSeg_split_one hXD, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩
        | inG0 aH bH hXH hpH _ =>
          have ⟨A, B, C, hX2⟩ := ordered_split_of_lt hXH hXD (by omega)
          refine ⟨.sec8SameGap sec .g0, realize_two_same_gap ctx (tokY := .blk 5 6)
            (t1 := .sing 9) (t2 := .blk 7 8) (g := .g0)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨revSeg C, revSeg B, revSeg A, [d], (h1 :: midH ++ [h2]).reverse,
              by simpa using revSeg_split_two hX2,
              by simp [TokMatches, extEnv], ⟨midH.reverse, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩
      | inG2 aD bD hZD hpD =>
        cases hlocH with
        | isM hMeqH _ =>
          have ⟨_, hmR⟩ := blk_endpoints_eq (hMeqH.trans hM_eq)
          refine ⟨.sec8H_mR sec .g2 (Or.inr rfl), realize_one_gap ctx (tokY := .blk 5 6)
            (t := .sing 9) (g := .g2)
            (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := d) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY 0 0 d)
            ⟨aD, bD, [d], hZD, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase (by rw [extEnv_mR, ← hmR]; exact hadjH) hadjD)⟩
        | inG1 aH bH hYH _ _ =>
          refine ⟨.sec8DiffGap sec .g1 .g2 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 8 7) (tB := .sing 9) (gA := .g1) (gB := .g2)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨aH, bH, h1 :: midH ++ [h2], hYH, ⟨midH, by simp [extEnv]⟩⟩
            ⟨aD, bD, [d], hZD, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩
        | inG0 aH bH hXH _ _ =>
          refine ⟨.sec8DiffGap sec .g0 .g2 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 7 8) (tB := .sing 9) (gA := .g0) (gB := .g2)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨revSeg bH, revSeg aH, (h1 :: midH ++ [h2]).reverse, revSeg_split_one hXH,
              ⟨midH.reverse, by simp [extEnv]⟩⟩
            ⟨aD, bD, [d], hZD, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩
        | inG2 aH bH hZH hpH =>
          have ⟨A, B, C, hZ2⟩ := ordered_split_of_lt hZH hZD (by omega)
          refine ⟨.sec8SameGap sec .g2, realize_two_same_gap ctx (tokY := .blk 5 6)
            (t1 := .blk 8 7) (t2 := .sing 9) (g := .g2)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨A, B, C, h1 :: midH ++ [h2], [d], hZ2,
              ⟨midH, by simp [extEnv]⟩, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩
    | c9 e5 e6 d h1 h2 midY midH XP YP ZP hmr hadjH hadjD =>
      right
      have hcons := hmrP.symm.trans hmr
      have hry : ctx.ry = e5 :: midY ++ [e6] := (List.cons.inj hcons).1
      have hrest : ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z) =
          XP ++ [d] :: (YP ++ (h1 :: midH ++ [h2]) :: ZP) := (List.cons.inj hcons).2
      have hrestH : ctx.Y' ++ ctx.M_new :: (revSeg ctx.X ++ ctx.Z) =
          (XP ++ [d] :: YP) ++ (h1 :: midH ++ [h2]) :: ZP := by
        simpa [List.append_assoc] using hrest
      have hlocD := locate_in_P hrest
      have hlocH := locate_in_P hrestH
      have hltDH : XP.length < (XP ++ [d] :: YP).length := by simp
      have htY : ∀ v7 v8 v9, TokMatches (extEnv ctx.env0 e5 e6 v7 v8 v9 0) (.blk 5 6) [ctx.ry] :=
        fun _ _ _ => ⟨midY, by simp [extEnv, hry]⟩
      cases hlocD with
      | isM hMeq _ =>
        exfalso; have := congrArg List.length (hMeq.trans hM_eq); simp at this
      | inG1 aD bD hYD hpD hltD =>
        cases hlocH with
        | isM hMeqH _ =>
          have ⟨_, hmR⟩ := blk_endpoints_eq (hMeqH.trans hM_eq)
          refine ⟨.sec9H_mR sec, realize_one_gap ctx (tokY := .blk 5 6)
            (t := .sing 9) (g := .g1)
            (v5 := e5) (v6 := e6) (v7 := 0) (v8 := 0) (v9 := d) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY 0 0 d)
            ⟨aD, bD, [d], hYD, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase (by rw [extEnv_mR, ← hmR]; exact hadjH) hadjD)⟩
        | inG1 aH bH hYH hpH _ =>
          have ⟨A, B, C, hY2⟩ := ordered_split_of_lt hYD hYH (by omega)
          refine ⟨.sec9SameGap sec .g1, realize_two_same_gap ctx (tokY := .blk 5 6)
            (t1 := .sing 9) (t2 := .blk 8 7) (g := .g1)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨A, B, C, [d], h1 :: midH ++ [h2], hY2,
              by simp [TokMatches, extEnv], ⟨midH, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩
        | inG0 aH bH hXH _ _ =>
          refine ⟨.sec9DiffGap sec .g0 .g1 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 7 8) (tB := .sing 9) (gA := .g0) (gB := .g1)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨revSeg bH, revSeg aH, (h1 :: midH ++ [h2]).reverse, revSeg_split_one hXH,
              ⟨midH.reverse, by simp [extEnv]⟩⟩
            ⟨aD, bD, [d], hYD, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩
        | inG2 aH bH hZH _ =>
          refine ⟨.sec9DiffGap sec .g2 .g1 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 8 7) (tB := .sing 9) (gA := .g2) (gB := .g1)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨aH, bH, h1 :: midH ++ [h2], hZH, ⟨midH, by simp [extEnv]⟩⟩
            ⟨aD, bD, [d], hYD, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩
      | inG0 aD bD hXD hpD hltD =>
        cases hlocH with
        | inG1 _ _ _ hpH hltH => exfalso; omega
        | isM _ hpH => exfalso; omega
        | inG0 aH bH hXH hpH _ =>
          have ⟨A, B, C, hX2⟩ := ordered_split_of_lt hXD hXH (by omega)
          refine ⟨.sec9SameGap sec .g0, realize_two_same_gap ctx (tokY := .blk 5 6)
            (t1 := .blk 7 8) (t2 := .sing 9) (g := .g0)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨revSeg C, revSeg B, revSeg A, (h1 :: midH ++ [h2]).reverse, [d],
              by simpa using revSeg_split_two hX2,
              ⟨midH.reverse, by simp [extEnv]⟩, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩
        | inG2 aH bH hZH _ =>
          refine ⟨.sec9DiffGap sec .g2 .g0 (by decide), realize_two_diff_gaps ctx (tokY := .blk 5 6)
            (tA := .blk 8 7) (tB := .sing 9) (gA := .g2) (gB := .g0)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0)
            (by decide) (by simp) (by simp) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨aH, bH, h1 :: midH ++ [h2], hZH, ⟨midH, by simp [extEnv]⟩⟩
            ⟨revSeg bD, revSeg aD, [d], by simpa using revSeg_split_one hXD, by simp [TokMatches, extEnv]⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩
      | inG2 aD bD hZD hpD =>
        cases hlocH with
        | inG1 _ _ _ hpH hltH => exfalso; omega
        | isM _ hpH => exfalso; omega
        | inG0 _ _ _ hpH hltH => exfalso; omega
        | inG2 aH bH hZH hpH =>
          have ⟨A, B, C, hZ2⟩ := ordered_split_of_lt hZD hZH (by omega)
          refine ⟨.sec9SameGap sec .g2, realize_two_same_gap ctx (tokY := .blk 5 6)
            (t1 := .sing 9) (t2 := .blk 8 7) (g := .g2)
            (v5 := e5) (v6 := e6) (v7 := h2) (v8 := h1) (v9 := d) (v10 := 0) (by simp)
            (by simp [rootState, baseLayout_B]) (htY h2 h1 d)
            ⟨A, B, C, [d], h1 :: midH ++ [h2], hZ2,
              by simp [TokMatches, extEnv], ⟨midH, by simp [extEnv]⟩⟩
            (hedges_two ctx.hbase hadjH hadjD)⟩

/-! ### Constructing `ProbeCtx` and empty-`Y` realizations for Cases 3, 8, and 9 -/

theorem merge_three_cycRun {n : Nat} {u v w : List Nat}
    (hnd : (u ++ v ++ w).Nodup)
    (hu : IsCycRun n u) (hv : IsCycRun n v) (hw : IsCycRun n w)
    (h1 : cycAdj n (u.getLast (isCycRun_ne_nil hu)) (v.head (isCycRun_ne_nil hv)))
    (h2 : cycAdj n (v.getLast (isCycRun_ne_nil hv)) (w.head (isCycRun_ne_nil hw))) :
    IsCycRun n (u ++ v ++ w) := by
  have hnd1 : (u ++ v).Nodup := (List.nodup_append.mp hnd).1
  have huv : IsCycRun n (u ++ v) := isCycRun_merge hnd1 hu hv h1
  have hlast : (u ++ v).getLast (isCycRun_ne_nil huv) = v.getLast (isCycRun_ne_nil hv) := by
    rw [List.getLast_append_of_ne_nil _ (isCycRun_ne_nil hv)]
  exact isCycRun_merge hnd huv hw (hlast ▸ h2)

theorem case3_dispatch {n b a1 a2 c1 c2 : Nat} {pi : List Nat} {midA midC : List Nat}
    {X Y Z : List (List Nat)}
    (hn : 4 ≤ n) (hperm : IsPerm n pi)
    (hmr : maximalRuns n pi = [b] :: (X ++ (a1 :: midA ++ [a2]) :: (Y ++ (c1 :: midC ++ [c2]) :: Z)))
    (hba : cycAdj n b a2) (hbc : cycAdj n b c2) :
    TightPayingStep n pi ∨ ∃ id : RootId, Realizes n pi (rootState id) := by
  let env0 : Nat → Nat := fun k => match k with | 0 => b | 1 => a1 | 2 => a2 | 3 => c1 | 4 => c2 | _ => 0
  cases Y with
  | nil =>
    right
    refine ⟨.emptyY .s3, ⟨⟨env0, [[[b]], X, [a1 :: midA ++ [a2]], [c1 :: midC ++ [c2]], Z], ?_, ?_, ?_⟩⟩⟩
    · exact ⟨rfl, trivial, ⟨midA, rfl⟩, ⟨midC, rfl⟩, trivial, trivial⟩
    · simp [hmr]
    · intro e he; simp only [rootState, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> assumption
  | cons ry Y' =>
    let r0 := [b]
    let r1 := a1 :: midA ++ [a2]
    let r2 := c1 :: midC ++ [c2]
    let M_new := r2 ++ r0 ++ r1.reverse
    let fl := fl39 r0 X.flatten r1 ry Y'.flatten r2
    let rsP := ry :: (Y' ++ M_new :: (revSeg X ++ Z))
    have hpi : pi = r0 ++ X.flatten ++ r1 ++ ry ++ Y'.flatten ++ r2 ++ Z.flatten := by
      have h := maximalRuns_flatten n pi; rw [hmr] at h
      simpa [r0, r1, r2, List.flatten_cons, List.flatten_append, List.append_assoc] using h.symm
    have hflatP : rsP.flatten = applyFlips fl pi := by
      dsimp only [rsP, fl, M_new]
      rw [hpi, four_flips_3_9]
      simp [List.flatten_cons, List.flatten_append, revSeg_flatten, List.append_assoc]
    have hpermP : IsPerm n (applyFlips fl pi) := isPerm_applyFlips fl hperm
    have hndP : rsP.flatten.Nodup := hflatP ▸ isPerm_nodup hpermP
    have hval0 := maximalRuns_valid hperm
    have hr0_c : IsCycRun n r0 := hval0 r0 (by rw [hmr]; simp [r0])
    have hr1_c : IsCycRun n r1 := hval0 r1 (by rw [hmr]; simp [r1])
    have hr2_c : IsCycRun n r2 := hval0 r2 (by rw [hmr]; simp [r2])
    have hndM : M_new.Nodup := by
      dsimp only [rsP] at hndP
      simp only [List.flatten_cons, List.flatten_append] at hndP
      exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hndP).2.1).2.1).1
    have hM_c : IsCycRun n M_new := by
      apply merge_three_cycRun hndM hr2_c hr0_c (isCycRun_reverse hr1_c)
      · have hl : r2.getLast (isCycRun_ne_nil hr2_c) = c2 := getLast_cons_append_singleton ..
        rw [hl]; exact cycAdj_symm hbc
      · have hh : r1.reverse.head (isCycRun_ne_nil (isCycRun_reverse hr1_c)) = a2 := by
          rw [List.head_reverse]; exact getLast_cons_append_singleton ..
        rw [hh]; exact hba
    have hvalP : ∀ r ∈ rsP, IsCycRun n r := by
      intro r hr; dsimp only [rsP] at hr
      simp only [List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | hY' | rfl | hX | hZ
      · exact hval0 _ (by rw [hmr]; simp)
      · exact hval0 _ (by rw [hmr]; simp [hY'])
      · exact hM_c
      · exact revSeg_valid (fun x hx => hval0 x (by rw [hmr]; simp [hx])) r hX
      · exact hval0 _ (by rw [hmr]; simp [hZ])
    have hphiP : phiRuns rsP + 30 = phiPerm n pi := by
      unfold phiPerm phiRuns potential A B
      dsimp only [rsP]; rw [hmr]
      have h1 : (a1 :: midA ++ [a2]).length ≠ 1 := by simp
      have h2 : (c1 :: midC ++ [c2]).length ≠ 1 := by simp
      have h3 : M_new.length ≠ 1 := by simp [M_new, r0, r1, r2]
      simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                 List.length_singleton, h1, h2, h3, ↓reduceIte]
      omega
    have hlenP : rsP.length + 2 = (maximalRuns n pi).length := by
      dsimp only [rsP]; rw [hmr]
      simp only [List.length_cons, List.length_append, revSeg_length]; omega
    have hM_ends : ∃ midM, M_new = env0 (mLOf .s3) :: midM ++ [env0 (mROf .s3)] :=
      ⟨midC ++ [c2, b, a2] ++ midA.reverse, by
        simp [M_new, r0, r1, r2, env0, mLOf, mROf, List.append_assoc]⟩
    exact probe_ctx_dispatch (sec := .s3) hn hperm
      { X := X, Y' := Y', Z := Z, r0 := r0, r1 := r1, r2 := r2, ry := ry, M_new := M_new,
        fl4 := fl, env0 := env0, hfl4_len := rfl, hmr_pi := hmr, hM_ends := hM_ends,
        ht0 := rfl, ht1 := ⟨midA, rfl⟩, ht2 := ⟨midC, rfl⟩,
        hbase := by intro e he; simp only [baseEdges, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption,
        hflatP := hflatP, hvalP := hvalP, hphiP := hphiP, hlenP := hlenP }

theorem case8_dispatch {n b c a1 a2 d : Nat} {pi : List Nat} {mid0 midA : List Nat}
    {X Y Z : List (List Nat)}
    (hn : 4 ≤ n) (hperm : IsPerm n pi)
    (hmr : maximalRuns n pi = (b :: mid0 ++ [c]) :: (X ++ (a1 :: midA ++ [a2]) :: (Y ++ [d] :: Z)))
    (hba : cycAdj n b a2) (hcd : cycAdj n c d) :
    TightPayingStep n pi ∨ ∃ id : RootId, Realizes n pi (rootState id) := by
  let env0 : Nat → Nat := fun k => match k with | 0 => b | 1 => c | 2 => a1 | 3 => a2 | 4 => d | _ => 0
  cases Y with
  | nil =>
    right
    refine ⟨.emptyY .s8, ⟨⟨env0, [[b :: mid0 ++ [c]], X, [a1 :: midA ++ [a2]], [[d]], Z], ?_, ?_, ?_⟩⟩⟩
    · exact ⟨⟨mid0, rfl⟩, trivial, ⟨midA, rfl⟩, rfl, trivial, trivial⟩
    · simp [hmr]
    · intro e he; simp only [rootState, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> assumption
  | cons ry Y' =>
    let r0 := b :: mid0 ++ [c]
    let r1 := a1 :: midA ++ [a2]
    let r2 := [d]
    let M_new := r2 ++ r0.reverse ++ r1.reverse
    let fl := fl8 r0 X.flatten r1 ry Y'.flatten r2
    let rsP := ry :: (Y' ++ M_new :: (revSeg X ++ Z))
    have hpi : pi = r0 ++ X.flatten ++ r1 ++ ry ++ Y'.flatten ++ r2 ++ Z.flatten := by
      have h := maximalRuns_flatten n pi; rw [hmr] at h
      simpa [r0, r1, r2, List.flatten_cons, List.flatten_append, List.append_assoc] using h.symm
    have hflatP : rsP.flatten = applyFlips fl pi := by
      dsimp only [rsP, fl, M_new]
      rw [hpi, four_flips_8]
      simp [List.flatten_cons, List.flatten_append, revSeg_flatten, List.append_assoc]
    have hpermP : IsPerm n (applyFlips fl pi) := isPerm_applyFlips fl hperm
    have hndP : rsP.flatten.Nodup := hflatP ▸ isPerm_nodup hpermP
    have hval0 := maximalRuns_valid hperm
    have hr0_c : IsCycRun n r0 := hval0 r0 (by rw [hmr]; simp [r0])
    have hr1_c : IsCycRun n r1 := hval0 r1 (by rw [hmr]; simp [r1])
    have hr2_c : IsCycRun n r2 := hval0 r2 (by rw [hmr]; simp [r2])
    have hndM : M_new.Nodup := by
      dsimp only [rsP] at hndP
      simp only [List.flatten_cons, List.flatten_append] at hndP
      exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hndP).2.1).2.1).1
    have hM_c : IsCycRun n M_new := by
      apply merge_three_cycRun hndM hr2_c (isCycRun_reverse hr0_c) (isCycRun_reverse hr1_c)
      · have hh : r0.reverse.head (isCycRun_ne_nil (isCycRun_reverse hr0_c)) = c := by
          rw [List.head_reverse]; exact getLast_cons_append_singleton ..
        rw [hh]; exact cycAdj_symm hcd
      · have hl : r0.reverse.getLast (isCycRun_ne_nil (isCycRun_reverse hr0_c)) = b := by
          rw [List.getLast_reverse]; rfl
        have hh : r1.reverse.head (isCycRun_ne_nil (isCycRun_reverse hr1_c)) = a2 := by
          rw [List.head_reverse]; exact getLast_cons_append_singleton ..
        rw [hl, hh]; exact hba
    have hvalP : ∀ r ∈ rsP, IsCycRun n r := by
      intro r hr; dsimp only [rsP] at hr
      simp only [List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | hY' | rfl | hX | hZ
      · exact hval0 _ (by rw [hmr]; simp)
      · exact hval0 _ (by rw [hmr]; simp [hY'])
      · exact hM_c
      · exact revSeg_valid (fun x hx => hval0 x (by rw [hmr]; simp [hx])) r hX
      · exact hval0 _ (by rw [hmr]; simp [hZ])
    have hphiP : phiRuns rsP + 30 = phiPerm n pi := by
      unfold phiPerm phiRuns potential A B
      dsimp only [rsP]; rw [hmr]
      have h0 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
      have h1 : (a1 :: midA ++ [a2]).length ≠ 1 := by simp
      have h3 : M_new.length ≠ 1 := by simp [M_new, r0, r1, r2]
      simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                 List.length_singleton, h0, h1, h3, ↓reduceIte]
      omega
    have hlenP : rsP.length + 2 = (maximalRuns n pi).length := by
      dsimp only [rsP]; rw [hmr]
      simp only [List.length_cons, List.length_append, revSeg_length]; omega
    have hM_ends : ∃ midM, M_new = env0 (mLOf .s8) :: midM ++ [env0 (mROf .s8)] :=
      ⟨c :: mid0.reverse ++ [b, a2] ++ midA.reverse, by
        simp [M_new, r0, r1, r2, env0, mLOf, mROf, List.append_assoc]⟩
    exact probe_ctx_dispatch (sec := .s8) hn hperm
      { X := X, Y' := Y', Z := Z, r0 := r0, r1 := r1, r2 := r2, ry := ry, M_new := M_new,
        fl4 := fl, env0 := env0, hfl4_len := rfl, hmr_pi := hmr, hM_ends := hM_ends,
        ht0 := ⟨mid0, rfl⟩, ht1 := ⟨midA, rfl⟩, ht2 := rfl,
        hbase := by intro e he; simp only [baseEdges, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption,
        hflatP := hflatP, hvalP := hvalP, hphiP := hphiP, hlenP := hlenP }

theorem case9_dispatch {n b c d a1 a2 : Nat} {pi : List Nat} {mid0 midA : List Nat}
    {X Y Z : List (List Nat)}
    (hn : 4 ≤ n) (hperm : IsPerm n pi)
    (hmr : maximalRuns n pi = (b :: mid0 ++ [c]) :: (X ++ [d] :: (Y ++ (a1 :: midA ++ [a2]) :: Z)))
    (hba : cycAdj n b a2) (hcd : cycAdj n c d) :
    TightPayingStep n pi ∨ ∃ id : RootId, Realizes n pi (rootState id) := by
  let env0 : Nat → Nat := fun k => match k with | 0 => b | 1 => c | 2 => d | 3 => a1 | 4 => a2 | _ => 0
  cases Y with
  | nil =>
    right
    refine ⟨.emptyY .s9, ⟨⟨env0, [[b :: mid0 ++ [c]], X, [[d]], [a1 :: midA ++ [a2]], Z], ?_, ?_, ?_⟩⟩⟩
    · exact ⟨⟨mid0, rfl⟩, trivial, rfl, ⟨midA, rfl⟩, trivial, trivial⟩
    · simp [hmr]
    · intro e he; simp only [rootState, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> assumption
  | cons ry Y' =>
    let r0 := b :: mid0 ++ [c]
    let r1 := [d]
    let r2 := a1 :: midA ++ [a2]
    let M_new := r2 ++ r0 ++ r1.reverse
    let fl := fl39 r0 X.flatten r1 ry Y'.flatten r2
    let rsP := ry :: (Y' ++ M_new :: (revSeg X ++ Z))
    have hpi : pi = r0 ++ X.flatten ++ r1 ++ ry ++ Y'.flatten ++ r2 ++ Z.flatten := by
      have h := maximalRuns_flatten n pi; rw [hmr] at h
      simpa [r0, r1, r2, List.flatten_cons, List.flatten_append, List.append_assoc] using h.symm
    have hflatP : rsP.flatten = applyFlips fl pi := by
      dsimp only [rsP, fl, M_new]
      rw [hpi, four_flips_3_9]
      simp [List.flatten_cons, List.flatten_append, revSeg_flatten, List.append_assoc]
    have hpermP : IsPerm n (applyFlips fl pi) := isPerm_applyFlips fl hperm
    have hndP : rsP.flatten.Nodup := hflatP ▸ isPerm_nodup hpermP
    have hval0 := maximalRuns_valid hperm
    have hr0_c : IsCycRun n r0 := hval0 r0 (by rw [hmr]; simp [r0])
    have hr1_c : IsCycRun n r1 := hval0 r1 (by rw [hmr]; simp [r1])
    have hr2_c : IsCycRun n r2 := hval0 r2 (by rw [hmr]; simp [r2])
    have hndM : M_new.Nodup := by
      dsimp only [rsP] at hndP
      simp only [List.flatten_cons, List.flatten_append] at hndP
      exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hndP).2.1).2.1).1
    have hM_c : IsCycRun n M_new := by
      apply merge_three_cycRun hndM hr2_c hr0_c (isCycRun_reverse hr1_c)
      · have hl : r2.getLast (isCycRun_ne_nil hr2_c) = a2 := getLast_cons_append_singleton ..
        rw [hl]; exact cycAdj_symm hba
      · have hl : r0.getLast (isCycRun_ne_nil hr0_c) = c := getLast_cons_append_singleton ..
        rw [hl]; exact hcd
    have hvalP : ∀ r ∈ rsP, IsCycRun n r := by
      intro r hr; dsimp only [rsP] at hr
      simp only [List.mem_cons, List.mem_append] at hr
      rcases hr with rfl | hY' | rfl | hX | hZ
      · exact hval0 _ (by rw [hmr]; simp)
      · exact hval0 _ (by rw [hmr]; simp [hY'])
      · exact hM_c
      · exact revSeg_valid (fun x hx => hval0 x (by rw [hmr]; simp [hx])) r hX
      · exact hval0 _ (by rw [hmr]; simp [hZ])
    have hphiP : phiRuns rsP + 30 = phiPerm n pi := by
      unfold phiPerm phiRuns potential A B
      dsimp only [rsP]; rw [hmr]
      have h0 : (b :: mid0 ++ [c]).length ≠ 1 := by simp
      have h2 : (a1 :: midA ++ [a2]).length ≠ 1 := by simp
      have h3 : M_new.length ≠ 1 := by simp [M_new, r0, r1, r2]
      simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                 List.length_singleton, h0, h2, h3, ↓reduceIte]
      omega
    have hlenP : rsP.length + 2 = (maximalRuns n pi).length := by
      dsimp only [rsP]; rw [hmr]
      simp only [List.length_cons, List.length_append, revSeg_length]; omega
    have hM_ends : ∃ midM, M_new = env0 (mLOf .s9) :: midM ++ [env0 (mROf .s9)] :=
      ⟨midA ++ [a2, b] ++ mid0 ++ [c], by
        simp [M_new, r0, r1, r2, env0, mLOf, mROf, List.append_assoc]⟩
    exact probe_ctx_dispatch (sec := .s9) hn hperm
      { X := X, Y' := Y', Z := Z, r0 := r0, r1 := r1, r2 := r2, ry := ry, M_new := M_new,
        fl4 := fl, env0 := env0, hfl4_len := rfl, hmr_pi := hmr, hM_ends := hM_ends,
        ht0 := ⟨mid0, rfl⟩, ht1 := rfl, ht2 := ⟨midA, rfl⟩,
        hbase := by intro e he; simp only [baseEdges, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption,
        hflatP := hflatP, hvalP := hvalP, hphiP := hphiP, hlenP := hlenP }

/-! ### Master Root Theorem -/

/-- **Master Root Reduction Theorem**:
    Every concrete permutation `pi` of size `n ≥ 4` with `≥ 2` maximal runs either admits
    an immediate `TightPayingStep n pi`, or realizes one of the 204 typed symbolic prestates `rootState id`. -/
theorem root_step_or_prestate {n : Nat} {pi : List Nat}
    (hn : 4 ≤ n) (hperm : IsPerm n pi) (h2 : 2 ≤ (maximalRuns n pi).length) :
    TightPayingStep n pi ∨ ∃ id : RootId, Realizes n pi (rootState id) := by
  have hphi34 : 34 ≤ phiPerm n pi := phiPerm_ge_34_of_ge_two hn hperm h2
  cases classify_root hn hperm h2 with
  | c1 b w pre post hmr hadj =>
    have ⟨_, _, hdesc1, hphi_le⟩ := one_flip_merge_decomp hperm hmr (List.cons_ne_nil b []) (List.cons_ne_nil w []) hadj
    have hphi_eq : phiRuns (revSeg pre ++ ([b].reverse ++ [w]) :: post) + 9 = phiPerm n pi := by
      unfold phiPerm phiRuns potential A B; rw [hmr]
      have hne : ([b].reverse ++ [w]).length ≠ 1 := by simp
      simp only [countS, countB, countS_append, countB_append, countS_revSeg, countB_revSeg,
                 List.length_singleton, ↓reduceIte, hne]; omega
    exact Or.inl (tight_of_paying_finish hn hperm
      (fl := [([b] ++ pre.flatten).length])
      (by simpa [applyFlips] using hdesc1)
      (by simp only [applyFlips, List.length_singleton, C]; omega)
      (fun _ => by simp; omega))
  | c2 b w q mid pre post hmr hadj =>
    have ⟨k, hdesc, hdrop⟩ := direct_c2_drop13 hperm hmr hadj
    exact Or.inl (tight_of_paying_finish hn hperm (fl := [k])
      (by simpa [applyFlips] using hdesc)
      (by simp [applyFlips, C]; omega)
      (fun _ => by simp; omega))
  | c4 b c w mid0 pre post hmr hadj =>
    have ⟨k, hdesc, hdrop⟩ := direct_c4_drop13 hperm hmr hadj
    exact Or.inl (tight_of_paying_finish hn hperm (fl := [k])
      (by simpa [applyFlips] using hdesc)
      (by simp [applyFlips, C]; omega)
      (fun _ => by simp; omega))
  | c5 b c w q mid0 mid1 pre post hmr hadj =>
    have ⟨k, hdesc, hdrop⟩ := direct_c5_drop17 hperm hmr hadj
    exact Or.inl (tight_of_paying_finish hn hperm (fl := [k])
      (by simpa [applyFlips] using hdesc)
      (by simp [applyFlips, C]; omega)
      (fun _ => by simp; omega))
  | c6 b c h1 h2 k1 k2 mid0 midH midK preH postH preK postK _ hmrK _ hadjK =>
    have hpreK_ne : preK ≠ [] := by
      intro hnil
      have hna := hmrK ▸ maximalRuns_noAdj n pi
      rw [hnil, List.nil_append] at hna
      have hl : (b :: mid0 ++ [c]).getLast (List.cons_ne_nil _ _) = c := getLast_cons_append_singleton ..
      exact hna.1 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (by rw [hl]; exact hadjK)
    have hm3 : 3 ≤ (maximalRuns n pi).length := by
      have hp : 1 ≤ preK.length := length_pos_of_ne_nil' hpreK_ne
      rw [hmrK]; simp; omega
    have hphi39 : 39 ≤ phiPerm n pi := by have := phiPerm_ge_13_mul n pi; omega
    rcases direct_c6_two hperm hmrK hadjK with ⟨fl, hlen2, hdesc, hphi⟩
    exact Or.inl (tight_of_paying_finish hn hperm hdesc hphi (fun _ => by omega))
  | c7 b c h1 h2 k1 k2 mid0 midH midK preH postH preK postK hmrH hmrK hneHK _ hadjK =>
    have hm3 : 3 ≤ (maximalRuns n pi).length := by
      have h1 : preH.length + 2 ≤ (maximalRuns n pi).length := by rw [hmrH]; simp
      have h2' : preK.length + 2 ≤ (maximalRuns n pi).length := by rw [hmrK]; simp
      omega
    have hphi39 : 39 ≤ phiPerm n pi := by have := phiPerm_ge_13_mul n pi; omega
    rcases direct_c7_two hperm hmrK hadjK with ⟨fl, hlen2, hdesc, hphi⟩
    exact Or.inl (tight_of_paying_finish hn hperm hdesc hphi (fun _ => by omega))
  | c3 b a1 a2 c1 c2 midA midC X Y Z hmr hba hbc =>
    exact case3_dispatch hn hperm hmr hba hbc
  | c8 b c a1 a2 d mid0 midA X Y Z hmr hba hcd =>
    exact case8_dispatch hn hperm hmr hba hcd
  | c9 b c d a1 a2 mid0 midA X Y Z hmr hba hcd =>
    exact case9_dispatch hn hperm hmr hba hcd

end Pancake.Proof
