import PancakeProof.SymbolicSound

/-!
Exact typed enumeration of all 204 root prestates arising from Cases 3, 8, and 9
(3 empty-Y + 9 section-1 + 120 section-6/7 + 72 section-3/8/9 = 204 total:
180 physically realizable + 24 physically impossible via adjacent edge or cycle closure).

Every state is verified `wellFormed` directly by Lean's kernel (`allRootIds_wf`).
-/

namespace Pancake.Proof

inductive Sec389 where
  | s3 | s8 | s9
  deriving Repr, DecidableEq, BEq

inductive Gap3 where
  | g0 | g1 | g2
  deriving Repr, DecidableEq, BEq

/-- Exact index of all 204 root prestates of Sections 3, 8, and 9. -/
inductive RootId where
  | emptyY (sec : Sec389)
  | sec1 (sec : Sec389) (g : Gap3)
  -- Section {3,8,9} × 6 (66 prestates):
  | sec6SameM (sec : Sec389)
  | sec6SameBlk (sec : Sec389) (g : Gap3)
  | sec6H_mR (sec : Sec389) (kg : Gap3)
  | sec6K_mL (sec : Sec389) (hg : Gap3)
  | sec6DiffGap (sec : Sec389) (hg kg : Gap3) (hne : hg ≠ kg)
  | sec6SameGapTwo (sec : Sec389) (g : Gap3) (hAboveK : Bool)
  -- Section {3,8,9} × 7 (54 prestates):
  | sec7H_mR (sec : Sec389) (kg : Gap3)
  | sec7K_mR (sec : Sec389) (hg : Gap3)
  | sec7DiffGap (sec : Sec389) (hg kg : Gap3) (hne : hg ≠ kg)
  | sec7SameGapTwo (sec : Sec389) (g : Gap3) (hAboveK : Bool)
  -- Section {3,8,9} × 3 (27 prestates):
  | sec3One_mR (sec : Sec389) (jg : Gap3)
  | sec3DiffGap (sec : Sec389) (hg jg : Gap3) (hlt : (match hg with | .g0 => 0 | .g1 => 1 | .g2 => 2) < (match jg with | .g0 => 0 | .g1 => 1 | .g2 => 2))
  | sec3SameGapTwo (sec : Sec389) (g : Gap3)
  -- Section {3,8,9} × 8 (24 prestates):
  | sec8H_mR (sec : Sec389) (kg : Gap3) (hk : kg = .g0 ∨ kg = .g2)
  | sec8DiffGap (sec : Sec389) (hg kg : Gap3) (hrank : (match hg with | .g1 => 0 | .g0 => 2 | .g2 => 3) < (match kg with | .g1 => 0 | .g0 => 2 | .g2 => 3))
  | sec8SameGap (sec : Sec389) (g : Gap3)
  -- Section {3,8,9} × 9 (21 prestates):
  | sec9H_mR (sec : Sec389)
  | sec9DiffGap (sec : Sec389) (hg kg : Gap3) (hrank : (match kg with | .g1 => 0 | .g0 => 2 | .g2 => 3) < (match hg with | .g1 => 0 | .g0 => 2 | .g2 => 3))
  | sec9SameGap (sec : Sec389) (g : Gap3)

def gapIdx : Gap3 → Nat
  | .g0 => 0
  | .g1 => 1
  | .g2 => 2

def baseToksB : Sec389 → List SymTok
  | .s3 => [.sing 0, .gap, .blk 1 2, .blk 5 6, .gap, .blk 3 4, .gap]
  | .s8 => [.blk 0 1, .gap, .blk 2 3, .blk 5 6, .gap, .sing 4, .gap]
  | .s9 => [.blk 0 1, .gap, .sing 2, .blk 5 6, .gap, .blk 3 4, .gap]

def baseToksS : Sec389 → List SymTok
  | .s3 => [.sing 0, .gap, .blk 1 2, .sing 5, .gap, .blk 3 4, .gap]
  | .s8 => [.blk 0 1, .gap, .blk 2 3, .sing 5, .gap, .sing 4, .gap]
  | .s9 => [.blk 0 1, .gap, .sing 2, .sing 5, .gap, .blk 3 4, .gap]

def baseEdges : Sec389 → List (Nat × Nat)
  | .s3 => [(0, 2), (0, 4)]
  | .s8 => [(0, 3), (1, 4)]
  | .s9 => [(0, 4), (1, 2)]

def mLOf : Sec389 → Nat
  | .s3 => 3
  | .s8 => 4
  | .s9 => 3

def mROf : Sec389 → Nat
  | .s3 => 1
  | .s8 => 2
  | .s9 => 2

def insertInGap (toks : List SymTok) (g : Gap3) (ins : List SymTok) : List SymTok :=
  match replaceNthGap ins (gapIdx g) toks with
  | some t => t
  | none => toks

def insertOneInGap (toks : List SymTok) (g : Gap3) (t : SymTok) : List SymTok :=
  insertInGap toks g [.gap, t, .gap]

def insertTwoInGap (toks : List SymTok) (g : Gap3) (t1 t2 : SymTok) : List SymTok :=
  insertInGap toks g [.gap, t1, .gap, t2, .gap]

def insertTwoDiffGaps (toks : List SymTok) (gA gB : Gap3) (tA tB : SymTok) : List SymTok :=
  if gapIdx gA < gapIdx gB then
    insertOneInGap (insertOneInGap toks gB tB) gA tA
  else
    insertOneInGap (insertOneInGap toks gA tA) gB tB

/-- Exact symbolic `SymState` for each of the 204 `RootId` prestates. -/
def rootState : RootId → SymState
  | .emptyY .s3 =>
    { tokens := [.sing 0, .gap, .blk 1 2, .blk 3 4, .gap], edges := [(0, 2), (0, 4)], cycle := false, nextId := 5 }
  | .emptyY .s8 =>
    { tokens := [.blk 0 1, .gap, .blk 2 3, .sing 4, .gap], edges := [(0, 3), (1, 4)], cycle := false, nextId := 5 }
  | .emptyY .s9 =>
    { tokens := [.blk 0 1, .gap, .sing 2, .blk 3 4, .gap], edges := [(0, 4), (1, 2)], cycle := false, nextId := 5 }
  | .sec1 sec g =>
    { tokens := insertOneInGap (baseToksS sec) g (.sing 7),
      edges := normEdge 5 7 :: baseEdges sec, cycle := false, nextId := 8 }
  | .sec6SameM sec =>
    { tokens := baseToksB sec,
      edges := normEdge 5 (mROf sec) :: normEdge 6 (mLOf sec) :: baseEdges sec, cycle := false, nextId := 7 }
  | .sec6SameBlk sec g =>
    let blk := match g with | .g0 => .blk 7 9 | _ => .blk 9 7
    { tokens := insertOneInGap (baseToksB sec) g blk,
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 10 }
  | .sec6H_mR sec kg =>
    let kb := match kg with | .g0 => .blk 10 9 | _ => .blk 9 10
    { tokens := insertOneInGap (baseToksB sec) kg kb,
      edges := normEdge 5 (mROf sec) :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 11 }
  | .sec6K_mL sec hg =>
    let hb := match hg with | .g0 => .blk 7 8 | _ => .blk 8 7
    { tokens := insertOneInGap (baseToksB sec) hg hb,
      edges := normEdge 5 7 :: normEdge 6 (mLOf sec) :: baseEdges sec, cycle := false, nextId := 9 }
  | .sec6DiffGap sec hg kg _ =>
    let hb := match hg with | .g0 => .blk 7 8 | _ => .blk 8 7
    let kb := match kg with | .g0 => .blk 10 9 | _ => .blk 9 10
    { tokens := insertTwoDiffGaps (baseToksB sec) hg kg hb kb,
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 11 }
  | .sec6SameGapTwo sec g hAboveK =>
    let hb := match g with | .g0 => .blk 7 8 | _ => .blk 8 7
    let kb := match g with | .g0 => .blk 10 9 | _ => .blk 9 10
    { tokens := insertTwoInGap (baseToksB sec) g (if hAboveK then hb else kb) (if hAboveK then kb else hb),
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 11 }
  | .sec7H_mR sec kg =>
    let kb := match kg with | .g0 => .blk 9 10 | _ => .blk 10 9
    { tokens := insertOneInGap (baseToksB sec) kg kb,
      edges := normEdge 5 (mROf sec) :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 11 }
  | .sec7K_mR sec hg =>
    let hb := match hg with | .g0 => .blk 7 8 | _ => .blk 8 7
    { tokens := insertOneInGap (baseToksB sec) hg hb,
      edges := normEdge 5 7 :: normEdge 6 (mROf sec) :: baseEdges sec, cycle := false, nextId := 9 }
  | .sec7DiffGap sec hg kg _ =>
    let hb := match hg with | .g0 => .blk 7 8 | _ => .blk 8 7
    let kb := match kg with | .g0 => .blk 9 10 | _ => .blk 10 9
    { tokens := insertTwoDiffGaps (baseToksB sec) hg kg hb kb,
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 11 }
  | .sec7SameGapTwo sec g hAboveK =>
    let hb := match g with | .g0 => .blk 7 8 | _ => .blk 8 7
    let kb := match g with | .g0 => .blk 9 10 | _ => .blk 10 9
    { tokens := insertTwoInGap (baseToksB sec) g (if hAboveK then hb else kb) (if hAboveK then kb else hb),
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 11 }
  | .sec3One_mR sec jg =>
    let jb := match jg with | .g0 => .blk 9 10 | _ => .blk 10 9
    { tokens := insertOneInGap (baseToksS sec) jg jb,
      edges := normEdge 5 (mROf sec) :: normEdge 5 9 :: baseEdges sec, cycle := false, nextId := 11 }
  | .sec3DiffGap sec hg jg _ =>
    let hb := match hg with | .g0 => .blk 7 8 | _ => .blk 8 7
    let jb := match jg with | .g0 => .blk 9 10 | _ => .blk 10 9
    { tokens := insertTwoDiffGaps (baseToksS sec) hg jg hb jb,
      edges := normEdge 5 7 :: normEdge 5 9 :: baseEdges sec, cycle := false, nextId := 11 }
  | .sec3SameGapTwo sec g =>
    let hb := match g with | .g0 => .blk 7 8 | _ => .blk 8 7
    let jb := match g with | .g0 => .blk 9 10 | _ => .blk 10 9
    { tokens := insertTwoInGap (baseToksS sec) g hb jb,
      edges := normEdge 5 7 :: normEdge 5 9 :: baseEdges sec, cycle := false, nextId := 11 }
  | .sec8H_mR sec kg _ =>
    { tokens := insertOneInGap (baseToksB sec) kg (.sing 9),
      edges := normEdge 5 (mROf sec) :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 10 }
  | .sec8DiffGap sec hg kg _ =>
    let hb := match hg with | .g0 => .blk 7 8 | _ => .blk 8 7
    { tokens := insertTwoDiffGaps (baseToksB sec) hg kg hb (.sing 9),
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 10 }
  | .sec8SameGap sec .g0 =>
    { tokens := insertTwoInGap (baseToksB sec) .g0 (.sing 9) (.blk 7 8),
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 10 }
  | .sec8SameGap sec .g1 =>
    { tokens := insertTwoInGap (baseToksB sec) .g1 (.blk 8 7) (.sing 9),
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 10 }
  | .sec8SameGap sec .g2 =>
    { tokens := insertTwoInGap (baseToksB sec) .g2 (.blk 8 7) (.sing 9),
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 10 }
  | .sec9H_mR sec =>
    { tokens := insertOneInGap (baseToksB sec) .g1 (.sing 9),
      edges := normEdge 5 (mROf sec) :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 10 }
  | .sec9DiffGap sec hg kg _ =>
    let hb := match hg with | .g0 => .blk 7 8 | _ => .blk 8 7
    { tokens := insertTwoDiffGaps (baseToksB sec) hg kg hb (.sing 9),
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 10 }
  | .sec9SameGap sec .g0 =>
    { tokens := insertTwoInGap (baseToksB sec) .g0 (.blk 7 8) (.sing 9),
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 10 }
  | .sec9SameGap sec .g1 =>
    { tokens := insertTwoInGap (baseToksB sec) .g1 (.sing 9) (.blk 8 7),
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 10 }
  | .sec9SameGap sec .g2 =>
    { tokens := insertTwoInGap (baseToksB sec) .g2 (.sing 9) (.blk 8 7),
      edges := normEdge 5 7 :: normEdge 6 9 :: baseEdges sec, cycle := false, nextId := 10 }

/-- Kernel-checked proof that ALL 204 root prestates are `wellFormed`! -/
theorem rootState_wf (id : RootId) : wellFormed (rootState id) = true := by
  cases id with
  | emptyY sec => cases sec <;> rfl
  | sec1 sec g => cases sec <;> cases g <;> rfl
  | sec6SameM sec => cases sec <;> rfl
  | sec6SameBlk sec g => cases sec <;> cases g <;> rfl
  | sec6H_mR sec kg => cases sec <;> cases kg <;> rfl
  | sec6K_mL sec hg => cases sec <;> cases hg <;> rfl
  | sec6DiffGap sec hg kg hne => cases sec <;> cases hg <;> cases kg <;> first | exact False.elim (hne rfl) | rfl
  | sec6SameGapTwo sec g ord => cases sec <;> cases g <;> cases ord <;> rfl
  | sec7H_mR sec kg => cases sec <;> cases kg <;> rfl
  | sec7K_mR sec hg => cases sec <;> cases hg <;> rfl
  | sec7DiffGap sec hg kg hne => cases sec <;> cases hg <;> cases kg <;> first | exact False.elim (hne rfl) | rfl
  | sec7SameGapTwo sec g ord => cases sec <;> cases g <;> cases ord <;> rfl
  | sec3One_mR sec jg => cases sec <;> cases jg <;> rfl
  | sec3DiffGap sec hg jg hlt => cases sec <;> cases hg <;> cases jg <;> first | (exfalso; omega) | rfl
  | sec3SameGapTwo sec g => cases sec <;> cases g <;> rfl
  | sec8H_mR sec kg hk => cases sec <;> cases kg <;> first | rfl | (rcases hk with h | h <;> cases h)
  | sec8DiffGap sec hg kg hrank => cases sec <;> cases hg <;> cases kg <;> first | (exfalso; omega) | rfl
  | sec8SameGap sec g => cases sec <;> cases g <;> rfl
  | sec9H_mR sec => cases sec <;> rfl
  | sec9DiffGap sec hg kg hrank => cases sec <;> cases hg <;> cases kg <;> first | (exfalso; omega) | rfl
  | sec9SameGap sec g => cases sec <;> cases g <;> rfl

end Pancake.Proof
