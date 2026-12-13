import PancakeProof.Terminal

/-!
Purely computable symbolic states, observation/peek expansion, gap-aware cut replay,
and decision-tree checker `checkTree : SymState → CertTree → Bool`.

Design choices for fast, axiom-free Lean kernel reduction (`rfl`):
- Monotonic endpoint IDs (`nextId`): no canonical relabeling or hash keys inside Lean.
- Positional child lists in `CertTree.observe`, aligned 1-to-1 with `expandEndpoint`.
- Cycle detection via connected-component saturation (`cap = 0` for all vertices in the
  component), only invoked when both endpoints have remaining capacity `1`.
- Direct structural recursion (`Nat.beq`/`Nat.ble`/`Nat.blt`) in hot replay paths.
-/

namespace Pancake.Proof

open Pancake.Standalone13_8

inductive SymTok where
  | gap
  | sing (id : Nat)
  | blk (l r : Nat)
  deriving Repr, DecidableEq, BEq

inductive PeekSide where
  | top
  | bot
  deriving Repr, DecidableEq, BEq

structure SymState where
  tokens : List SymTok
  edges  : List (Nat × Nat)
  cycle  : Bool
  nextId : Nat
  deriving Repr, DecidableEq, BEq

inductive CertTree where
  | leaf (cuts : List Nat)
  | smartLeaf (cuts : List Nat) (words : List (List Nat))
  | impossibleAdjacent
  | impossibleCycle
  | terminal3Run
  | observe (ep : Nat) (children : List CertTree)
  | gapPeek (gIdx : Nat) (side : PeekSide) (emptyT blockT singT : CertTree)
  deriving Repr

def normEdge (u v : Nat) : Nat × Nat :=
  if Nat.blt u v then (u, v) else (v, u)

def hasEdgePair : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => false
  | (a, b) :: rest, u, v =>
    if Nat.beq a u && Nat.beq b v then true else hasEdgePair rest u v

def hasEdge (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  if Nat.blt u v then hasEdgePair edges u v else hasEdgePair edges v u

def memNat : List Nat → Nat → Bool
  | [], _ => false
  | a :: rest, x => if Nat.beq a x then true else memNat rest x

def tokenIds : List SymTok → List Nat
  | [] => []
  | .gap :: rest => tokenIds rest
  | .sing a :: rest => a :: tokenIds rest
  | .blk l r :: rest => l :: r :: tokenIds rest

def numTracked : List SymTok → Nat
  | [] => 0
  | .gap :: rest => numTracked rest
  | .sing _ :: rest => 1 + numTracked rest
  | .blk _ _ :: rest => 1 + numTracked rest

def tokContains (t : SymTok) (ep : Nat) : Bool :=
  match t with
  | .gap => false
  | .sing a => Nat.beq a ep
  | .blk l r => Nat.beq l ep || Nat.beq r ep

def sameToken : List SymTok → Nat → Nat → Bool
  | [], _, _ => false
  | t :: rest, u, v =>
    if tokContains t u && tokContains t v then true else sameToken rest u v

def initCap : List SymTok → Nat → Nat
  | [], _ => 0
  | .gap :: rest, ep => initCap rest ep
  | .sing a :: rest, ep => if Nat.beq a ep then 2 else initCap rest ep
  | .blk l r :: rest, ep => if Nat.beq l ep || Nat.beq r ep then 1 else initCap rest ep

def edgeDeg : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (u, v) :: rest, ep =>
    (if Nat.beq u ep then 1 else 0) + (if Nat.beq v ep then 1 else 0) + edgeDeg rest ep

def capOf (st : SymState) (ep : Nat) : Nat :=
  initCap st.tokens ep - edgeDeg st.edges ep

def listNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat xs x) && listNodupNat xs

def listNodupEdge : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest => !(hasEdgePair rest u v) && listNodupEdge rest

/-- Computable well-formedness of a symbolic state. -/
def wellFormed (st : SymState) : Bool :=
  let ids := tokenIds st.tokens
  Nat.ble 2 (numTracked st.tokens) &&
  ids.all (fun id => Nat.blt id st.nextId) &&
  listNodupNat ids &&
  listNodupEdge st.edges &&
  st.edges.all (fun (u, v) =>
    Nat.blt u v &&
    memNat ids u &&
    memNat ids v &&
    !(sameToken st.tokens u v)) &&
  ids.all (fun id => Nat.ble (edgeDeg st.edges id) (initCap st.tokens id))

/-- Check if two consecutive non-gap tokens share a declared edge across their boundary. -/
def hasAdjacentEdgeAux (edges : List (Nat × Nat)) : List SymTok → Bool
  | [] => false
  | [_] => false
  | t1 :: t2 :: rest =>
    let adj :=
      match t1, t2 with
      | .sing a, .sing b => hasEdge edges a b
      | .sing a, .blk l _ => hasEdge edges a l
      | .blk _ r, .sing b => hasEdge edges r b
      | .blk _ r, .blk l _ => hasEdge edges r l
      | _, _ => false
    adj || hasAdjacentEdgeAux edges (t2 :: rest)

def hasAdjacentEdge (st : SymState) : Bool :=
  hasAdjacentEdgeAux st.edges st.tokens

def stripGaps : List SymTok → List SymTok
  | [] => []
  | .gap :: rest => stripGaps rest
  | t :: rest => t :: stripGaps rest

/-! ### Connected component & cycle detection (max-degree-2 graph) -/

def addIfNewNat (acc : List Nat) (x : Nat) : List Nat :=
  if memNat acc x then acc else x :: acc

def stepReachToks : List SymTok → List Nat → List Nat
  | [], vis => vis
  | .blk l r :: rest, vis =>
    let vis1 := if memNat vis l then addIfNewNat vis r else vis
    let vis2 := if memNat vis1 r then addIfNewNat vis1 l else vis1
    stepReachToks rest vis2
  | _ :: rest, vis => stepReachToks rest vis

def stepReachEdges : List (Nat × Nat) → List Nat → List Nat
  | [], vis => vis
  | (u, v) :: rest, vis =>
    let vis1 := if memNat vis u then addIfNewNat vis v else vis
    let vis2 := if memNat vis1 v then addIfNewNat vis1 u else vis1
    stepReachEdges rest vis2

def stepReach (tokens : List SymTok) (edges : List (Nat × Nat)) (vis : List Nat) : List Nat :=
  stepReachEdges edges (stepReachToks tokens vis)

def iterReach (tokens : List SymTok) (edges : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, vis => vis
  | fuel + 1, vis =>
    let vis' := stepReach tokens edges vis
    if Nat.beq vis'.length vis.length then vis else iterReach tokens edges fuel vis'

def reachComp (tokens : List SymTok) (edges : List (Nat × Nat)) (start : Nat) : List Nat :=
  iterReach tokens edges (tokenIds tokens).length [start]

def compIsClosed (tokens : List SymTok) (edges : List (Nat × Nat)) : List Nat → Bool
  | [] => true
  | id :: rest => Nat.beq (initCap tokens id) (edgeDeg edges id) && compIsClosed tokens edges rest

def compCoversAllAux (comp : List Nat) : List Nat → Bool
  | [] => true
  | id :: rest => memNat comp id && compCoversAllAux comp rest

def compCoversAll (tokens : List SymTok) (comp : List Nat) : Bool :=
  compCoversAllAux comp (tokenIds tokens)

/-- Checks whether a state is physically impossible via a closed cycle component:
    either a proper subcycle (closed component missing some tracked endpoint), OR
    a spanning cycle whose gap-stripped stack has an adjacent edge. -/
def isImpossibleCycle (st : SymState) : Bool :=
  (tokenIds st.tokens).any (fun start =>
    let comp := reachComp st.tokens st.edges start
    compIsClosed st.tokens st.edges comp &&
    (!(compCoversAll st.tokens comp) ||
      hasAdjacentEdgeAux st.edges (stripGaps st.tokens)))

/-! ### Lossless observation & gap-peek expansion -/

/-- Replace the `k`-th occurrence (0-indexed) of `.gap` in `tokens` by `rep`. -/
def replaceNthGap (rep : List SymTok) : Nat → List SymTok → Option (List SymTok)
  | _, [] => none
  | 0, .gap :: rest => some (rep ++ rest)
  | k + 1, .gap :: rest => (replaceNthGap rep k rest).map (.gap :: ·)
  | k, t :: rest => (replaceNthGap rep k rest).map (t :: ·)

def numGaps : List SymTok → Nat
  | [] => 0
  | .gap :: rest => 1 + numGaps rest
  | _ :: rest => numGaps rest

/-- Build the exhaustive list of fresh-run outcomes across all gaps (left-to-right). -/
def expandGapsAux (st : SymState) (ep : Nat) : List SymTok → List SymTok → List SymState
  | _, [] => []
  | revPre, .gap :: rest =>
    let f := st.nextId
    let p := st.nextId + 1
    let pre := revPre.reverse
    let e := normEdge ep f :: st.edges
    let nId := st.nextId + 2
    { tokens := pre ++ (.gap :: .sing f :: .gap :: rest), edges := e, cycle := false, nextId := nId } ::
    { tokens := pre ++ (.gap :: .blk f p :: .gap :: rest), edges := e, cycle := false, nextId := nId } ::
    { tokens := pre ++ (.gap :: .blk p f :: .gap :: rest), edges := e, cycle := false, nextId := nId } ::
    expandGapsAux st ep (.gap :: revPre) rest
  | revPre, t :: rest =>
    expandGapsAux st ep (t :: revPre) rest

/-- Exhaustive reconnection outcomes from `ep` to any other free tracked endpoint `other`. -/
def expandReconnectAux (st : SymState) (ep : Nat) (epCap : Nat) : List Nat → List SymState
  | [] => []
  | other :: rest =>
    let tl := expandReconnectAux st ep epCap rest
    let oCap := capOf st other
    if Nat.beq other ep || Nat.beq oCap 0 || sameToken st.tokens ep other || hasEdge st.edges ep other then
      tl
    else
      let newEdges := normEdge ep other :: st.edges
      if Nat.beq epCap 1 && Nat.beq oCap 1 then
        let comp := reachComp st.tokens newEdges ep
        if compIsClosed st.tokens newEdges comp then
          if compCoversAll st.tokens comp then
            { tokens := stripGaps st.tokens, edges := newEdges, cycle := true, nextId := st.nextId } :: tl
          else
            tl
        else
          { tokens := st.tokens, edges := newEdges, cycle := false, nextId := st.nextId } :: tl
      else
        { tokens := st.tokens, edges := newEdges, cycle := false, nextId := st.nextId } :: tl

def expandReconnect (st : SymState) (ep : Nat) : List SymState :=
  expandReconnectAux st ep (capOf st ep) (tokenIds st.tokens)

/-- Exhaustive disjunction of ALL physically possible outcomes of observing free endpoint `ep`. -/
def expandEndpoint (st : SymState) (ep : Nat) : List SymState :=
  expandReconnect st ep ++ expandGapsAux st ep [] st.tokens

/-- Exhaustive 3-way split of `gap_peek(gIdx, side)` into `(empty, block, singleton)`. -/
def gapPeek (st : SymState) (gIdx : Nat) (side : PeekSide) :
    Option (SymState × SymState × SymState) :=
  if st.cycle then none
  else
    let f := st.nextId
    let p := st.nextId + 1
    let repB := match side with | .top => [.blk f p, .gap] | .bot => [.gap, .blk f p]
    let repS := match side with | .top => [.sing f, .gap] | .bot => [.gap, .sing f]
    match replaceNthGap [] gIdx st.tokens,
          replaceNthGap repB gIdx st.tokens,
          replaceNthGap repS gIdx st.tokens with
    | some tE, some tB, some tS =>
      some (
        { st with tokens := tE },
        { st with tokens := tB, nextId := st.nextId + 2 },
        { st with tokens := tS, nextId := st.nextId + 2 }
      )
    | _, _, _ => none

/-! ### Gap-aware symbolic cut replay -/

inductive LiveObj where
  | gap (gid : Nat)
  | run (l r : Nat)
  deriving Repr, DecidableEq, BEq

def initLiveAux : Nat → List SymTok → List LiveObj
  | _, [] => []
  | gid, .gap :: rest => .gap gid :: initLiveAux (gid + 1) rest
  | gid, .sing a :: rest => .run a a :: initLiveAux gid rest
  | gid, .blk l r :: rest => .run l r :: initLiveAux gid rest

def initLive (tokens : List SymTok) : List LiveObj :=
  initLiveAux 0 tokens

def revObj : LiveObj → LiveObj
  | .gap gid => .gap gid
  | .run l r => .run r l

def hasRunPref : Nat → List LiveObj → Bool
  | 0, _ => false
  | _, [] => false
  | _ + 1, .run _ _ :: _ => true
  | k + 1, .gap _ :: rest => hasRunPref k rest

def revTakeObj : Nat → List LiveObj → List LiveObj → List LiveObj × List LiveObj
  | 0, acc, rest => (acc, rest)
  | _, acc, [] => (acc, [])
  | k + 1, acc, o :: rest => revTakeObj k (revObj o :: acc) rest

def collapseGo (edges : List (Nat × Nat)) : List LiveObj → List LiveObj → List LiveObj
  | revAcc, [] => revAcc.reverse
  | .run l1 r1 :: accTail, .run l2 r2 :: rest =>
    if hasEdge edges r1 l2 then
      collapseGo edges (.run l1 r2 :: accTail) rest
    else
      collapseGo edges (.run l2 r2 :: .run l1 r1 :: accTail) rest
  | revAcc, o :: rest =>
    collapseGo edges (o :: revAcc) rest

def collapseLive (edges : List (Nat × Nat)) (seq : List LiveObj) : List LiveObj :=
  collapseGo edges [] seq

def stepLive (edges : List (Nat × Nat)) (live : List LiveObj) (cut : Nat) : Option (List LiveObj) :=
  if Nat.ble 1 cut && Nat.ble cut live.length && hasRunPref cut live then
    let (revPref, suf) := revTakeObj cut [] live
    some (collapseLive edges (revPref ++ suf))
  else
    none

def replayLive (edges : List (Nat × Nat)) : List LiveObj → List Nat → Option (List LiveObj)
  | live, [] => some live
  | live, cut :: rest =>
    match stepLive edges live cut with
    | some live' => replayLive edges live' rest
    | none => none

def liveRuns : List LiveObj → Nat
  | [] => 0
  | .gap _ :: rest => liveRuns rest
  | .run _ _ :: rest => 1 + liveRuns rest

def livePhi : List LiveObj → Nat
  | [] => 0
  | .gap _ :: rest => livePhi rest
  | .run l r :: rest => (if Nat.beq l r then A else B) + livePhi rest

def liveGaps : List LiveObj → List Nat
  | [] => []
  | .gap gid :: rest => gid :: liveGaps rest
  | .run _ _ :: rest => liveGaps rest

def allLtNat (k : Nat) : List Nat → Bool
  | [] => true
  | g :: rest => Nat.blt g k && allLtNat k rest

/-- Check that `gs` is a permutation of `List.range k` (no duplicates, all `< k`, length `k`). -/
def isRangePerm (k : Nat) (gs : List Nat) : Bool :=
  Nat.beq gs.length k && listNodupNat gs && allLtNat k gs

def firstLiveRun : List LiveObj → Option (Nat × Nat)
  | [] => none
  | .gap _ :: rest => firstLiveRun rest
  | .run l r :: _ => some (l, r)

def checkLeafCuts (st : SymState) (cuts : List Nat) : Bool :=
  match cuts with
  | [] => false
  | _ =>
    if hasAdjacentEdge st then false
    else
      let init := initLive st.tokens
      let nGaps := numGaps st.tokens
      match replayLive st.edges init cuts with
      | none => false
      | some fin =>
        isRangePerm nGaps (liveGaps fin) &&
        Nat.blt (liveRuns fin) (liveRuns init) &&
        Nat.ble (C * cuts.length + livePhi fin) (livePhi init)

/-- Tight check for an ordinary leaf (no smart-finish word table needed):
    passes `checkLeafCuts`, AND if it reaches 1 tracked run with symbolic slack `< 6`,
    its wraparound edge creates an adjacent boundary (so a 1-run concrete finish with
    empty gaps is physically impossible). -/
def checkLeafNoWords (st : SymState) (cuts : List Nat) : Bool :=
  match cuts with
  | [] => false
  | _ =>
    if hasAdjacentEdge st then false
    else
      let init := initLive st.tokens
      let nGaps := numGaps st.tokens
      match replayLive st.edges init cuts with
      | none => false
      | some fin =>
        let initPhi := livePhi init
        let finPhi := livePhi fin
        let finRuns := liveRuns fin
        isRangePerm nGaps (liveGaps fin) &&
        Nat.blt finRuns (liveRuns init) &&
        Nat.ble (C * cuts.length + finPhi) initPhi &&
        (if Nat.beq finRuns 1 && Nat.blt initPhi (C * cuts.length + finPhi + 6) then
           match firstLiveRun fin with
           | some (lF, rF) => hasAdjacentEdgeAux (normEdge lF rF :: st.edges) (stripGaps st.tokens)
           | none => false
         else true)

/-! ### Smart-finish signed-piece sorting checker (for the 26 qualifying low-slack 1-run leaves) -/

inductive PSign where
  | neg
  | zero
  | pos
  deriving Repr, DecidableEq, BEq

def negSign : PSign → PSign
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

def revTakeSigned : Nat → List (Nat × PSign) → List (Nat × PSign) → List (Nat × PSign) × List (Nat × PSign)
  | 0, acc, rest => (acc, rest)
  | _, acc, [] => (acc, [])
  | k + 1, acc, (r, s) :: rest => revTakeSigned k ((r, negSign s) :: acc) rest

def stepSigned (cur : List (Nat × PSign)) (k : Nat) : Option (List (Nat × PSign)) :=
  if Nat.ble 1 k && Nat.ble k cur.length then
    let (rp, suf) := revTakeSigned k [] cur
    some (rp ++ suf)
  else
    none

def replaySigned : List (Nat × PSign) → List Nat → Option (List (Nat × PSign))
  | cur, [] => some cur
  | cur, k :: ks =>
    match stepSigned cur k with
    | some cur' => replaySigned cur' ks
    | none => none

def isStrictlyInc : List (Nat × PSign) → Bool
  | [] => true
  | [_] => true
  | (a, _) :: (b, s) :: rest => Nat.blt a b && isStrictlyInc ((b, s) :: rest)

def allNonNeg : List (Nat × PSign) → Bool
  | [] => true
  | (_, .neg) :: _ => false
  | _ :: rest => allNonNeg rest

def checkPieceWord (pat : List (Nat × PSign)) (word : List Nat) (maxFlips : Nat) : Bool :=
  Nat.ble word.length maxFlips &&
  match replaySigned pat word with
  | some fin => isStrictlyInc fin && allNonNeg fin
  | none => false

inductive LiveChainObj where
  | gap (gid : Nat)
  | run (l r : Nat) (chain : List Nat)
  deriving Repr, DecidableEq, BEq

def initChainAux : Nat → List SymTok → List LiveChainObj
  | _, [] => []
  | gid, .gap :: rest => .gap gid :: initChainAux (gid + 1) rest
  | gid, .sing a :: rest => .run a a [a] :: initChainAux gid rest
  | gid, .blk l r :: rest => .run l r [l, r] :: initChainAux gid rest

def initChain (tokens : List SymTok) : List LiveChainObj :=
  initChainAux 0 tokens

def revChainObj : LiveChainObj → LiveChainObj
  | .gap gid => .gap gid
  | .run l r ch => .run r l ch.reverse

def hasChainRunPref : Nat → List LiveChainObj → Bool
  | 0, _ => false
  | _, [] => false
  | _ + 1, .run _ _ _ :: _ => true
  | k + 1, .gap _ :: rest => hasChainRunPref k rest

def revTakeChainObj : Nat → List LiveChainObj → List LiveChainObj → List LiveChainObj × List LiveChainObj
  | 0, acc, rest => (acc, rest)
  | _, acc, [] => (acc, [])
  | k + 1, acc, o :: rest => revTakeChainObj k (revChainObj o :: acc) rest

def collapseChainGo (edges : List (Nat × Nat)) : List LiveChainObj → List LiveChainObj → List LiveChainObj
  | revAcc, [] => revAcc.reverse
  | .run l1 r1 c1 :: accTail, .run l2 r2 c2 :: rest =>
    if hasEdge edges r1 l2 then
      collapseChainGo edges (.run l1 r2 (c1 ++ c2) :: accTail) rest
    else
      collapseChainGo edges (.run l2 r2 c2 :: .run l1 r1 c1 :: accTail) rest
  | revAcc, o :: rest =>
    collapseChainGo edges (o :: revAcc) rest

def stepChain (edges : List (Nat × Nat)) (live : List LiveChainObj) (cut : Nat) : Option (List LiveChainObj) :=
  if Nat.ble 1 cut && Nat.ble cut live.length && hasChainRunPref cut live then
    let (revPref, suf) := revTakeChainObj cut [] live
    some (collapseChainGo edges [] (revPref ++ suf))
  else
    none

def replayChain (edges : List (Nat × Nat)) : List LiveChainObj → List Nat → Option (List LiveChainObj)
  | live, [] => some live
  | live, cut :: rest =>
    match stepChain edges live cut with
    | some live' => replayChain edges live' rest
    | none => none

def firstChainRun : List LiveChainObj → Option (List Nat)
  | [] => none
  | .gap _ :: rest => firstChainRun rest
  | .run _ _ ch :: _ => some ch

def idxOfNatAux : Nat → List Nat → Nat → Option Nat
  | _, [], _ => none
  | i, a :: rest, x => if Nat.beq a x then some i else idxOfNatAux (i + 1) rest x

def idxOfNat (xs : List Nat) (x : Nat) : Option Nat :=
  idxOfNatAux 0 xs x

def rawPiecesAux (lin : List Nat) (L : Nat) : List SymTok → Option (List (Nat × PSign))
  | [] => some []
  | .gap :: rest => rawPiecesAux lin L rest
  | .sing a :: rest =>
    match idxOfNat lin a, rawPiecesAux lin L rest with
    | some pa, some tl => some ((pa, .zero) :: tl)
    | _, _ => none
  | .blk l r :: rest =>
    match idxOfNat lin l, idxOfNat lin r, rawPiecesAux lin L rest with
    | some pl, some pr, some tl =>
      if Nat.beq pr (pl + 1) then some ((pl, .pos) :: tl)
      else if Nat.beq pl (pr + 1) then some ((pr, .neg) :: tl)
      else if Nat.beq (pl + 1) L && Nat.beq pr 0 then some ((pl, .pos) :: (0, .pos) :: tl)
      else if Nat.beq pl 0 && Nat.beq (pr + 1) L then some ((0, .neg) :: (pr, .neg) :: tl)
      else none
    | _, _, _ => none

def rawPiecesForBreak (tokens : List SymTok) (cycOrd : List Nat) (brk : Nat) : Option (List (Nat × PSign)) :=
  rawPiecesAux (cycOrd.drop brk ++ cycOrd.take brk) cycOrd.length tokens

def checkOrientWords (tokens : List SymTok) (cycOrd : List Nat) (maxFlips : Nat) :
    Nat → List (List Nat) → Bool
  | brk, [] => Nat.beq brk cycOrd.length
  | brk, w :: ws =>
    match rawPiecesForBreak tokens cycOrd brk with
    | some pat => checkPieceWord pat w maxFlips && checkOrientWords tokens cycOrd maxFlips (brk + 1) ws
    | none => false

def checkSmartFinish (st : SymState) (cuts : List Nat) (words : List (List Nat)) : Bool :=
  let init := initLive st.tokens
  let maxFlips := (livePhi init + 9) / C
  match replayChain st.edges (initChain st.tokens) cuts with
  | some finC =>
    match firstChainRun finC with
    | some chain =>
      let L := chain.length
      Nat.beq words.length (2 * L) &&
      checkOrientWords st.tokens chain maxFlips 0 (words.take L) &&
      checkOrientWords st.tokens chain.reverse maxFlips 0 (words.drop L)
    | none => false
  | none => false

/-! ### Unique 3-run Case-3 empty-Y spanning-cycle detector -/

def isTerminal3Run (st : SymState) : Bool :=
  st.cycle &&
  match st.tokens with
  | [.sing b, .blk uL uR, .blk vL vR] =>
    hasEdge st.edges b uR && hasEdge st.edges b vR && hasEdge st.edges uL vL
  | _ => false

/-! ### Full decision-tree checker (mutual for clean induction & compositional splitting) -/

mutual
  def checkTree : SymState → CertTree → Bool
    | st, .leaf cuts => checkLeafNoWords st cuts
    | st, .smartLeaf cuts words => checkLeafCuts st cuts && checkSmartFinish st cuts words
    | st, .impossibleAdjacent => hasAdjacentEdge st
    | st, .impossibleCycle => isImpossibleCycle st
    | st, .terminal3Run => isTerminal3Run st
    | st, .observe ep children =>
      if st.cycle || Nat.beq (capOf st ep) 0 then
        false
      else
        checkTreeList (expandEndpoint st ep) children
    | st, .gapPeek gIdx side eT bT sT =>
      match gapPeek st gIdx side with
      | none => false
      | some (stE, stB, stS) =>
        checkTree stE eT && checkTree stB bT && checkTree stS sT

  def checkTreeList : List SymState → List CertTree → Bool
    | [], [] => true
    | s :: ss, t :: ts => checkTree s t && checkTreeList ss ts
    | _, _ => false
end

/-! ### Compositional helper lemmas for fast decomposed certificate verification -/

theorem checkTreeList_nil : checkTreeList [] [] = true := rfl

theorem checkTreeList_cons {s : SymState} {ss : List SymState}
    {t : CertTree} {ts : List CertTree}
    (h1 : checkTree s t = true) (h2 : checkTreeList ss ts = true) :
    checkTreeList (s :: ss) (t :: ts) = true := by
  simp [checkTreeList, h1, h2]

theorem checkTree_observe_of {st : SymState} {ep : Nat} {kids : List SymState}
    {cs : List CertTree}
    (hcyc : st.cycle = false) (hcap : Nat.beq (capOf st ep) 0 = false)
    (hkids : expandEndpoint st ep = kids)
    (hlist : checkTreeList kids cs = true) :
    checkTree st (.observe ep cs) = true := by
  simp [checkTree, hcyc, hcap, hkids, hlist]

theorem checkTree_gapPeek_of {st stE stB stS : SymState} {gIdx : Nat} {side : PeekSide}
    {eT bT sT : CertTree}
    (hp : gapPeek st gIdx side = some (stE, stB, stS))
    (hE : checkTree stE eT = true) (hB : checkTree stB bT = true) (hS : checkTree stS sT = true) :
    checkTree st (.gapPeek gIdx side eT bT sT) = true := by
  simp [checkTree, hp, hE, hB, hS]

end Pancake.Proof
