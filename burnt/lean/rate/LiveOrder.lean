import rate.LocalInput
import rate.Chronology
import rate.BreakCycle

/-!
A surviving sender facing a later cut is blocked by that cut. The
blocked sender's terminal opens a cycle in the component order, even
if the later cut is processed as a singleton in this trial.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Ledger Payment Incidences
open Assembly Wiring Timing Clocks Phases Dependencies Trimming FinalSteps Mounting

variable {xs ys : Word} {h x y z j : Nat} {u v : Word} {τ : Word → Nat}
    {fired keep : List Nat} {B : Board}

/-- A nonterminal visit necessarily carries a retained arrow. -/
theorem sends_of_last_ne (hp : 0 < h) (sound : Sound B keep h)
    (diff : x ≠ last B keep x) : sends B keep x := by
  apply Classical.byContradiction
  intro no
  apply diff
  symm
  apply last_eq hp sound
  rintro ⟨y,j,e⟩
  exact no ⟨j,e.1,e.2.1⟩

private theorem after_drop {rows : List Nat} (nd : rows.Nodup)
    (mz : z ∈ rows) (my : y ∈ rows) (le : rows.idxOf z ≤ rows.idxOf y) :
    ∃ rest, rows.drop (rows.idxOf z) = z::rest ∧ y ∈ z::rest := by
  obtain ⟨i,atZ⟩ := List.mem_iff_getElem?.mp mz
  obtain ⟨j,atY⟩ := List.mem_iff_getElem?.mp my
  rw [ComponentOrder.rank nd atZ,ComponentOrder.rank nd atY] at le
  rw [ComponentOrder.rank nd atZ]
  obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp
    (show (rows.drop i).head? = some z by rw [List.head?_drop,atZ])
  refine ⟨rest,eq,?_⟩
  rw [← eq]
  apply List.mem_of_getElem? (i := j-i)
  rw [List.getElem?_drop,Nat.add_sub_of_le le,atY]

private theorem same_head {rows : List Nat} (m : z ∈ rows) (y : Nat) :
    rows.head?.getD y = rows.head?.getD z := by
  cases rows with
  | nil => contradiction
  | cons => rfl

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "R" => Dependencies.direction xs ys sys.past D

theorem live_block (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      Refined s.a.out (s.x fired).live s.left.time τ →
      u ∈ (s.x fired).live → 2 ≤ u.length → x ∈ u.map visitIndex →
      v ∈ (s.x fired).live → y ∈ v.map visitIndex → sends A kept x →
      ((R x = true ∧ y = x+1) ∨ (R x = false ∧ x = y+1)) → τ u ≤ τ v →
      ∃ j, Dependencies.Blocks A sys.pieces R kept y x j ∧
        sys.pool.graph kept y = some ⟨last A kept x,j⟩ := by
  intro plan w kept good s ref mu long mx mv my send face le
  let state := Windows.strip w.wheels (w.stateAt i)
  have read : arrows sys.pool state = kept := Thinning.selected w good.mem
  have real {a : Word} {k : Nat} (m : a ∈ (s.x fired).live) (hit : k ∈ a.map visitIndex) :
      k < (A).vs.length ∧ k ∉ IdealRows.changes xs ys sys.past D h := by
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp hit
    have alive := (s.input_sites vx vy good.contacts fired m q mq).2
    exact ⟨by simpa [Dependencies.input,sites,ids] using alive.1,alive.2⟩
  obtain ⟨lx,ax⟩ := real mu mx
  obtain ⟨ly,ay⟩ := real mv my
  have faces : Dependencies.Faces sys.pieces R x y := by
    rcases face with ⟨r,rfl⟩|⟨r,rfl⟩
    · exact .inl ⟨r,rfl,across vx vy sys.pre good.contacts ly ax ay⟩
    · exact .inr ⟨r,rfl,across vx vy sys.pre good.contacts lx ay ax⟩
  have no : ¬ Early A sys.pool sys.intervals w.f state y :=
    fun early => Nat.not_lt_of_le le
      (early_before_all vx vy labels ne hh hn sys test i good.mem s ref mv my early mu long)
  have late := pending vx vy labels sys.pre sys.wire sys.part w.f state ly ay no
  rw [read] at late
  obtain ⟨j,mj,atX⟩ := send
  have sound := sys.wire.trimmed state
  have sep := ComponentOrder.separated sys.wire state
  rw [read] at sound sep
  have block : Dependencies.Blocks A sys.pieces R kept y x j := by
    refine ⟨ly,faces,late.resolve_right ?_,mj,atX⟩
    rintro ⟨k,mk,atY⟩
    rcases faces with ⟨_,rfl,fit⟩|⟨_,rfl,fit⟩
    · exact Dependencies.adjacent sound sep mj mk atX atY fit
    · exact Dependencies.adjacent sound sep mk mj atY atX fit
  obtain ⟨⟨a,b⟩,hit,dst,sender⟩ := Dependencies.complete sound sep sys.wire.direction block
  refine ⟨j,block,?_⟩
  rw [sys.pre.graph]
  change a = last A kept x at dst
  change b = j at sender
  subst a b
  exact hit

/-- The suffix at the sender's terminal still contains its blocker.
Both clocks use the same component start, including for a singleton. -/
theorem live_suffix (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    let z := last A kept x
    let rows := (ComponentOrder.choose test (ComponentOrder.view A sys.pool kept z)).rows
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      Refined s.a.out (s.x fired).live s.left.time τ →
      u ∈ (s.x fired).live → 2 ≤ u.length → x ∈ u.map visitIndex →
      v ∈ (s.x fired).live → y ∈ v.map visitIndex →
      Dependencies.Blocks A sys.pieces R kept y x j →
      sys.pool.graph kept y = some ⟨z,j⟩ → τ u ≤ τ v →
      ∃ rest, rows.drop (rows.idxOf z) = z::rest ∧ y ∈ z::rest := by
  intro plan w kept z rows good s ref mu long mx mv my block arc le
  have conn : Connected (sys.pool.graph kept) z y := .backward (.refl _) arc
  have sound := sound_input vx vy labels good.contacts (Reassembly.positioned vy _ _)
  have sep : Dependencies.Separated A sys.pieces kept := ⟨good.contacts.partition.symm,
    good.contacts.spacing⟩
  have ty := block.terminal sound sep
  obtain ⟨mz,tz,⟨_,_,incoming⟩,_⟩ :=
    row_terminal vx vy labels ne hh hn sys test i good s mu long mx
  obtain ⟨cz,_,lz⟩ := late_terminal_clock vx vy labels ne hh hn sys test i good s mu mz tz
    (.inr ⟨_,incoming.2.2⟩)
  obtain ⟨cy,_,ly⟩ := late_terminal_clock vx vy labels ne hh hn sys test i good s mv my ty block.late
  let order := ComponentOrder.choose test (ComponentOrder.view A sys.pool kept z)
  have nd : rows.Nodup := order.perm.symm.nodup (ComponentOrder.clean _ _ _)
  have az : z ∈ rows := order.perm.symm.subset (ComponentOrder.mem.mpr ⟨lz,.refl _⟩)
  have ay : y ∈ rows := order.perm.symm.subset (ComponentOrder.mem.mpr ⟨ly,conn⟩)
  apply after_drop nd az ay
  rw [← ComponentOrder.same_view A conn] at cy
  change s.left.time (entry s.a.out v) =
    Classes.redRank h (false,w.stateAt i (Timing.input sys.pool (rows.head?.getD y)) +
      rows.idxOf y) at cy
  change s.left.time (entry s.a.out u) =
    Classes.redRank h (false,w.stateAt i (Timing.input sys.pool (rows.head?.getD z)) +
      rows.idxOf z) at cz
  rw [same_head az y] at cy
  apply Nat.le_of_not_gt
  intro flip
  exact Nat.not_lt_of_le le (ref v mv u mu (by rw [cy,cz];simp [Classes.redRank,flip]))

/-- A sender whose facing neighbor has not yet been processed is the
unique blocked sender at the chosen cycle step. -/
theorem live_order (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    let z := last A kept x
    let rows := (ComponentOrder.choose test (ComponentOrder.view A sys.pool kept z)).rows
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      Refined s.a.out (s.x fired).live s.left.time τ →
      u ∈ (s.x fired).live → 2 ≤ u.length → x ∈ u.map visitIndex →
      v ∈ (s.x fired).live → y ∈ v.map visitIndex → sends A kept x →
      ((R x = true ∧ y = x+1) ∨ (R x = false ∧ x = y+1)) → τ u ≤ τ v →
      ∃ j rest, Dependencies.Blocks A sys.pieces R kept y x j ∧
        sys.pool.graph kept y = some ⟨z,j⟩ ∧
        rows.drop (rows.idxOf z) = z::rest ∧ y ∈ z::rest ∧
        (¬∃ a ∈ z::rest, ComponentOrder.Free (sys.pool.graph kept) (z::rest) a) ∧
        rank A y ≤ rank A z ∧ ¬Head A x ∧ ¬Has A y ∧
        Dependencies.side xs ys sys.past y (!(R x)) = none ∧
        ∃ k ∈ kept, At A y (headSlot D k) ∧
          Dependencies.side xs ys sys.past y (R x) = some (headSlot D k) := by
  intro plan w kept z rows good s ref mu long mx mv my send face le
  obtain ⟨j,block,arc⟩ :=
    live_block vx vy labels ne hh hn sys test i good s ref mu long mx mv my send face le
  obtain ⟨rest,suffix,hit⟩ :=
    live_suffix vx vy labels ne hh hn sys test i good s ref mu long mx mv my block arc le
  exact ⟨j,rest,block,arc,suffix,hit,
    break_cycle vx vy labels hh sys test order good.contacts suffix block rfl hit⟩

end BurntLimit.Rate.Input
