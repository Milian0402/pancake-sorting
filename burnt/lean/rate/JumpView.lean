import rate.EdgeCenter

/-!
When a jump from an earlier row faces a terminal across a stretch
of later cuts, its component is the one containing that terminal.
In the nonadjacent case the earlier row and its blocker straddle
the current time, ruling out a separate clock window.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Ledger Payment Incidences
open Assembly Wiring Timing Clocks Phases Dependencies Trimming FinalSteps Mounting

variable {xs ys : Word} {h x z a : Nat} {u v r : Word} {τ : Word → Nat}
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "R" => Dependencies.direction xs ys sys.past D

/-- The terminal at the far end of the segment can be on any live
row of the current component. -/
theorem jump_component (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ →
    u ∈ live → 2 ≤ u.length → z ∈ u.map visitIndex → Terminal A kept z →
    r ∈ live → a ∈ r.map visitIndex → Terminal A kept a →
    Connected (sys.pool.graph kept) a z →
    v ∈ live → 2 ≤ v.length → x ∈ v.map visitIndex → τ v < τ u → sends A kept x →
    ((R x = true ∧ x < a) ∨ (R x = false ∧ a < x)) →
    (∀ k, min x a < k → k < max x a → Later live τ (τ u) k) →
    Connected (sys.pool.graph kept) (last A kept x) z ∧ x/h = a/h ∧
      (∀ t, At A x t → (t.1 ∈ (ComponentOrder.view A sys.pool kept z).selected ↔ t.1 ∈ kept)) := by
  intro plan w kept good s live ref mu len mz term ma hit ta con mv long mx old send face later
  let state := Windows.strip w.wheels (w.stateAt i)
  have read : arrows sys.pool state = kept := Thinning.selected w good.mem
  have sound := sys.wire.trimmed state
  have sep := ComponentOrder.separated sys.wire state
  rw [read] at sound sep
  have za := last_eq sys.wire.pos sound ta
  have zz := last_eq sys.wire.pos sound term
  have lateZ : Late A z := by
    obtain ⟨_,_,incoming,_⟩ := row_terminal vx vy labels ne hh hn sys test i good s mu len mz
    rw [zz] at incoming
    obtain ⟨_,_,e⟩ := incoming
    exact .inr ⟨_,e.2.2⟩
  have lateA : Late A a := by
    apply Classical.byContradiction
    intro no
    have eq := ComponentOrder.isolated (v := state) sys.wire no
      (y := z) (by rwa [read])
    exact no (eq ▸ lateZ)
  have real {k : Nat} {t : Word} (mt : t ∈ live) (mk : k ∈ t.map visitIndex) :
      k < (A).vs.length ∧ k ∉ IdealRows.changes xs ys sys.past D h := by
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mk
    have atJ := (s.input_sites vx vy good.contacts _ mt j mj).2
    exact ⟨by simpa [Dependencies.input,sites,ids] using atJ.1,atJ.2⟩
  obtain ⟨lx,ax⟩ := real mv mx
  obtain ⟨la,aa⟩ := real ma hit
  have group : x/h = a/h := by
    apply unsplit_group hh good.contacts lx la
    intro k l t
    by_cases atX : k = x
    · exact atX.symm ▸ ax
    by_cases atA : k = a
    · exact atA.symm ▸ aa
    obtain ⟨b,mb,_,mk⟩ := later k (by omega) t
    exact (real mb mk).2
  refine ⟨?_,group,fun _ site => visible_component sys la (ComponentOrder.symm con) group site⟩
  by_cases next : FacesNext R x a
  · have frontal : Dependencies.Faces sys.pieces R x a := by
      rcases next with ⟨d,rfl⟩|⟨d,rfl⟩
      · exact .inl ⟨d,rfl,across vx vy sys.pre good.contacts la ax aa⟩
      · exact .inr ⟨d,rfl,across vx vy sys.pre good.contacts lx aa ax⟩
    obtain ⟨j,mj,atX⟩ := send
    have block : Dependencies.Blocks A sys.pieces R kept a x j :=
      ⟨la,frontal,lateA,mj,atX⟩
    obtain ⟨arc,e,dst,_⟩ := Dependencies.complete sound sep sys.wire.direction block
    have actual : sys.pool.graph kept a = some arc := by rw [sys.pre.graph]; exact e
    rw [← dst]
    exact ComponentOrder.trans (.backward (.refl _) actual) con
  obtain ⟨y,toward,low,high⟩ : ∃ y, FacesNext R x y ∧ min x a < y ∧ y < max x a := by
    unfold FacesNext at next
    rcases face with ⟨d,t⟩|⟨d,t⟩
    · have off : a ≠ x+1 := fun e => next (.inl ⟨d,e⟩)
      exact ⟨x+1,.inl ⟨d,rfl⟩,by omega,by omega⟩
    · have off : x ≠ a+1 := fun e => next (.inr ⟨d,e⟩)
      exact ⟨x-1,.inr ⟨d,by omega⟩,by omega,by omega⟩
  obtain ⟨b,mb,lt,my⟩ := later y low high
  obtain ⟨j,block,arc⟩ :=
    live_block vx vy labels ne hh hn sys test i good s ref mv long mx mb my send toward (by omega)
  have c1 : InComponent A sys.pool kept x v :=
    in_component vx vy labels ne hh hn sys test i good s mv long mx (.refl _)
  have c2 : InComponent A sys.pool kept x b :=
    ⟨y,my,block.terminal sound sep,block.late,.forward (.refl _) arc⟩
  have cur : InComponent A sys.pool kept a u :=
    ⟨z,mz,term,lateZ,by rw [za]; exact ComponentOrder.symm con⟩
  apply Classical.byContradiction
  intro no
  have diff : ¬ Connected (sys.pool.graph kept) (last A kept x) (last A kept a) := by
    rw [za]
    exact fun e => no (ComponentOrder.trans e con)
  rcases touching vx vy labels ne hh hn sys test i good s ref mv mx ma hit group diff with l|r
  · exact Nat.lt_asymm lt (l _ mb c2 _ mu cur)
  · exact Nat.lt_asymm old (r _ mu cur _ mv c1)

theorem jump_view (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ →
    u ∈ live → 2 ≤ u.length → z ∈ u.map visitIndex → Terminal A kept z →
    v ∈ live → 2 ≤ v.length → x ∈ v.map visitIndex → τ v < τ u → sends A kept x →
    ((R x = true ∧ x < z) ∨ (R x = false ∧ z < x)) →
    (∀ k, min x z < k → k < max x z → Later live τ (τ u) k) →
    Connected (sys.pool.graph kept) (last A kept x) z ∧ x/h = z/h ∧
      (∀ t, At A x t → (t.1 ∈ (ComponentOrder.view A sys.pool kept z).selected ↔ t.1 ∈ kept)) := by
  intro plan w kept good s live ref mu len mz term mv long mx old send face later
  exact jump_component vx vy labels ne hh hn sys test i good s ref mu len mz term
    mu mz term (.refl _) mv long mx old send face later

end BurntLimit.Rate.Input
