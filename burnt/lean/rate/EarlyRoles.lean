import rate.SenderRoles
import rate.PhysicalInterval

/-!
The actual clock of an early singleton is below the late window.
The outlet of any visit in a surviving row reads the time of the
whole row. Consequently every refinement preserves this ordering.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Batching Ledger Splices Payment Incidences
open Assembly Wiring Timing Clocks Phases Dependencies FinalSteps
open scoped Classical

variable {xs ys : Word} {h x y i W : Nat} {ps : List Piece} {past : List Phase}
    {disp : List Phase → Display} {d : Display} {p : Pool xs.length h}
    {right dir : Nat → Bool} {us : List Interval} {v : State}
    {r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right}
    {part : Partition (Dependencies.input xs ys past (disp past)) (available p) us}

local notation "B" => Dependencies.input xs ys past (disp past)

/-- Before reading the clock, the early outlet is exactly the second
slot of the interval. The equalities use the actual retained set. -/
theorem early_role (w : Work r part (clocks h) W) (mem : i ∈ p.trials w.trials)
    (face : Facing xs ys past (disp past) (available p) dir)
    (same : arrows p v = p.kept w.trials i)
    (early : Early B p us w.f v x) :
    ∃ t : Visit, (outlet (active xs ys past) dir x,t) ∈
        (Domains.domain w (active xs ys past) (residual ys xs) (disp past) dir i).zip
          (Domains.readings (eventsFor w) (w.stateAt i)) ∧ t.timed.slot.early = true := by
  obtain ⟨u,mu,rfl,activeAt⟩ := early
  let s := ComponentOrder.segment B h w.f u
  let ss := (us.map (w.f.segment B)).map (localize B (extent h))
  let ax := extra p ++ axes p
  let ws := corrections r.guide r.distinct ss
  let loc := Windows.strip ws (w.stateAt i)
  let chosen := s.view p loc
  have read : arrows p loc = p.kept w.trials i := Domains.selected_view w mem
  have vis : chosen = s.view p v := by rw [show chosen = s.view p loc from rfl,
    Segment.view,Segment.view,read,same]
  have yes : (s.early chosen).isSome := vis.symm ▸ activeAt
  obtain ⟨l,hit⟩ := Option.isSome_iff_exists.mp yes
  have first := (Option.filter_eq_some_iff.mp hit).1
  have start : l.src = u.start := by
    have eq : front s.links s.last = u.start := by
      rw [show s.links = u.steps from w.f.links B u]
      exact (part.paths u mu).walk.first
    simp [Segment.links,first,front] at eq
    exact eq
  have idx : (s.sources chosen)[0]? = some u.start := by
    rw [Segment.sources,Segment.boundaries,hit,← start]
    rfl
  have name := flag_index face (part.paths u mu) w.f loc idx
  let bit := loc (s.earlyCoin p) == 0
  let t := (s.assign p chosen 1).visit ⟨true,bit,s.a.flip⟩
  refine ⟨t,(Domains.mem_assignment w mem _ _ _ _).mpr ⟨u,mu,?_⟩,rfl⟩
  change (_,t) ∈ (Domains.flags (active xs ys past) (residual ys xs) (disp past)
    dir (p.kept w.trials i) s).zip
    (Domains.readings ((s.wiring r.guide r.distinct).entries ax ws) (w.stateAt i))
  rw [Times.timed_readings,← read]
  refine List.mem_iff_getElem?.mpr ⟨1,List.getElem?_zip_eq_some.mpr ⟨name,?_⟩⟩
  have e : (Windows.world ax ws (s.path p) (w.stateAt i)).trial.early = some bit := by
    change (s.early chosen).map (fun _ => bit) = _
    rw [hit];rfl
  rw [Balance.trace,e]
  rfl

variable {keep fired : List Nat} {ws : List Wheel} {es : List End} {marks row : Word}

/-- Orientation does not affect the time at either slot of the cut. -/
theorem outlet_time (s : Schedule.Sequence xs ys past keep d h ws es i marks)
    (dir : Nat → Bool) (live : row ∈ (s.x fired).live) (hit : x ∈ row.map visitIndex) :
    s.left.time (outlet (active xs ys past) dir x) = s.left.time (entry s.a.out row) := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp hit
  have ne : z ≠ 0 := by
    intro eq
    have ⟨l,r⟩ := Polarity.monochrome s.left.crosses live z mz
    subst z
    rw [Int.neg_zero] at r
    exact Bool.false_ne_true (r.symm.trans l)
  have cut := s.left.same.split (s.x fired)
  apply Classes.uniform
    (fun e me => cut.1 e (List.mem_flatMap.mpr ⟨_,live,me⟩))
    (fun e me => cut.2 e (List.mem_flatMap.mpr ⟨_,live,me⟩))
  let a : Slot := (visitIndex z,dir (visitIndex z))
  have side : PhaseRows.name a = z ∨ PhaseRows.name a = -z := by
    unfold a
    cases z with
    | ofNat i =>
      cases i with
      | zero => contradiction
      | succ i =>
        cases dir (visitIndex (Int.ofNat (i+1)))
        · exact .inl rfl
        · exact .inr rfl
    | negSucc i =>
      cases dir (visitIndex (Int.negSucc i))
      · exact .inr rfl
      · exact .inl rfl
  have eq : outlet (active xs ys past) dir (visitIndex z) = -s.a.out (PhaseRows.name a) := by
    rw [s.oa,PhaseRows.output,Int.neg_neg];rfl
  rw [eq]
  rcases side with e|e
  · rw [e]
    exact List.mem_map.mpr ⟨(s.a.out z,-s.a.out (-z)),List.mem_flatMap.mpr ⟨z,mz,.head _⟩,rfl⟩
  · rw [e]
    exact List.mem_map.mpr ⟨(- -s.a.out (-z),-s.a.out z),
      List.mem_flatMap.mpr ⟨z,mz,.tail _ (.head _)⟩,by simp⟩

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D

theorem system_early_of (i : Nat) :
    let w := sys.work vx vy labels ne hh hn (sys.policy vx vy hh test)
    i ∈ sys.pool.trials w.trials → ∀ s : Schedule.Rows w i,
      arrows sys.pool v = sys.pool.kept w.trials i →
      Early A sys.pool sys.intervals w.f v x →
      s.left.time (outlet (active xs ys sys.past) (facing sys.wire.ok).choose x) <
        Classes.redRank h (false,0) := by
  intro w hit s same early
  obtain ⟨t,m,bit⟩ := early_role w hit (facing sys.wire.ok).choose_spec same early
  have bound := Domains.compiled_grid vx vy labels ne hh hn enough sys.pre sys.wire sys.part
    (sys.policy vx vy hh test) i t (List.of_mem_zip m).2
  have lt := (Readings.member.mp bound).2.2
  rw [s.left.ticks _ _ m]
  change Classes.redRank h (t.timed.slot.early,w.stateAt i t.input + t.timed.shift) < _
  rw [bit]
  exact lt

theorem system_early (i : Nat) :
    let w := sys.work vx vy labels ne hh hn (sys.policy vx vy hh test)
    let state := Windows.strip w.wheels (w.stateAt i)
    i ∈ sys.pool.trials w.trials → ∀ s : Schedule.Rows w i,
      Early A sys.pool sys.intervals w.f state x →
      s.left.time (outlet (active xs ys sys.past) (facing sys.wire.ok).choose x) <
        Classes.redRank h (false,0) := by
  intro w state hit s
  exact system_early_of vx vy labels ne hh hn sys test i hit s (Thinning.selected w hit)

theorem system_late (i : Nat) :
    let w := sys.work vx vy labels ne hh hn (sys.policy vx vy hh test)
    let kept := sys.pool.kept w.trials i
    i ∈ sys.pool.trials w.trials → ∀ s : Schedule.Rows w i, Terminal A kept x →
      (∃ z, Next A kept z x) → Classes.redRank h (false,0) ≤
        s.left.time (outlet (active xs ys sys.past) (facing sys.wire.ok).choose x) := by
  intro w kept hit s sink incoming
  rw [(system_sender vx vy labels ne hh hn sys test i hit s sink incoming).2]
  exact Nat.le_add_right _ _

/-- This comparison applies to any row containing the early site.
The later row need only contain the terminal of a nonempty retained
arrow path. Neither row needs a prescribed display orientation. -/
theorem early_before {u z : Word} {τ : Word → Nat} (i : Nat) :
    let w := sys.work vx vy labels ne hh hn (sys.policy vx vy hh test)
    let kept := sys.pool.kept w.trials i
    let state := Windows.strip w.wheels (w.stateAt i)
    i ∈ sys.pool.trials w.trials → ∀ s : Schedule.Rows w i,
      Mounting.Refined s.a.out (s.x fired).live s.left.time τ →
      u ∈ (s.x fired).live → x ∈ u.map visitIndex → Early A sys.pool sys.intervals w.f state x →
      z ∈ (s.x fired).live → y ∈ z.map visitIndex → Terminal A kept y →
      (∃ q, Next A kept q y) → τ u < τ z := by
  intro w kept state hit s ref mu mx early mz my sink incoming
  apply ref u mu z mz
  let dir := (facing sys.wire.ok).choose
  rw [← outlet_time s dir mu mx,← outlet_time s dir mz my]
  exact Nat.lt_of_lt_of_le (system_early vx vy labels ne hh hn sys test i hit s early)
    (system_late vx vy labels ne hh hn sys test i hit s sink incoming)

private theorem same_port {c : Int → Nat} {edges : Ledger.Edges} {e : Cut} {j k : Int}
    (same : Classes.Same c edges) (m : e ∈ edges) (a : j ∈ ports e) (b : k ∈ ports e) :
    c j = c k := by
  have eq := same _ m
  simp [ports] at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | rfl | exact eq | exact eq.symm

private theorem next_time
    (s : Schedule.Sequence xs ys past keep (disp past) h ws es i marks)
    (face : Facing xs ys past (disp past) (available p) dir) (sub : keep ⊆ available p)
    {j : Nat} (edge : Edge B keep x j y) :
    s.left.time (outlet (active xs ys past) dir x) =
      s.left.time (outlet (active xs ys past) dir y) := by
  have ports := edgePorts face (show Edge B (available p) x j y from ⟨sub edge.1,edge.2⟩)
  have old : atCut (active xs ys past) y ∈ active xs ys past := by
    obtain ⟨_,m,_⟩ := edge.2.2
    have lt : y < (active xs ys past).length := by
      simpa [Dependencies.input,sites] using (List.getElem?_eq_some_iff.mp m).choose
    simp [atCut,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
  have same := arrangedPair (active xs ys past) dir y
  have link : atCut (residual ys xs) j ∈ picked xs ys keep := List.mem_map_of_mem edge.1
  exact (same_port s.left.same (List.mem_append_right _ link) (ports.subset (.head _))
    (ports.subset (.tail _ (.head _)))).trans
    (same_port s.left.same (List.mem_append_left _ old)
      (same.symm.subset (.head _)) (same.symm.subset (.tail _ (.head _))))

theorem terminal_time
    (r : Wiring.Local B p ps right)
    (s : Schedule.Sequence xs ys past keep (disp past) h ws es i marks)
    (sub : keep ⊆ available p)
    (live : row ∈ (s.x fired).live) (long : 2 ≤ row.length) :
    let dir := (facing r.ok).choose
    ∃ z, Terminal B keep z ∧ (∃ q, Next B keep q z) ∧
      s.left.time (entry s.a.out row) = s.left.time (outlet (active xs ys past) dir z) := by
  intro dir
  obtain ⟨a,b,t,rfl⟩ : ∃ a b t, row = a::b::t := by
    match row with
    | [] | [_] => simp at long
    | a::b::t => exact ⟨_,_,_,rfl⟩
  let e := (s.a.out a,-s.a.out (-b))
  have made : e ∈ Tally.both (s.x fired).saved := by
    rw [Trim.saved,(made_all _ _).1]
    exact List.mem_flatMap.mpr ⟨_,live,by simp [e,internal,Batching.joins,bond]⟩
  have hit := (s.x fired).stock.subset (List.mem_append_left _ made)
  obtain ⟨cut,mc,half⟩ := List.mem_flatMap.mp hit
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mc
  have arm : -s.a.out a ∈ ports (atCut (residual ys xs) j) := by
    simp [PhaseRows.both,bond,e] at half
    simp [ports];grind
  obtain ⟨x,y,ed⟩ := r.present j (sub mj)
  have next : Edge B keep x j y := ⟨mj,ed.2⟩
  obtain ⟨stop,k,walk⟩ := stops r.pos (r.ok.sub sub) y
  have arrival {c z m : Nat} (path : Route B keep c z m) (prev : ∃ q, Next B keep q c) :
      (∃ q, Next B keep q z) ∧ s.left.time (outlet (active xs ys past) dir c) =
        s.left.time (outlet (active xs ys past) dir z) := by
    induction path with
    | done => exact ⟨prev,rfl⟩
    | step e _ ih =>
      have tt := ih ⟨_,_,e⟩
      exact ⟨tt.1,(next_time s (facing r.ok).choose_spec sub e).trans tt.2⟩
  obtain ⟨incoming,equal⟩ := arrival walk ⟨x,j,next⟩
  have head : s.left.time (-s.a.out a) = s.left.time (entry s.a.out (a::b::t)) :=
    (s.left.same.split (s.x fired)).1 (s.a.out a,-s.a.out (-a))
      (List.mem_flatMap.mpr ⟨_,live,by simp [openings,bond]⟩)
  refine ⟨_,stop,incoming,head.symm.trans ?_⟩
  exact (same_port s.left.same (List.mem_append_right _ (List.mem_map_of_mem mj)) arm
    ((edgePorts (facing r.ok).choose_spec ed).subset (.head _))).trans
      ((next_time s (facing r.ok).choose_spec sub next).trans equal)

/-- The order on the surviving rows suffices. The later terminal
and its incoming arrow are recovered from the row's first contact. -/
theorem early_before_all {u z : Word} {τ : Word → Nat} (i : Nat) :
    let w := sys.work vx vy labels ne hh hn (sys.policy vx vy hh test)
    let state := Windows.strip w.wheels (w.stateAt i)
    i ∈ sys.pool.trials w.trials → ∀ s : Schedule.Rows w i,
      Mounting.Refined s.a.out (s.x fired).live s.left.time τ →
      u ∈ (s.x fired).live → x ∈ u.map visitIndex → Early A sys.pool sys.intervals w.f state x →
      z ∈ (s.x fired).live → 2 ≤ z.length → τ u < τ z := by
  intro w state hit s ref mu mx early mz long
  have sub : sys.pool.kept w.trials i ⊆ available sys.pool := by
    rw [← Thinning.selected w hit]
    exact (selected_sub _ _).subset
  obtain ⟨y,sink,incoming,eq⟩ := terminal_time sys.wire s sub mz long
  apply ref u mu z mz
  rw [← outlet_time s (facing sys.wire.ok).choose mu mx,eq]
  exact Nat.lt_of_lt_of_le (system_early vx vy labels ne hh hn sys test i hit s early)
    (system_late vx vy labels ne hh hn sys test i hit s sink incoming)

end BurntLimit.Rate.Input
