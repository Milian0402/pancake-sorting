import rate.LocalInput
import rate.InputOverlap

/-!
A refinement keeps the order of the surviving visits in each input
component. For components meeting on a physical piece, the separation
of the booked windows gives a uniform order across the two components.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Ledger Payment Incidences
open Assembly Wiring Timing Clocks Phases Dependencies Trimming FinalSteps Mounting
open scoped Classical

variable {xs ys : Word} {h i x y a b : Nat} {u v : Word} {τ : Word → Nat}
    {fired keep : List Nat} {B : Board} {qs : List Link}

private theorem indices (dir : Nat → Bool) (qs : List Link) (z : Nat) (flag : Bool)
    (eq : u = if flag then (Wiring.red qs z).map (senderName dir)
      else turn ((Wiring.red qs z).map (senderName dir))) :
    x ∈ u.map visitIndex ↔ x ∈ Wiring.red qs z := by
  have neg (j : Int) : visitIndex (-j) = visitIndex j := by simp [visitIndex]
  subst u
  cases flag <;> simp [turn,List.map_reverse,Function.comp_def,neg]

private theorem index_ne {rows : List Nat} (once : rows.Nodup)
    (mx : x ∈ rows) (my : y ∈ rows) (diff : x ≠ y) : rows.idxOf x ≠ rows.idxOf y := by
  obtain ⟨j,l⟩ := List.mem_iff_getElem?.mp mx
  obtain ⟨k,r⟩ := List.mem_iff_getElem?.mp my
  rw [ComponentOrder.rank once l,ComponentOrder.rank once r]
  rintro rfl
  exact diff (Option.some.inj (l.symm.trans r))

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D

/-- Identify the terminal from any cut in a surviving nontrivial row.
All indices in the row give the same answer, in either traversal. -/
theorem row_terminal (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    let z := last A kept x
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      u ∈ (s.x fired).live → 2 ≤ u.length → x ∈ u.map visitIndex →
      z ∈ u.map visitIndex ∧ Terminal A kept z ∧ (∃ j, Next A kept j z) ∧
        ∀ j ∈ u.map visitIndex, j < (A).vs.length ∧ last A kept j = z := by
  intro plan w kept z good s live long mx
  have sub : kept ⊆ available sys.pool := by
    unfold kept
    rw [← Thinning.selected w good.mem]
    exact (Wiring.selected_sub _ _).subset
  have ok := sys.wire.ok.sub sub
  obtain ⟨l,r,qs,whole,prev,_,eq⟩ := actual vx vy labels ne hh hn sys test i good s live long
  unfold forwardWord at eq
  rw [canonical_eq sys.wire.pos ok sys.pool
    (Nat.lt_of_lt_of_le whole.inside sys.wire.inside) _ whole] at eq
  have hits (j : Nat) : j ∈ u.map visitIndex ↔ j ∈ Wiring.red qs r := indices _ _ _ _ eq
  have one (j : Nat) (m : j ∈ u.map visitIndex) : j < (A).vs.length ∧ last A kept j = r :=
    (whole.member ok sys.wire.pos).mp ((hits j).mp m)
  have lastEq : z = r := (one x mx).2
  rw [lastEq]
  exact ⟨(hits r).mpr (List.mem_append_right _ (.head _)),whole.sink,prev,one⟩

private theorem common_start {n : Nat} {p : Pool n h} {state : State}
    (lt : last B keep x < n)
    (conn : Connected (p.graph keep) (last B keep x) (last B keep y)) :
    componentStart B p test keep state x = componentStart B p test keep state y := by
  have present : last B keep x ∈
      (ComponentOrder.choose test (ComponentOrder.view B p keep (last B keep y))).rows :=
    (ComponentOrder.choose _ _).perm.symm.subset
      (ComponentOrder.mem.mpr ⟨lt,ComponentOrder.symm conn⟩)
  simp only [componentStart]
  rw [ComponentOrder.same_view B conn]
  generalize (ComponentOrder.choose test (ComponentOrder.view B p keep (last B keep y))).rows =
    rows at present ⊢
  cases rows with
  | nil => contradiction
  | cons => rfl

theorem row_clock (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    let z := last A kept x
    let start := componentStart A sys.pool test kept (w.stateAt i)
    let rows := (ComponentOrder.choose test (ComponentOrder.view A sys.pool kept z)).rows
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      u ∈ (s.x fired).live → 2 ≤ u.length → x ∈ u.map visitIndex →
      s.left.time (entry s.a.out u) = Classes.redRank h (false,start x + rows.idxOf z) ∧
        rows.idxOf z < (clocks h).K ∧ z < xs.length := by
  intro plan w kept z start rows good s live long mx
  obtain ⟨mz,sink,prev,all⟩ := row_terminal vx vy labels ne hh hn sys test i good s live long mx
  have sign := system_sender vx vy labels ne hh hn sys test i good.mem s sink prev
  have lt := Nat.lt_of_lt_of_le (all z mz).1 sys.wire.inside
  refine ⟨(outlet_time s (facing sys.wire.ok).choose live mz).symm.trans sign.2,?_,lt⟩
  have present : z ∈ rows := (ComponentOrder.choose _ _).perm.symm.subset
    (ComponentOrder.mem.mpr ⟨lt,.refl _⟩)
  apply Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr present)
  have bound := ComponentOrder.bound (x := z) (v := Windows.strip w.wheels (w.stateAt i))
    (test := test) sys.wire
  rw [ComponentOrder.order,Thinning.selected w good.mem] at bound
  exact bound

/-- Distinct terminals in the same component are strictly ordered.
The comparison uses the original full order even after withdrawals. -/
theorem chronology (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    let rows := (ComponentOrder.choose test (ComponentOrder.view A sys.pool kept x)).rows
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      Refined s.a.out (s.x fired).live s.left.time τ →
      u ∈ (s.x fired).live → 2 ≤ u.length → x ∈ u.map visitIndex → Terminal A kept x →
      v ∈ (s.x fired).live → 2 ≤ v.length → y ∈ v.map visitIndex → Terminal A kept y →
      Connected (sys.pool.graph kept) x y → x ≠ y →
        (τ u < τ v ↔ rows.idxOf x < rows.idxOf y) := by
  intro plan w kept rows good s ref mu lu mx tx mv lv my ty conn diff
  have sub : kept ⊆ available sys.pool := by
    unfold kept
    rw [← Thinning.selected w good.mem]
    exact (Wiring.selected_sub _ _).subset
  have sx := last_eq sys.wire.pos (sys.wire.ok.sub sub) tx
  have sy := last_eq sys.wire.pos (sys.wire.ok.sub sub) ty
  obtain ⟨cx,_,hx⟩ := row_clock vx vy labels ne hh hn sys test i good s mu lu mx
  obtain ⟨cy,_,hy⟩ := row_clock vx vy labels ne hh hn sys test i good s mv lv my
  have together : Connected (sys.pool.graph kept) (last A kept x) (last A kept y) := by
    rwa [sx,sy]
  have base := common_start (state := w.stateAt i) test hx together
  rw [sx] at hx cx
  rw [sy,← ComponentOrder.same_view A conn,← base] at cy
  rw [sy] at hy
  let order := ComponentOrder.choose test (ComponentOrder.view A sys.pool kept x)
  have nd : rows.Nodup := order.perm.symm.nodup (ComponentOrder.clean _ _ _)
  have ax : x ∈ rows := order.perm.symm.subset (ComponentOrder.mem.mpr ⟨hx,.refl _⟩)
  have ay : y ∈ rows := order.perm.symm.subset (ComponentOrder.mem.mpr ⟨hy,conn⟩)
  have unique := index_ne nd ax ay diff
  let start := componentStart A sys.pool test kept (w.stateAt i) x
  change s.left.time (entry s.a.out u) = Classes.redRank h (false,start + rows.idxOf x) at cx
  change s.left.time (entry s.a.out v) = Classes.redRank h (false,start + rows.idxOf y) at cy
  constructor
  · intro earlier
    apply Nat.lt_of_not_ge
    intro rev
    have backwards := ref _ mv _ mu (by rw [cy,cx];simp [Classes.redRank];omega)
    omega
  · intro earlier
    exact ref _ mu _ mv (by rw [cx,cy];simp [Classes.redRank,earlier])

private theorem late_at {ts : List (Bool × Bool)} {a b : Balance.Port} {d : Bool}
    {t : Balance.Slot} {j : Nat} (hit : (Balance.late a b d ts)[j]? = some t) :
    t.early = false := by
  induction ts generalizing a j with
  | nil =>
    have m := List.mem_of_getElem? hit
    simp [Balance.late] at m
    rcases m with rfl|rfl <;> rfl
  | cons pair ts ih =>
    obtain ⟨p,q⟩ := pair
    cases j with
    | zero => obtain rfl := Option.some.inj hit; rfl
    | succ j =>
      cases j with
      | zero => obtain rfl := Option.some.inj hit; rfl
      | succ j => exact ih (a := ⟨a.win,!q⟩) (j := j) hit

private theorem slot_late (a b : Balance.Port) (trial : Balance.World)
    {t : Balance.Slot} {j : Nat} (hit : (Balance.trace a b trial)[2*j+1]? = some t)
    (late : j = 0 → trial.trial.early.isSome → False) :
    t.early = false := by
  unfold Balance.trace at hit
  cases h : trial.trial.early with
  | none =>
    rw [h] at hit
    exact late_at hit
  | some d =>
    have ne : j ≠ 0 := fun eq => late eq (by rw [h];rfl)
    rw [h,show 2*j+1 = (2*j-1)+1+1 by omega] at hit
    exact late_at (j := 2*j-1) (ts := trial.trial.inner) (a := a) (b := b) (d := trial.last) hit

private theorem stamp (f : Nat → Windows.Timing) {ts : List Balance.Slot}
    {t : Balance.Slot} {k : Nat} (hit : ts[k]? = some t) (j : Nat) :
    (Times.stamp f j ts)[k]? = some ((f (j+k)).visit t) := by
  induction ts generalizing k j with
  | nil => simp at hit
  | cons a ts ih =>
    cases k with
    | zero => obtain rfl := Option.some.inj hit; rfl
    | succ k =>
      rw [show j+(k+1) = j+1+k by omega]
      exact ih hit _

/-- The last singleton of an interval may use the balancing coin
instead of the policy's sign. Its clock still uses the policy's order. -/
theorem late_terminal_clock (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    let a := ComponentOrder.choose test (ComponentOrder.view A sys.pool kept x)
    let root := w.stateAt i (Timing.input sys.pool (a.rows.head?.getD x))
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      u ∈ (s.x fired).live → x ∈ u.map visitIndex → Terminal A kept x → Late A x →
      s.left.time (entry s.a.out u) = Classes.redRank h (false,root + a.rows.idxOf x) ∧
        a.rows.idxOf x < (clocks h).K ∧ x < xs.length := by
  intro plan w kept a root good roster live mx term late
  let p := sys.pool
  let r := sys.wire
  let ss := (sys.intervals.map (w.f.segment A)).map (localize A (extent h))
  let ax := extra p ++ axes p
  let ws := corrections r.guide r.distinct ss
  let state := Windows.strip ws (w.stateAt i)
  let dir := (facing r.ok).choose
  have read : arrows p state = kept := Domains.selected_view w good.mem
  have inside : x < (A).vs.length := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
    simpa [Dependencies.input,sites,ids] using
      (roster.input_sites vx vy good.contacts fired live z mz).2.1
  have lt := Nat.lt_of_lt_of_le inside r.inside
  obtain ⟨interval,mi,at_x⟩ := List.mem_flatMap.mp
    (sys.part.vertices.symm.subset (List.mem_range.mpr inside))
  have path := sys.part.paths interval mi
  let s := ComponentOrder.segment A h w.f interval
  let chosen := s.view p state
  let trace := Windows.world ax ws (s.path p) (w.stateAt i)
  have row : x ∈ s.sources chosen :=
    (ComponentOrder.sources_iff r path w.f).mpr ⟨at_x,by rwa [read]⟩
  obtain ⟨k,idx⟩ := List.mem_iff_getElem?.mp row
  have enough : 2*k+1 < (Balance.trace s.a s.b trace).length := by
    have le := (List.getElem?_eq_some_iff.mp idx).choose
    rw [Segment.sources,List.length_append,List.length_map,List.length_singleton] at le
    unfold trace
    rw [Domains.trace_size,← Domains.boundaries_view]
    change 2*k+1 < 2*(s.boundaries chosen).length+2
    omega
  let q := (Balance.trace s.a s.b trace)[2*k+1]
  have hit : (Balance.trace s.a s.b trace)[2*k+1]? = some q := List.getElem?_eq_getElem enough
  have lateBit := slot_late _ _ _ hit (by
    intro eq early
    have yes : (s.early chosen).isSome := by
      change ((s.early chosen).map _).isSome = true at early
      simpa using early
    have pure := ComponentOrder.early_pure path yes
    obtain ⟨l,m⟩ := Option.isSome_iff_exists.mp yes
    have first := (Option.filter_eq_some_iff.mp m).1
    have start : l.src = interval.start := by
      have e : front s.links s.last = interval.start := by
        rw [show s.links = interval.steps from w.f.links A interval]
        exact path.walk.first
      simp [Segment.links,first,front] at e
      exact e
    rw [Segment.sources,Segment.boundaries,m,eq] at idx
    have key : l.src = x := Option.some.inj idx
    exact pure ((key.symm.trans start) ▸ late))
  let j := 2*k+1
  let t := (s.assign p chosen j).visit q
  have assigned : (outlet (active xs ys sys.past) dir x,t) ∈
      (Domains.domain w (active xs ys sys.past) (residual ys xs) D dir i).zip
      (Domains.readings (eventsFor w) (w.stateAt i)) := by
    refine (Domains.mem_assignment w good.mem _ _ _ _).mpr ⟨interval,mi,?_⟩
    change (_,t) ∈ (Domains.flags (active xs ys sys.past) (residual ys xs) D dir kept s).zip
      (Domains.readings ((s.wiring r.guide r.distinct).entries ax ws) (w.stateAt i))
    rw [Times.timed_readings,← read]
    have name := flag_index (facing r.ok).choose_spec path w.f state idx
    have item := stamp (s.assign p chosen) hit 0
    rw [Nat.zero_add] at item
    exact List.mem_iff_getElem?.mpr ⟨j,List.getElem?_zip_eq_some.mpr ⟨name,item⟩⟩
  have pm : w.f.order = (instructions xs ys (Reassembly.readout xs ys) sys.past dir
      (ComponentOrder.policy A p test (Overlap.scene vx vy hh sys.past p)
        (Overlap.follow xs ys (Reassembly.readout xs ys) sys.past p sys.intervals dir))).order := rfl
  have position : (s.sources chosen)[j/2]? = some x := by
    rw [show j/2 = k by unfold j;omega]
    exact idx
  obtain ⟨key,shift⟩ := ComponentOrder.scheduled (v := state) (w := state)
    r sys.part mi pm rfl j position
  rw [ComponentOrder.head_key r sys.part mi at_x pm,ComponentOrder.lead,
    ComponentOrder.order,read] at key
  rw [ComponentOrder.order,read] at shift
  have present : x ∈ a.rows := a.perm.symm.subset (ComponentOrder.mem.mpr ⟨lt,.refl _⟩)
  refine ⟨?_,Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr present) ?_,lt⟩
  · rw [← outlet_time roster dir live mx,roster.left.ticks _ _ assigned]
    change Classes.redRank h (q.early,w.stateAt i (s.assign p chosen j).input +
      (s.assign p chosen j).shift) = _
    rw [lateBit,key,shift]
  · have bound := ComponentOrder.bound (x := x) (v := state) (test := test) r
    rw [ComponentOrder.order,read] at bound
    exact bound

/-- Membership of a surviving late row in the component of a cut.
This includes late singleton rows. Early singletons already precede
all the nontrivial rows by `early_before_all`. -/
def InComponent {n h : Nat} (B : Board) (p : Pool n h) (keep : List Nat)
    (x : Nat) (u : Word) : Prop :=
  ∃ z ∈ u.map visitIndex, Terminal B keep z ∧ Late B z ∧
    Connected (p.graph keep) z (last B keep x)

def ComponentBefore {n h : Nat} (B : Board) (p : Pool n h) (keep : List Nat)
    (live : List Word) (τ : Word → Nat) (x y : Nat) : Prop :=
  ∀ u ∈ live, InComponent B p keep x u →
    ∀ v ∈ live, InComponent B p keep y v → τ u < τ v

theorem in_component (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      u ∈ (s.x fired).live → 2 ≤ u.length → x ∈ u.map visitIndex →
      Connected (sys.pool.graph kept) (last A kept x) (last A kept y) →
        InComponent A sys.pool kept y u := by
  intro plan w kept good s live long mx connected
  obtain ⟨mz,sink,⟨_,_,e⟩,_⟩ := row_terminal vx vy labels ne hh hn sys test i good s live long mx
  exact ⟨_,mz,sink,.inr ⟨_,e.2.2⟩,connected⟩

theorem component_time (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    let start := componentStart A sys.pool test kept (w.stateAt i)
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      u ∈ (s.x fired).live → InComponent A sys.pool kept x u →
      ∃ k < (clocks h).K,
        s.left.time (entry s.a.out u) = Classes.redRank h (false,start x + k) := by
  intro plan w kept start good s live belongs
  obtain ⟨z,mz,sink,late,connected⟩ := belongs
  obtain ⟨eq,lt,hz⟩ := late_terminal_clock vx vy labels ne hh hn sys test i good s live mz sink late
  have sub : kept ⊆ available sys.pool := by
    unfold kept
    rw [← Thinning.selected w good.mem]
    exact (Wiring.selected_sub _ _).subset
  have stop := last_eq sys.wire.pos (sys.wire.ok.sub sub) sink
  have root : start z = start x := common_start test (by rwa [stop]) (by rwa [stop])
  refine ⟨_,lt,?_⟩
  rw [← root]
  unfold start componentStart
  rw [stop]
  exact eq

theorem window_before (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    let start := componentStart A sys.pool test kept (w.stateAt i)
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      Refined s.a.out (s.x fired).live s.left.time τ →
      start x + (clocks h).K ≤ start y →
      ComponentBefore A sys.pool kept (s.x fired).live τ x y := by
  intro plan w kept start good s ref before u mu left v mv right
  obtain ⟨a,la,ca⟩ := component_time vx vy labels ne hh hn sys test i good s mu left
  obtain ⟨b,_,cb⟩ := component_time vx vy labels ne hh hn sys test i good s mv right
  apply ref u mu v mv
  rw [ca,cb]
  simp [Classes.redRank]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left la (start x))
    (Nat.le_trans before (Nat.le_add_right (start y) b))

theorem ordered_windows (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      Refined s.a.out (s.x (w.fired i)).live s.left.time τ →
      x < (A).vs.length → y < (A).vs.length → x/h = y/h → xs.length+x ∉ w.fired i →
      ¬Connected (sys.pool.graph kept) (last A kept x) (last A kept y) →
      ComponentBefore A sys.pool kept (s.x (w.fired i)).live τ x y ∨
      ComponentBefore A sys.pool kept (s.x (w.fired i)).live τ y x := by
  intro plan w kept good s ref hx hy group alive diff
  rcases system_disjoint vx vy labels ne hh hn sys test i good hx hy group alive diff with l|r
  · exact .inl (window_before vx vy labels ne hh hn sys test i good s ref l)
  · exact .inr (window_before vx vy labels ne hh hn sys test i good s ref r)

/-- Two surviving visits in the same piece already supply the
bounds and the nonwithdrawal needed for separated windows. -/
theorem touching (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      Refined s.a.out (s.x (w.fired i)).live s.left.time τ →
      u ∈ (s.x (w.fired i)).live → x ∈ u.map visitIndex →
      v ∈ (s.x (w.fired i)).live → y ∈ v.map visitIndex → x/h = y/h →
      ¬Connected (sys.pool.graph kept) (last A kept x) (last A kept y) →
      ComponentBefore A sys.pool kept (s.x (w.fired i)).live τ x y ∨
      ComponentBefore A sys.pool kept (s.x (w.fired i)).live τ y x := by
  intro plan w kept good s ref mu mx mv my group diff
  have inside {row : Word} {k : Nat} (live : row ∈ (s.x (w.fired i)).live)
      (m : k ∈ row.map visitIndex) : k < (A).vs.length := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    simpa [Dependencies.input,sites,ids] using
      (s.input_sites vx vy good.contacts _ live z mz).2.1
  have alive : xs.length+x ∉ w.fired i := by
    obtain ⟨row,_,survives,eq⟩ := Thinning.live_iff.mp mu
    apply survives x
    rw [← eq,Thinning.orient] at mx
    split at mx
    · exact mx
    · have neg (j : Int) : visitIndex (-j) = visitIndex j := by simp [visitIndex]
      simpa [flip,List.map_reverse,Function.comp_def,neg] using mx
  exact ordered_windows vx vy labels ne hh hn sys test i good s ref
    (inside mu mx) (inside mv my) group alive diff

end BurntLimit.Rate.Input
