import rate.EarlyRoles

/-!
Input windows on one periodic piece. The booked owner of a cut is
the first row in the order of its terminal's component. Distinct
components have distinct keys, so a surviving visit certifies the
separation of their entire windows.
-/
namespace BurntLimit.Rate.Input
open Assembly Wiring Timing Clocks Phases Incidences Dependencies Trimming FinalSteps

variable {xs ys : List Int} {n h i x y : Nat} {ps : List Piece} {past : List Phase}
    {disp : List Phase → Display} {right dir : Nat → Bool} {us : List Interval}
    {test : ComponentOrder.Test} {v : State}
    {b : Board} {keep : List Nat}

theorem last_inside (hp : 0 < h) (ok : Sound b keep h) (lt : x < b.vs.length) :
    last b keep x < b.vs.length := by
  obtain ⟨_,_,path⟩ := stops hp ok x
  have aux {a z m : Nat} (path : Route b keep a z m) (l : a < b.vs.length) :
      z < b.vs.length := by
    induction path with
    | done => exact l
    | step e _ ih =>
      obtain ⟨_,hit,_⟩ := e.2.2
      exact ih (List.getElem?_eq_some_iff.mp hit).choose
  exact aux path lt

private theorem different_keys {p : Pool n h} (hx : x < n) (hy : y < n)
    (diff : ¬ Connected (p.graph (arrows p v)) x y) :
    Timing.input p (ComponentOrder.lead b p test v x) ≠
      Timing.input p (ComponentOrder.lead b p test v y) := by
  intro same
  have l := (ComponentOrder.contains.mp
    (ComponentOrder.leading (b := b) (p := p) (test := test) (v := v) hx)).2
  have r := (ComponentOrder.contains.mp
    (ComponentOrder.leading (b := b) (p := p) (test := test) (v := v) hy)).2
  have eq : ComponentOrder.lead b p test v x = ComponentOrder.lead b p test v y := by
    unfold Timing.input at same
    omega
  rw [eq] at l
  exact diff (ComponentOrder.trans l (ComponentOrder.symm r))

variable {p : Pool xs.length h} {scene : State → Venue h} {follow : State → Nat → Bool → List Nat}
local notation "B" => Dependencies.input xs ys past (disp past)

theorem booking_key (r : Wiring.Local B p ps right)
    (part : Partition B (available p) us)
    (hh : 4 ≤ h) (blue : Targets xs.length past) (lt : x < (B).vs.length) :
    let plan := ComponentOrder.policy B p test scene follow
    let book := assignedBooking hh r blue us dir plan v
    (book.job (book.owner (xs.length + x))).key p =
      Timing.input p (ComponentOrder.lead B p test v (last B (arrows p v) x)) := by
  intro plan book
  have inner := last_inside r.pos (r.trimmed v) lt
  obtain ⟨u,mu,m⟩ := List.mem_flatMap.mp (part.vertices.symm.subset (List.mem_range.mpr inner))
  have eq := ComponentOrder.owner_eq (dir := dir) (test := test) (scene := scene)
    (follow := follow) (v := v) (z := x) r part hh blue mu m rfl
  change book.owner (xs.length + x) = _ at eq
  rw [eq]
  simp [Booking.job,Job.key,Nat.not_lt_of_ge (Nat.le_add_right _ _)]

noncomputable def componentStart {n : Nat} (b : Board) (p : Pool n h)
    (test : ComponentOrder.Test) (keep : List Nat) (state : State) (j : Nat) :=
  let z := last b keep j
  let a := ComponentOrder.choose test (ComponentOrder.view b p keep z)
  state (Timing.input p (a.rows.head?.getD z))

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

theorem system_disjoint_of (i : Nat) :
    let b := Dependencies.input xs ys sys.past (Reassembly.readout xs ys sys.past)
    let w := sys.work vx vy labels ne hh hn (sys.policy vx vy hh test)
    let kept := sys.pool.kept w.trials i
    let start := componentStart b sys.pool test kept (w.stateAt i)
    i ∈ sys.pool.trials w.trials →
    x < b.vs.length → y < b.vs.length → x/h = y/h → xs.length+x ∉ w.fired i →
    ¬ Connected (sys.pool.graph kept) (last b kept x) (last b kept y) →
    start x + (clocks h).K ≤ start y ∨ start y + (clocks h).K ≤ start x := by
  intro b w kept start mem hx hy same live diff
  let loc := Windows.strip w.wheels (w.stateAt i)
  have read : arrows sys.pool loc = kept := Thinning.selected w mem
  have length : ys.length = xs.length := by simpa using labels.symm.length_eq
  have blue := physical_targets length ne sys.pre
  let dir := (facing sys.wire.ok).choose
  let plan := sys.policy vx vy hh test
  let book := assignedBooking hh sys.wire blue sys.intervals dir plan loc
  have jobs : w.jobList i = book.jobs := rfl
  have key (j : Nat) (lt : j < b.vs.length) :
      (book.job (book.owner (xs.length+j))).key sys.pool =
        Timing.input sys.pool (ComponentOrder.lead b sys.pool test loc
          (last b (arrows sys.pool loc) j)) :=
    booking_key (dir := dir) (test := test) (scene := Overlap.scene vx vy hh sys.past sys.pool)
      (follow := Overlap.follow xs ys (Reassembly.readout xs ys) sys.past
        sys.pool sys.intervals dir) sys.wire sys.part hh blue lt
  have bound : b.vs.length ≤ xs.length := sys.wire.inside
  have distinct : (book.job (book.owner (xs.length+x))).key sys.pool ≠
      (book.job (book.owner (xs.length+y))).key sys.pool := by
    rw [key _ hx,key _ hy]
    exact different_keys
      (Nat.lt_of_lt_of_le (last_inside sys.wire.pos (sys.wire.trimmed loc) hx) bound)
      (Nat.lt_of_lt_of_le (last_inside sys.wire.pos (sys.wire.trimmed loc) hy) bound)
      (by rwa [read])
  obtain ⟨k,l,r⟩ := Overlap.shared_red (past := sys.past) (keep := arrows sys.pool loc)
    vx vy hh same
  have separate := Overlap.disjoint (book := book) w jobs live (by omega) (by omega)
    distinct l r (book.venue.center _ _)
  dsimp only at separate
  rw [key _ hx,key _ hy,ComponentOrder.lead,ComponentOrder.lead,
    ComponentOrder.order,ComponentOrder.order,read] at separate
  exact separate

theorem system_disjoint (i : Nat) (good : sys.Good vx vy labels ne hh hn
    (sys.policy vx vy hh test) i) :
    let b := Dependencies.input xs ys sys.past (Reassembly.readout xs ys sys.past)
    let w := sys.work vx vy labels ne hh hn (sys.policy vx vy hh test)
    let kept := sys.pool.kept w.trials i
    let start := componentStart b sys.pool test kept (w.stateAt i)
    x < b.vs.length → y < b.vs.length → x/h = y/h → xs.length+x ∉ w.fired i →
    ¬ Connected (sys.pool.graph kept) (last b kept x) (last b kept y) →
    start x + (clocks h).K ≤ start y ∨ start y + (clocks h).K ≤ start x :=
  system_disjoint_of vx vy labels ne hh hn sys test i good.mem

theorem unsplit_group {bad : Nat → Bool} (hh : 4 ≤ h)
    (ok : Admissible xs ys disp h past bad ps keep)
    (hx : x < (B).vs.length) (hy : y < (B).vs.length)
    (openCuts : ∀ z, min x y ≤ z → z < max x y →
      z ∉ IdealRows.changes xs ys past (disp past) h) : x/h = y/h := by
  have eq : min x y / h = max x y / h := by
    apply Overlap.same_group hh (by omega)
    intro z l t periodic
    have idx : z ∈ ids (active xs ys past) := by
      have inside : z < (B).vs.length := by omega
      simpa [ids,Dependencies.input,sites] using inside
    exact openCuts z l t ((IdealRows.changes_iff ok).mpr ⟨idx,.inl periodic⟩)
  rcases Nat.le_total x y with le|le
  · simpa [Nat.min_eq_left le,Nat.max_eq_right le] using eq
  · simpa [Nat.min_eq_right le,Nat.max_eq_left le] using eq.symm

/-- On an unsplit interval the periodic group equality is automatic. -/
theorem interval_disjoint (i : Nat) (good : sys.Good vx vy labels ne hh hn
    (sys.policy vx vy hh test) i) :
    let d := Reassembly.readout xs ys sys.past
    let b := Dependencies.input xs ys sys.past d
    let w := sys.work vx vy labels ne hh hn (sys.policy vx vy hh test)
    let kept := sys.pool.kept w.trials i
    let start := componentStart b sys.pool test kept (w.stateAt i)
    x < b.vs.length → y < b.vs.length →
    (∀ z, min x y ≤ z → z < max x y → z ∉ IdealRows.changes xs ys sys.past d h) →
    xs.length+x ∉ w.fired i →
    ¬ Connected (sys.pool.graph kept) (last b kept x) (last b kept y) →
    start x + (clocks h).K ≤ start y ∨ start y + (clocks h).K ≤ start x := by
  intro d b w kept start hx hy openCuts
  exact system_disjoint vx vy labels ne hh hn sys test i good hx hy
    (unsplit_group hh good.contacts hx hy openCuts)

end BurntLimit.Rate.Input
