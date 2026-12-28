import rate.LocalTests

/-!
Input clocks are indexed by the terminal of a retained path. Locate
the outlet in the actual trace and read the chosen traversal there,
including the case where the row occupies the last pair of an interval.
-/
namespace BurntLimit.Rate.Input
open Assembly Wiring Timing Clocks Phases Incidences Dependencies FinalSteps
open scoped Classical

variable {b : Board} {keep : List Nat} {x y z h i j : Nat} {qs : List Link}

private theorem previous (path : StringOf b keep y z qs) (ok : Sound b keep h)
    (edge : Edge b keep x i z) :
    (y = z ∧ qs = []) ∨ qs.getLast?.map Link.blue = some i := by
  induction path with
  | point => exact .inl ⟨rfl,rfl⟩
  | @next a k t z qs e _ ih =>
    right
    rcases ih edge with ⟨rfl,rfl⟩|last
    · exact congrArg some (Dependencies.backward ok e edge).1
    cases qs with
    | nil => contradiction
    | cons => exact last

private theorem fixed_end {n : Nat} {p : Pool n h} {v : State}
    {u : Interval} (path : Whole b (available p) u) (ok : Sound b (available p) h)
    (f : Instructions) (prev : ∃ y, Next b (arrows p v) y u.finish) :
    let s := ComponentOrder.segment b h f u
    s.fixed (s.view p v) = some (s.sign (s.view p v) s.last) := by
  intro s
  obtain ⟨y,k,m,t,l⟩ := prev
  have e : Edge b (available p) y k u.finish := ⟨(selected_sub p v).mem m,t,l⟩
  have last : s.incoming = some k := by
    have eq : s.links = u.steps := f.links b u
    rw [Segment.incoming,eq]
    exact (previous path.walk ok e).resolve_left (fun h => path.root ⟨y,k,h.1.symm ▸ e⟩)
  have visible : k ∈ s.queries := by
    obtain ⟨a,ma,rfl⟩ := Option.map_eq_some_iff.mp last
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getLast? ma))
  rw [Segment.fixed,last]
  exact if_pos (List.mem_filter.mpr ⟨visible,decide_eq_true m⟩)

private theorem late_index (links : List Link) (a c : Balance.Port)
    (sign : Nat → Bool) (lastSign : Bool) (last : Nat)
    (src : x ∈ links.map Link.src ++ [last]) (forced : x = last → lastSign = sign x) :
    ∃ k q, (links.map Link.src ++ [last])[k]? = some x ∧
      (Balance.late a c lastSign (links.map (fun l => (sign l.src,l.dir))))[2*k+1]? =
        some ⟨false,sign x,q⟩ := by
  induction links generalizing a with
  | nil =>
    have eq := List.mem_singleton.mp src
    exact ⟨0,c,congrArg some eq.symm,by rw [forced eq];rfl⟩
  | cons l links ih =>
    rcases List.mem_cons.mp src with eq|m
    · exact ⟨0,⟨a.win,l.dir⟩,congrArg some eq.symm,by rw [eq];rfl⟩
    obtain ⟨k,q,idx,slot⟩ := ih ⟨a.win,!l.dir⟩ m
    refine ⟨k+1,q,idx,?_⟩
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    exact slot

private theorem late_position (s : Segment) (chosen : List Nat)
    (coin : Nat) (lastSign : Bool) (forced : x = s.last → lastSign = s.sign chosen x)
    (src : x ∈ (s.breaks chosen).map Link.src ++ [s.last]) :
    let t := s.trial chosen coin
    ∃ k q, (s.sources chosen)[k]? = some x ∧
      (Balance.trace s.a s.b ⟨t,lastSign⟩)[2*k+1]? =
        some ⟨false,s.sign chosen x,q⟩ := by
  intro t
  obtain ⟨k,q,idx,slot⟩ := late_index _ s.a s.b (s.sign chosen) lastSign _ src forced
  cases h : s.early chosen with
  | none =>
    refine ⟨k,q,?_,?_⟩
    · rw [Segment.sources,Segment.boundaries,h];exact idx
    simp only [Balance.trace,t,Segment.trial,h,Option.map_none]
    exact slot
  | some l =>
    refine ⟨k+1,q,?_,?_⟩
    · rw [Segment.sources,Segment.boundaries,h];exact idx
    simp only [Balance.trace,t,Segment.trial,h,Option.map_some]
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    exact slot

variable {xs ys : List Int} {past : List Phase} {disp : List Phase → Display}
    {d : Display} {right dir : Nat → Bool} {ps : List Piece} {p : Pool xs.length h}
    {us : List Interval} {u : Interval} {v : State}

theorem trace_position (r : Wiring.Local b p ps right)
    (path : Whole b (available p) u) (f : Instructions) (ax ws : List Wheel)
    (inside : x ∈ u.vertices)
    (term : Terminal b (arrows p (Windows.strip ws v)) x)
    (prev : ∃ y, Next b (arrows p (Windows.strip ws v)) y x) :
    let s := ComponentOrder.segment b h f u
    let chosen := s.view p (Windows.strip ws v)
    ∃ k q, (s.sources chosen)[k]? = some x ∧
      (Balance.trace s.a s.b (Windows.world ax ws (s.path p) v))[2*k+1]? =
        some ⟨false,s.sign chosen x,q⟩ := by
  intro s chosen
  let a := Windows.world ax ws (s.path p) v
  have forced (eq : x = s.last) : a.last = s.sign chosen x := by
    have force := fixed_end path r.ok f (p := p) (v := Windows.strip ws v) ((show x = u.finish from eq) ▸ prev)
    change s.fixed chosen = some (s.sign chosen s.last) at force
    change (s.fixed chosen).getD _ = _
    rw [force,eq];rfl
  have src : x ∈ s.sources chosen :=
    (ComponentOrder.sources_iff r path f).mpr ⟨inside,term⟩
  have late : x ∈ (s.breaks chosen).map Link.src ++ [s.last] := by
    rw [Segment.sources,Segment.boundaries,List.map_append,List.append_assoc] at src
    apply (List.mem_append.mp src).resolve_left
    intro m
    obtain ⟨l,ml,rfl⟩ := List.mem_map.mp m
    have e := (Option.filter_eq_some_iff.mp (Option.mem_toList.mp ml)).1
    change (if Head b u.start then none else u.steps.head?) = some l at e
    by_cases has : Head b u.start
    · simp [has] at e
    have head : u.steps.head? = some l := by simpa [has] using e
    have start : l.src = u.start := by
      have eq := path.walk.first
      simp only [front,head,Option.map_some,Option.getD_some] at eq
      exact eq
    obtain ⟨_,_,_,_,at_x⟩ := prev
    exact has ⟨_,start ▸ at_x⟩
  exact late_position s chosen ((Windows.strip ws v) (s.earlyCoin p)) a.last forced late

private theorem slot_name {slot : Slot} {r : Bool}
    (m : Dependencies.side xs ys past x r = some slot) :
    endpoint (active xs ys past) (x,r) = endpoint (residual ys xs) slot := by
  unfold Dependencies.side at m
  obtain ⟨e,he,eq⟩ := Option.bind_eq_some_iff.mp m
  rw [(lookup_sound eq).2]
  simp [endpoint,atCut,List.getD_eq_getElem?_getD,he]

private theorem at_source (face : Facing xs ys past d keep dir)
    (path : StringOf (Dependencies.input xs ys past d) keep y z qs)
    {l : Link} (m : l ∈ qs) :
    endpoint (residual ys xs) (tailSlot d l.blue) = outlet (active xs ys past) dir l.src := by
  induction path with
  | point => contradiction
  | next e _ ih =>
    rcases List.mem_cons.mp m with rfl|t
    · exact (slot_name (face.out _ _ _ e)).symm
    exact ih t

private theorem outlet_index (face : Facing xs ys past d keep dir)
    (path : StringOf (Dependencies.input xs ys past d) keep y z qs)
    {ls : List Link} (sub : ls ⊆ qs) (idx : (ls.map Link.src ++ [z])[j]? = some x) :
    (ls.flatMap (Domains.namePair (residual ys xs) d) ++
      [outlet (active xs ys past) dir z])[2*j]? = some (outlet (active xs ys past) dir x) := by
  induction ls generalizing j with
  | nil =>
    cases j with
    | zero => obtain rfl := Option.some.inj idx; rfl
    | succ => contradiction
  | cons l ls ih =>
    cases j with
    | zero =>
      have eq : l.src = x := Option.some.inj idx
      rw [← eq,← at_source face path (sub (.head _))]
      rfl
    | succ k =>
      rw [show 2*(k+1) = 2*k+1+1 by omega]
      exact ih (fun _ m => sub (.tail _ m)) idx

theorem flag_index (face : Facing xs ys past d (available p) dir)
    (path : Whole (Dependencies.input xs ys past d) (available p) u) (f : Instructions)
    (v : State) :
    let s := ComponentOrder.segment (Dependencies.input xs ys past d) h f u
    (s.sources (s.view p v))[j]? = some x →
      (Domains.flags (active xs ys past) (residual ys xs) d dir (arrows p v) s)[2*j+1]? =
        some (outlet (active xs ys past) dir x) := by
  intro s idx
  rw [Segment.sources,Domains.boundaries_view] at idx
  have sub : s.boundaries (arrows p v) ⊆ u.steps := by
    rw [Segment.boundaries_eq,show s.links = u.steps from f.links _ _]
    exact List.filter_sublist.subset
  exact outlet_index face path.walk sub idx

private theorem stamp_index (timing : Nat → Windows.Timing)
    {t : Balance.Slot} {ts : List Balance.Slot}
    (m : ts[j]? = some t) (k : Nat) :
    (Times.stamp timing k ts)[j]? = some ((timing (k+j)).visit t) := by
  induction ts generalizing j k with
  | nil => simp at m
  | cons a ts ih =>
    cases j with
    | zero => obtain rfl := Option.some.inj m; rfl
    | succ j =>
      rw [show k+(j+1) = k+1+j by omega]
      exact ih m _

variable {W : Nat} {test : ComponentOrder.Test} {scene : State → Venue h}
    {follow : State → Nat → Bool → List Nat}
local notation "board" => Dependencies.input xs ys past (disp past)
variable {r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right}
    {part : Partition (Dependencies.input xs ys past (disp past)) (available p) us}

theorem sender_roles (w : Work r part (clocks h) W) (mem : i ∈ p.trials w.trials)
    (face : Facing xs ys past (disp past) (available p) dir)
    (plan : w.f = instructions xs ys disp past dir (ComponentOrder.policy board p test scene follow))
    (term : Terminal board (p.kept w.trials i) x)
    (prev : ∃ y, Next board (p.kept w.trials i) y x) :
    let d := ComponentOrder.view board p (p.kept w.trials i) x
    let a := ComponentOrder.choose test d
    ∃ t : Visit, (outlet (active xs ys past) dir x,t) ∈
        (Domains.domain w (active xs ys past) (residual ys xs) (disp past) dir i).zip
          (Domains.readings (eventsFor w) (w.stateAt i)) ∧
      t.timed.slot.p = a.sign x ∧ t.timed.slot.early = false ∧
      t.input = Timing.input p (a.rows.head?.getD x) ∧ t.timed.shift = a.rows.idxOf x := by
  intro d a
  let ss := (us.map (w.f.segment board)).map (localize board (extent h))
  let ax := extra p ++ axes p
  let ws := corrections r.guide r.distinct ss
  let v := Windows.strip ws (w.stateAt i)
  have read : arrows p v = p.kept w.trials i := Domains.selected_view w mem
  have inside : x < (board).vs.length := by
    obtain ⟨_,_,_,_,_,g,_⟩ := prev
    exact (List.getElem?_eq_some_iff.mp g).choose
  obtain ⟨u,mu,m⟩ := List.mem_flatMap.mp (part.vertices.symm.subset (List.mem_range.mpr inside))
  let s := ComponentOrder.segment board h w.f u
  let chosen := s.view p v
  obtain ⟨k,q,idx,slot⟩ := trace_position (v := w.stateAt i) r (part.paths u mu) w.f ax ws m
    (show Terminal board (arrows p v) x by rwa [read])
    (show ∃ y, Next board (arrows p v) y x by rwa [read])
  let j := 2*k+1
  let t := (s.assign p chosen j).visit ⟨false,s.sign chosen x,q⟩
  have pm : w.f.order = (instructions xs ys disp past dir
      (ComponentOrder.policy board p test scene follow)).order := by rw [plan]
  have sign : s.sign chosen x = a.sign x := by
    have reg := ComponentOrder.at_interval r (part.paths u mu) w.f m
    have eq : s.sign = (ComponentOrder.policy board p test scene follow).sign := by
      change w.f.sign = _
      rw [plan]
      rfl
    have got := ComponentOrder.local_sign (v := v) r reg eq
    rw [read] at got
    exact got
  refine ⟨t,?_,sign,rfl,?_⟩
  · apply (Domains.mem_assignment w mem _ _ _ _).mpr
    refine ⟨u,mu,?_⟩
    change (_,t) ∈ (Domains.flags (active xs ys past) (residual ys xs) (disp past)
      dir (p.kept w.trials i) s).zip
      (Domains.readings ((s.wiring r.guide r.distinct).entries ax ws) (w.stateAt i))
    rw [Times.timed_readings,← read]
    refine List.mem_iff_getElem?.mpr ⟨j,?_⟩
    have name := flag_index face (part.paths u mu) w.f v idx
    have item := stamp_index (s.assign p chosen) slot 0
    rw [Nat.zero_add] at item
    exact List.getElem?_zip_eq_some.mpr ⟨name,item⟩
  · have row : (s.sources chosen)[j/2]? = some x := by
      rw [show j/2 = k by unfold j;omega]
      exact idx
    obtain ⟨key,shift⟩ := ComponentOrder.scheduled (v := v) (w := v)
      r part mu pm rfl j row
    rw [ComponentOrder.head_key r part mu m pm,ComponentOrder.lead,ComponentOrder.order,read] at key
    rw [ComponentOrder.order,read] at shift
    exact ⟨key,shift⟩

/-- The booked rank and direction hold for the color of the physical
outlet in every compatible signed roster of this trial. -/
theorem sender_ink (w : Work r part (clocks h) W) (mem : i ∈ p.trials w.trials)
    (plan : w.f = instructions xs ys disp past (facing r.ok).choose
      (ComponentOrder.policy board p test scene follow))
    (s : Schedule.Rows w i)
    (term : Terminal board (p.kept w.trials i) x)
    (prev : ∃ y, Next board (p.kept w.trials i) y x) :
    let a := ComponentOrder.choose test (ComponentOrder.view board p (p.kept w.trials i) x)
    let z := outlet (active xs ys past) (facing r.ok).choose x
    s.left.sign z = a.sign x ∧
      s.left.time z = Classes.redRank h (false,
        w.stateAt i (Timing.input p (a.rows.head?.getD x)) + a.rows.idxOf x) := by
  intro a z
  obtain ⟨t,m,sign,late,key,shift⟩ :=
    sender_roles w mem (facing r.ok).choose_spec plan term prev
  refine ⟨(s.left.roles z t m).trans sign, (s.left.ticks z t m).trans ?_⟩
  change Classes.redRank h (t.timed.slot.early,w.stateAt i t.input + t.timed.shift) = _
  rw [late,key,shift]

theorem system_sender (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test) (i : Nat) :
    let b := Dependencies.input xs ys sys.past (Reassembly.readout xs ys sys.past)
    let w := sys.work vx vy labels ne hh hn (sys.policy vx vy hh test)
    let kept := sys.pool.kept w.trials i
    let a := ComponentOrder.choose test (ComponentOrder.view b sys.pool kept x)
    let z := outlet (active xs ys sys.past) (facing sys.wire.ok).choose x
    i ∈ sys.pool.trials w.trials → ∀ s : Schedule.Rows w i, Terminal b kept x →
      (∃ y, Next b kept y x) → s.left.sign z = a.sign x ∧
        s.left.time z = Classes.redRank h (false,
          w.stateAt i (Timing.input sys.pool (a.rows.head?.getD x)) + a.rows.idxOf x) := by
  intro b w kept a z hit s term incoming
  exact sender_ink (test := test) (scene := Overlap.scene vx vy hh sys.past sys.pool)
    (follow := Overlap.follow xs ys (Reassembly.readout xs ys) sys.past
      sys.pool sys.intervals (facing sys.wire.ok).choose)
    w hit rfl s term incoming

end BurntLimit.Rate.Input
