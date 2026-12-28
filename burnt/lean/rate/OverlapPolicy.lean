import rate.ComponentOrder

/-!
Physical clock overlap tests. Odd posts index consecutive groups
of h red sites between periodic cuts. Even posts are target items
after contracting the retained blue cuts. Each target port occurs
at most once in each of two adjacency lists, giving degree four.
-/
namespace BurntLimit.Rate.Overlap
open Assembly Wiring Timing FinalSteps Clocks Phases Incidences
open Centers.Projection Batching Tally Ledger Splices Payment

variable {xs ys ds : Word} {h n i j x y : Nat} {ps : List Piece} {p : Pool n h}
    {d : Display} {past : List Phase} {dir : Nat → Bool} {us : List Interval}
    {es : Edges} {v : State} {e : Cut} {z : Int}

/-- The ordered list contains the two facing ports of each uncontracted
blue cut. Thus indices 1 and 2, 3 and 4, etc. refer to the same item. -/
def post (ds : Word) (z : Int) := 2*((ds.idxOf z + 1)/2)

def here (ds : Word) (k : Nat) (z : Int) := decide (z ∈ ds ∧ post ds z = k)

theorem capacity {ls : Word} (nd : ls.Nodup) (ds : Word) (k : Nat) :
    (ls.filter (here ds k)).length ≤ 2 := by
  let fs := ls.filter (here ds k)
  have hits (x) (m : x ∈ fs) : x ∈ ds ∧ post ds x = k :=
    of_decide_eq_true (List.mem_filter.mp m).2
  have inv : ((fs.map ds.idxOf).map (label ds)) = fs := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id)
      (fun x m => label_find (hits x m).1)).trans (List.map_id _)
  have unique : (fs.map ds.idxOf).Nodup := by
    have d : ((fs.map ds.idxOf).map (label ds)).Nodup := inv.symm ▸ nd.filter _
    exact d.of_map _ (fun a b ne eq => ne (by rw [eq]))
  have sub : fs.map ds.idxOf ⊆ [k-1,k] := by
    intro x m
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
    have := (hits y h).2
    unfold post at this
    simp
    omega
  have b := subset_length unique sub
  rw [List.length_map] at b
  exact b

private def layer (ds : Word) (es : Edges) (k : Nat) :=
  (((both es).filter (fun a => here ds k (-a.1))).filter
    (fun a => decide (a.2 ∈ ds))).map (fun a => post ds a.2)

private theorem few (nd : (es.flatMap ports).Nodup) (ds : Word) (k : Nat) :
    (layer ds es k).length ≤ 2 := by
  rw [← both_ports,labelsOf] at nd
  have b := capacity nd ds k
  rw [List.filter_map,List.length_map] at b
  rw [layer,List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) b

private theorem turn (m : e ∈ both es) : (-e.2,-e.1) ∈ both es := by
  obtain ⟨a,ma,t⟩ := List.mem_flatMap.mp m
  refine List.mem_flatMap.mpr ⟨a,ma,?_⟩
  simp [PhaseRows.both,bond] at t ⊢
  rcases t with rfl|rfl <;> simp

private theorem adjacent (m : e ∈ both es) (l : -e.1 ∈ ds) (r : e.2 ∈ ds) :
    post ds e.2 ∈ layer ds es (post ds (-e.1)) :=
  List.mem_map_of_mem (List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨m,decide_eq_true ⟨l,rfl⟩⟩,decide_eq_true r⟩)

private theorem back (m : x ∈ layer ds es y) : y ∈ layer ds es x := by
  obtain ⟨e,hit,rfl⟩ := List.mem_map.mp m
  obtain ⟨h,r⟩ := List.mem_filter.mp hit
  obtain ⟨m',u⟩ := List.mem_filter.mp h
  have t : -e.1 ∈ ds ∧ post ds (-e.1) = y := of_decide_eq_true u
  rw [← t.2]
  simpa using adjacent (turn m') (by simpa using of_decide_eq_true r) t.1

def redPost (h i : Nat) := 2*(i/h)+1

def assigned (ds : Word) (blue : Edges) (n h i : Nat) : List Nat :=
  if i < n then
    if i ∈ ids blue then
      ((endsAt blue i).filter (fun z => decide (z ∈ ds))).map (post ds)
    else []
  else [redPost h (i-n)]

def inverse (ds : Word) (blue : Edges) (n h x : Nat) :=
  if x % 2 = 1 then List.range' (n + h*(x/2)) h
  else ((blue.flatMap ports).filter (here ds x)).filterMap
    (fun z => (Incidences.lookup blue (ids blue) z).map Prod.fst)

theorem assigned_width (ds : Word) (blue : Edges) (n h i : Nat) :
    (assigned ds blue n h i).length ≤ 2 := by
  unfold assigned
  split
  · split
    · rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_refl 2)
    · simp
  · simp

theorem inverse_width (nd : (es.flatMap ports).Nodup) (hh : 4 ≤ h)
    (ds : Word) (n x : Nat) : (inverse ds es n h x).length ≤ 4*h := by
  unfold inverse
  split
  · rw [List.length_range']
    omega
  · exact Nat.le_trans (List.length_filterMap_le _ _)
      (Nat.le_trans (capacity nd ds x) (by omega))

theorem inverse_mem (nd : (es.flatMap ports).Nodup) (hh : 4 ≤ h)
    (m : x ∈ assigned ds es n h i) : i ∈ inverse ds es n h x := by
  unfold assigned at m
  split at m
  · split at m
    · rename_i hi
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      obtain ⟨mz,used⟩ := List.mem_filter.mp hz
      have slot : ∃ t : Slot, t.1 = i ∧ endpoint es t = z := by
        rcases List.mem_cons.mp mz with eq|u
        · exact ⟨(i,false),rfl,eq.symm⟩
        · exact ⟨(i,true),rfl,(List.mem_singleton.mp u).symm⟩
      obtain ⟨t,eq,rfl⟩ := slot
      have id : t.1 ∈ ids es := eq.symm ▸ hi
      have contains : endpoint es t ∈ es.flatMap ports := by
        rw [← ends_at_ids]
        exact List.mem_flatMap.mpr ⟨i,hi,mz⟩
      rw [inverse,if_neg (by unfold post; omega)]
      exact List.mem_filterMap.mpr ⟨_,List.mem_filter.mpr
        ⟨contains,decide_eq_true ⟨of_decide_eq_true used,rfl⟩⟩,
        by rw [Incidences.lookup_complete nd (List.Subset.refl _) id,Option.map_some,eq]⟩
    · contradiction
  · rename_i hi
    rw [List.mem_singleton.mp m,inverse,if_pos (by unfold redPost; omega)]
    apply List.mem_range'.mpr
    refine ⟨(i-n)%h,Nat.mod_lt _ (by omega),?_⟩
    have eq : redPost h (i-n) / 2 = (i-n)/h := by unfold redPost; omega
    rw [eq,Nat.one_mul,Nat.add_assoc,Nat.div_add_mod]
    omega

private theorem filtered {ls : Edges} (nd : (ls.flatMap ports).Nodup) (q : Cut → Bool) :
    ((ls.filter q).flatMap ports).Nodup := by
  have pm := (List.filter_append_perm q ls).symm.flatMap_right ports
  rw [List.flatMap_append] at pm
  exact (List.nodup_append.mp (pm.nodup nd)).1

def station (vx : Valid xs) (vy : Valid ys) (hh : 4 ≤ h)
    (past : List Phase) (keep : List Nat) : Venue h :=
  let blue := residual ys xs
  let ds := (unpicked xs ys keep).flatMap ports
  let test := fun e => decide (e ∈ installed xs ys past)
  let red := (residual xs ys).filter test
  have nd := (List.nodup_append.mp (unique_ports vy xs)).2.1
  have clean := filtered (List.nodup_append.mp (unique_ports vx ys)).2.1 test
  { neighbors := fun x => layer ds blue x ++ layer ds red x
    symmetric := fun _ _ m => List.mem_append.mpr ((List.mem_append.mp m).imp back back)
    degree := fun x => by
      rw [List.length_append]
      exact Nat.add_le_add (few nd ds x) (few clean ds x)
    posts := assigned ds blue xs.length h
    pair := assigned_width _ _ _ _
    visits := inverse ds blue xs.length h
    cover := fun _ _ => inverse_mem nd hh
    incident := inverse_width nd hh _ _ }

def scene (vx : Valid xs) (vy : Valid ys) (hh : 4 ≤ h)
    (past : List Phase) (p : Pool xs.length h) (v : State) : Venue h :=
  station vx vy hh past (arrows p v)

def labels (xs ys : Word) (keep : List Nat) := (unpicked xs ys keep).flatMap ports

theorem red_post (vx : Valid xs) (vy : Valid ys) (hh : 4 ≤ h) (p : List Phase)
    (keep : List Nat) (i : Nat) :
    redPost h i ∈ (station vx vy hh p keep).posts (xs.length+i) := by
  simp [station,assigned,Nat.not_lt_of_ge (Nat.le_add_right _ _)]

theorem blue_post (vx : Valid xs) (vy : Valid ys) (hh : 4 ≤ h) (p : List Phase)
    {keep : List Nat} (lt : i < xs.length) (m : i ∈ ids (residual ys xs))
    (end' : z ∈ endsAt (residual ys xs) i) (live : z ∈ labels xs ys keep) :
    post (labels xs ys keep) z ∈ (station vx vy hh p keep).posts i := by
  change _ ∈ assigned (labels xs ys keep) (residual ys xs) xs.length h i
  rw [assigned,if_pos lt,if_pos m]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨end',decide_eq_true live⟩)

theorem crosses (vx : Valid xs) (vy : Valid ys) (hh : 4 ≤ h) {keep : List Nat}
    (m : e ∈ residual ys xs ∨ e ∈ residual xs ys ∧ e ∈ installed xs ys past)
    (l : -e.1 ∈ labels xs ys keep) (r : e.2 ∈ labels xs ys keep) :
    post (labels xs ys keep) e.2 ∈
      (station vx vy hh past keep).neighbors (post (labels xs ys keep) (-e.1)) := by
  have adj {es : Edges} (m : e ∈ es) :
      post (labels xs ys keep) e.2 ∈ layer (labels xs ys keep) es
        (post (labels xs ys keep) (-e.1)) :=
    adjacent (List.mem_flatMap.mpr ⟨e,m,.head _⟩) l r
  rcases m with left|⟨u,v⟩
  · exact List.mem_append_left _ (adj left)
  · exact List.mem_append_right _ (adj (List.mem_filter.mpr ⟨u,decide_eq_true v⟩))

variable {disp : List Phase → Display}

/-- The window of a phase pair is fixed by its first cut. Each
available singleton on a chain inherits the inlet window. -/
noncomputable def window (xs ys : Word) (disp : List Phase → Display)
    (past : List Phase) (us : List Interval) (dir : Nat → Bool) (x : Nat) :=
  let inletName (u : Interval) :=
    (encode xs ys past (inlet (active xs ys past) dir u.start)).1
  let id := match us.find? (fun u => decide (x ∈ u.steps.map Link.blue)) with
    | none => x
    | some u => inletName u
  (phasePort disp past id).win

/-- The other port of the same contracted target item. Zero-based
odd positions face the following port. Even positions face the previous
one, except at the upper end of the word. -/
def mate (ds : Word) (z : Int) : Option Int :=
  let k := ds.idxOf z
  if k < ds.length then
    if k%2 = 1 then ds[k+1]?
    else if k = 0 then none else ds[k-1]?
  else none

theorem mate_post (nd : ds.Nodup) {w : Int} (m : mate ds z = some w) :
    z ∈ ds ∧ w ∈ ds ∧ post ds z = post ds w := by
  have eq {j : Nat} (u : ds[j]? = some w) : ds.idxOf w = j := by
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp u
    simpa [label,List.getD_eq_getElem?_getD,lt] using find_label nd lt
  unfold mate at m
  dsimp only at m
  split at m
  · rename_i hit
    refine ⟨List.idxOf_lt_length_iff.mp hit,?_⟩
    split at m
    · exact ⟨List.mem_of_getElem? m,by unfold post; rw [eq m]; omega⟩
    split at m
    · contradiction
    exact ⟨List.mem_of_getElem? m,by unfold post; rw [eq m]; omega⟩
  · contradiction

def partnerSlot (past : List Phase) (s : Slot) : Option Slot :=
  ((chosen past).find? (fun r => decide (s = r.a ∨ s = r.b))).map
    (fun r => if s = r.a then r.b else r.a)

abbrev earlier (a b : Nat × Nat) := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- The state at the beginning of a tick contains one edge per earlier
pair and the still unopened blue cuts. Exterior splits terminate a
continuation. -/
noncomputable def advance (xs ys : Word) (past : List Phase) (keep : List Nat)
    (clock : Nat → Nat × Nat) (start : Nat) (s : Slot) : Option (Nat × Slot) := do
  let blue := residual ys xs
  let z ← mate (labels xs ys keep) (endpoint blue s)
  let t ← Incidences.lookup blue (ids blue) z
  if t.1 ∈ IdealRows.exterior xs ys then none
  else
    let row := ownerBlue (chosen past) t.1
    if earlier (clock row) (clock start) then
      (partnerSlot past t).map (fun q => (row,q))
    else some (row,across t)

def trail (step : Slot → Option (Nat × Slot)) : Nat → Slot → List Nat
  | 0, _ => []
  | k+1, s => match step s with
    | none => []
    | some (r,t) => r :: trail step k t

noncomputable def follow (xs ys : Word) (disp : List Phase → Display)
    (past : List Phase) (p : Pool xs.length h) (us : List Interval) (dir : Nat → Bool)
    (v : State) (x : Nat) (d : Bool) :=
  let clock := fun i => (window xs ys disp past us dir i,v (Timing.target p i))
  trail (advance xs ys past (arrows p v) clock (ownerBlue (chosen past) x))
    (2*(h*h)) (x,d)

variable {W : Nat} {b : Dependencies.Board} {right : Nat → Bool}
    {r : Wiring.Local b p ps right} {part : Partition b (available p) us}
    {q : Parameters h} {book probe : Booking n h} {f : Nat → Bool → List Nat}

theorem shared_red (vx : Valid xs) (vy : Valid ys) (hh : 4 ≤ h)
    {keep : List Nat} (eq : i / h = j / h) :
    ∃ k, k ∈ (station vx vy hh past keep).posts (xs.length+i) ∧
      k ∈ (station vx vy hh past keep).posts (xs.length+j) := by
  refine ⟨redPost h i,red_post _ _ _ _ _ _,?_⟩
  rw [show redPost h i = redPost h j by rw [redPost,redPost,eq]]
  exact red_post _ _ _ _ _ _

theorem same_group (hh : 4 ≤ h) (le : i ≤ j)
    (openCuts : ∀ k, i ≤ k → k < j → ¬h ∣ k+1) : i/h = j/h := by
  have pos : 0 < h := by omega
  have lo : i/h ≤ j/h := Nat.div_le_div_right le
  apply Nat.le_antisymm lo
  apply Nat.le_of_not_gt
  intro lt
  have upper : (i/h+1)*h ≤ j := Nat.le_trans (Nat.mul_le_mul_right h lt) (Nat.div_mul_le_self j h)
  have lower : i < (i/h+1)*h := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (i/h)]
    have := Nat.mod_lt i pos
    have := Nat.div_add_mod i h
    omega
  exact openCuts ((i/h+1)*h-1) (by omega) (by omega)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ (i/h+1)*h)]; exact Nat.dvd_mul_left _ _)

/-- The overlap criterion is on the original jobs, so survivors at
nearby target items, or on one periodic red piece, have disjoint windows. -/
theorem disjoint (w : Work r part q W) (jobs : w.jobList i = book.jobs)
    (live : x ∉ w.fired i) (hx : x < 2*n) (hy : y < 2*n)
    (ne : (book.job (book.owner x)).key p ≠ (book.job (book.owner y)).key p)
    {u z : Nat} (l : u ∈ book.venue.posts x) (t : z ∈ book.venue.posts y)
    (near : z ∈ book.venue.region (reachLength h) u) :
    let a := (book.job (book.owner x)).key p
    let b := (book.job (book.owner y)).key p
    w.stateAt i a + q.K ≤ w.stateAt i b ∨ w.stateAt i b + q.K ≤ w.stateAt i a := by
  obtain ⟨mx,vx⟩ := book.covers _ hx
  obtain ⟨my,vy⟩ := book.covers _ hy
  rw [← jobs] at mx my
  apply disjoint_times p q.K (w.jobList i) _ _ z (book.footprint u x vx l near)
    (book.footprint z y vy t (book.venue.center _ _)) my ne
  exact Bool.eq_false_iff.mpr (fun bad => live
    ((w.mem_fired i x).mpr (.inl ⟨_,mx,bad,vx⟩)))

theorem unmarked (w : Work r part q W)
    (probes : w.probeList i = probe.probes f)
    (live : x ∉ w.fired i) (lt : x < n) :
    w.stateAt i (marker p x) ≠ 0 := by
  intro eq
  have m : probe.probe f x ∈ w.probeList i := by
    rw [probes]
    exact List.mem_map_of_mem (List.mem_range.mpr lt)
  apply live
  rw [w.mem_fired]
  refine .inr ⟨_,m,rfl,Test.mark (marker p x),.head _,?_⟩
  simp [Test.fires,marked,eq]

theorem short (w : Work r part q W)
    (probes : w.probeList i = probe.probes f)
    (lt : x < n) (key : probe.owner x < n)
    (live : probe.owner x ∉ w.fired i)
    (d : Bool) (small : ∀ y ∈ f x d, y < n)
    (twice : ∀ y, (f x d).count y ≤ 2)
    (clear : ∀ y ∈ f x d, y ∉ w.fired i) : (f x d).length < 2*(h*h) := by
  have m : probe.probe f (probe.owner x) ∈ w.probeList i := by
    rw [probes]
    exact List.mem_map_of_mem (List.mem_range.mpr key)
  have tr : f x d ∈ (probe.probe f (probe.owner x)).trails :=
    List.mem_flatMap.mpr ⟨x,probe.member.mpr ⟨by omega,rfl⟩,by cases d <;> simp⟩
  apply Nat.lt_of_not_ge
  intro long
  have fire := escape p _ _ tr small twice long (w.stateAt i) (fun y my =>
    unmarked w probes (clear y my) (small y my))
  exact live ((w.mem_fired i _).mpr (.inr ⟨_,m,rfl,fire⟩))

theorem strip_unchanged (p : Pool n h) (v : State) :
    arrows p (Windows.strip (marksFor p) v) = arrows p v ∧
    ∀ x, Windows.strip (marksFor p) v (Timing.target p x) = v (Timing.target p x) := by
  constructor
  · rw [arrows,arrows]
    congr 1
    apply Thinning.sample_low
    intro k lk
    apply if_neg
    rw [marksFor,axis_ids]
    intro m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    unfold marker tickBase at lk
    omega
  · intro x
    apply if_neg
    rw [marksFor,axis_ids]
    intro m
    obtain ⟨j,_,e⟩ := List.mem_map.mp m
    unfold marker Timing.target at e
    omega

section Physical

variable {p : Pool xs.length h} {bad : Nat → Bool}

theorem follows (disp : List Phase → Display) (past : List Phase) (p : Pool xs.length h)
    (us : List Interval) (dir : Nat → Bool) (v : State) :
    follow xs ys disp past p us dir (Windows.strip (marksFor p) v) =
      follow xs ys disp past p us dir v := by
  funext x d
  simp only [follow,(strip_unchanged p v).1,(strip_unchanged p v).2]

noncomputable def policy (vx : Valid xs) (vy : Valid ys) (hh : 4 ≤ h)
    (disp : List Phase → Display) (past : List Phase) (p : Pool xs.length h)
    (us : List Interval) (dir : Nat → Bool) (test : ComponentOrder.Test) : Policy h :=
  ComponentOrder.policy (Dependencies.input xs ys past (disp past)) p test
    (scene vx vy hh past p) (follow xs ys disp past p us dir)

/-- The jobs use the physical overlap graph at the selected set of
links. The probes follow the provisional state of that same trial,
with the realized target ticks, before any mark is consulted. -/
theorem compiled (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length) (enough : 24 ≤ W)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (r : Local (Dependencies.input xs ys past (disp past)) p ps right)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (test : ComponentOrder.Test) (i : Nat) :
    let dir := (facing r.ok).choose
    let plan := policy vx vy hh disp past p us dir test
    let w := compileClock vx vy labels ne hh hn enough pre r part plan
    i ∈ p.trials w.trials →
    ∃ jobs probes : Booking xs.length h,
      w.jobList i = jobs.jobs ∧
      jobs.venue = station vx vy hh past (p.kept w.trials i) ∧
      w.probeList i = probes.probes (follow xs ys disp past p us dir (w.stateAt i)) ∧
      (∀ j < xs.length, jobs.owner j = ownerBlue (chosen past) j ∧
        probes.owner j = ownerBlue (chosen past) j) := by
  intro dir plan w mem
  have size := labels.length_eq
  rw [List.length_map,List.length_map] at size
  have blue := physical_targets size.symm ne pre
  let bk := assignedBooking hh r blue us dir plan
  let a := Windows.strip w.wheels (w.stateAt i)
  let c := Windows.strip (marksFor p) (w.stateAt i)
  refine ⟨bk a,bk c,rfl,?_,?_,?_⟩
  · change station vx vy hh past (arrows p a) = _
    rw [Thinning.selected w mem]
  · rw [← follows disp past p us dir (w.stateAt i)]
    rfl
  · intro j lt
    simp only [bk,assignedBooking,book,owner,if_pos lt,and_self]

end Physical

end BurntLimit.Rate.Overlap
