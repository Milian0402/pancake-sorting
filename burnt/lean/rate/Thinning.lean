import rate.Clockwork
import rate.Joining

/-!
Thin the two physical rosters using the very visit numbers charged
at the clock trial. Blue probes can cancel a second visit. On the red
side entire jobs fire together, so even long rows need no extra tags.
-/
namespace BurntLimit.Rate
namespace Thinning
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment
open Phases Incidences Assembly FinalSteps Wiring Timing Clocks

variable {free goal : Edges} {n h offset : Nat} {fired : List Nat}
  {a : Roster free goal h} {row : Word} {dir : Word → Bool}

def hit (offset : Nat) (fired : List Nat) (row : Word) : Bool :=
  row.any (fun x => decide (offset + visitIndex x ∈ fired))

def orient (dir : Word → Bool) (row : Word) : Word :=
  if dir row then row else flip row

def trim (a : Roster free goal h) (offset : Nat) (fired : List Nat)
    (dir : Word → Bool) : Trim a where
  live := (a.rows.filter (fun row => !hit offset fired row)).map (orient dir)
  gone := a.rows.filter (hit offset fired)
  cover := by
    have same : blockKey ∘ orient dir = blockKey := by
      funext x
      simp only [Function.comp_apply,orient]
      split
      · rfl
      · exact blockKey_flip x
    rw [List.map_append,List.map_map,same,← List.map_append]
    exact (List.perm_append_comm.trans (List.filter_append_perm _ _)).map _

theorem hit_iff :
    hit offset fired row = true ↔ ∃ j ∈ row.map visitIndex, offset+j ∈ fired := by
  simp [hit,List.any_eq_true]
  constructor
  · rintro ⟨x,m,e⟩
    exact ⟨_,⟨x,m,rfl⟩,e⟩
  · rintro ⟨_,⟨x,m,rfl⟩,e⟩
    exact ⟨x,m,e⟩

theorem gone_iff :
    row ∈ (trim a offset fired dir).gone ↔ row ∈ a.rows ∧
      ∃ j ∈ row.map visitIndex, offset+j ∈ fired := by
  rw [trim,List.mem_filter,hit_iff]

theorem live_iff :
    row ∈ (trim a offset fired dir).live ↔
      ∃ s ∈ a.rows, (∀ j ∈ s.map visitIndex, offset+j ∉ fired) ∧ orient dir s = row := by
  simp [trim,List.mem_filter,← Bool.not_eq_true,hit_iff,and_assoc]

private def Pays (offset : Nat) (fired is : List Nat) (f : Nat → Nat) : Prop :=
  (∀ j ∈ is, f j ∈ fired ∧ ∃ k ∈ is, f j = offset + k) ∧
  ∀ j, (is.map f).count j ≤ 2

private theorem pay_row {is : List Nat} (nd : is.Nodup)
    (bad : ∃ k ∈ is, offset+k ∈ fired)
    (size : is.length ≤ 2 ∨ ∀ j ∈ is, offset+j ∈ fired) :
    ∃ f, Pays offset fired is f := by
  rcases size with small|all
  · obtain ⟨k,m,e⟩ := bad
    exact ⟨fun _ => offset+k,fun _ _ => ⟨e,k,m,rfl⟩,fun _ =>
      Nat.le_trans List.count_le_length (by simpa using small)⟩
  · have one : (is.map (offset+·)).Nodup :=
      List.Pairwise.map _ (fun i j ne e => ne (Nat.add_left_cancel e)) nd
    exact ⟨(offset+·),fun j m => ⟨all j m,j,m,rfl⟩,
      fun j => Nat.le_trans (List.nodup_iff_count.mp one j) (by decide)⟩

private theorem pay_more {is js : List Nat} {f g : Nat → Nat}
    (nd : (is ++ js).Nodup)
    (left : Pays offset fired is f) (right : Pays offset fired js g) :
    ∃ u, Pays offset fired (is ++ js) u := by
  have dis := (List.nodup_append.mp nd).2.2
  let u := fun j => if j ∈ is then f j else g j
  have fe : ∀ j ∈ is, u j = f j := fun j m => if_pos m
  have ge : ∀ j ∈ js, u j = g j := fun j m => if_neg (fun p => dis j p j m rfl)
  refine ⟨u,?_,?_⟩
  · intro j m
    rcases List.mem_append.mp m with l|r
    · rw [fe _ l]
      obtain ⟨e,k,q,t⟩ := left.1 _ l
      exact ⟨e,k,List.mem_append_left _ q,t⟩
    · rw [ge _ r]
      obtain ⟨e,k,q,t⟩ := right.1 _ r
      exact ⟨e,k,List.mem_append_right _ q,t⟩
  · intro j
    rw [List.map_append,List.map_congr_left fe,List.map_congr_left ge,List.count_append]
    by_cases m : j ∈ is.map f
    · have h : j ∉ js.map g := by
        intro p
        obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
        obtain ⟨y,my,e⟩ := List.mem_map.mp p
        obtain ⟨k,hk,hf⟩ := (left.1 x mx).2
        obtain ⟨l,hl,hg⟩ := (right.1 y my).2
        exact dis k hk l hl (by omega)
      rw [List.count_eq_zero.mpr h,Nat.add_zero]
      exact left.2 _
    · rw [List.count_eq_zero.mpr m,Nat.zero_add]
      exact right.2 _

private theorem pay_rows {rows : Chain} (nd : (rows.flatten.map visitIndex).Nodup)
    (bad : ∀ s ∈ rows, ∃ k ∈ s.map visitIndex, offset + k ∈ fired)
    (size : ∀ s ∈ rows, s.length ≤ 2 ∨ ∀ j ∈ s.map visitIndex, offset+j ∈ fired) :
    ∃ f, Pays offset fired (rows.flatten.map visitIndex) f := by
  induction rows with
  | nil => exact ⟨id,by simp [Pays]⟩
  | cons s ss ih =>
    rw [List.flatten_cons,List.map_append] at nd ⊢
    obtain ⟨l,r,_⟩ := List.nodup_append.mp nd
    obtain ⟨f,left⟩ := pay_row l (bad s (by simp)) (by simpa using size s (by simp))
    obtain ⟨g,right⟩ := ih r (fun x m => bad x (by simp [m])) (fun x m => size x (by simp [m]))
    exact pay_more nd left right

/-- An arbitrary trial and either choice of direction per survivor. -/
noncomputable def owners (dir : Word → Bool)
    (nd : (a.rows.flatten.map visitIndex).Nodup)
    (size : ∀ s ∈ a.rows, s.length ≤ 2 ∨
      ∀ j ∈ s.map visitIndex, offset+j ∈ fired →
      ∀ k ∈ s.map visitIndex, offset+k ∈ fired) :
    Owners (trim a offset fired dir) fired := by
  let t := trim a offset fired dir
  have good : (t.gone.flatten.map visitIndex).Nodup := by
    have e := (List.filter_append_perm (hit offset fired) a.rows).symm.flatten.map visitIndex
    rw [List.flatten_append,List.map_append] at e
    exact (List.nodup_append.mp (e.nodup nd)).1
  have pay := pay_rows good (fun s m => (gone_iff.mp m).2) (by
    intro s m
    obtain ⟨u,j,v,w⟩ := gone_iff.mp m
    exact (size s u).imp_right (fun fires => fires j v w))
  exact ⟨pay.choose,fun j m => (pay.choose_spec.1 j m).1,pay.choose_spec.2⟩

/-- The two ports of each installed bond belong to the same job. -/
def Same (src installed : Edges) (job : Nat → Nat) : Prop :=
  ∀ e ∈ installed, ∃ z, ∀ s ∈ names (ids src),
    endpoint src s ∈ ports e → job s.1 = z

private theorem slot {x : Int} (nz : x ≠ 0) :
    ∃ r, x = PhaseRows.name (visitIndex x,r) := by
  cases x with
  | ofNat i =>
    cases i with
    | zero => contradiction
    | succ i => exact ⟨false,rfl⟩
  | negSucc i => exact ⟨true,rfl⟩

private theorem adjacent {src : Edges} {job : Nat → Nat}
    (same : Same src goal job) {x y : Int} (nx : x ≠ 0) (ny : y ≠ 0)
    (mx : visitIndex x ∈ ids src) (my : visitIndex y ∈ ids src)
    (bonded : (PhaseRows.out src x,-PhaseRows.out src (-y)) ∈ both goal) :
    job (visitIndex x) = job (visitIndex y) := by
  obtain ⟨r,er⟩ := slot nx
  obtain ⟨s,es⟩ := slot (show -y ≠ 0 from by omega)
  rw [show visitIndex (-y) = visitIndex y from by simp [visitIndex]] at es
  obtain ⟨e,m,q⟩ := List.mem_flatMap.mp bonded
  obtain ⟨z,ok⟩ := same e m
  rw [show PhaseRows.out src x = -endpoint src (visitIndex x,r) from
    congrArg (PhaseRows.out src) er |>.trans (PhaseRows.output _ _),
    es,PhaseRows.output,Int.neg_neg] at q
  have hp := ok (visitIndex x,r) (mem_names.mpr mx)
  have hq := ok (visitIndex y,s) (mem_names.mpr my)
  simp only [PhaseRows.both,bond,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at q
  rcases q with ⟨l,g⟩|⟨l,g⟩
  · have eq : endpoint src (visitIndex x,r) = -e.1 := by omega
    exact (hp (by simp [ports,eq])).trans (hq (by simp [ports,g])).symm
  · have eq : endpoint src (visitIndex x,r) = e.2 := by omega
    exact (hp (by simp [ports,eq])).trans (hq (by simp [ports,g])).symm

private theorem throughout {src : Edges} {job : Nat → Nat}
    (same : Same src goal job)
    (nz : 0 ∉ row) (inside : row.map visitIndex ⊆ ids src)
    (joined : internal (PhaseRows.out src) row ⊆ both goal) :
    ∃ z, ∀ j ∈ row.map visitIndex, job j = z := by
  induction row with
  | nil => exact ⟨0,by simp⟩
  | cons x tail ih =>
    cases tail with
    | nil => exact ⟨job (visitIndex x),by simp⟩
    | cons y ys =>
      have next : (PhaseRows.out src x,-PhaseRows.out src (-y)) ∈ both goal := by
        apply joined
        simp [internal,joins,bond]
      have rest : internal (PhaseRows.out src) (y::ys) ⊆ both goal := by
        intro z mz
        apply joined
        rw [internal,joins]
        exact List.mem_append_right _ mz
      obtain ⟨k,all⟩ := ih (fun m => nz (.tail _ m))
        (fun _ m => inside (.tail _ m)) rest
      have e := adjacent same (by intro eq; apply nz; simp [eq])
        (by intro eq; apply nz; simp [eq])
        (inside (List.mem_map_of_mem (.head _)))
        (inside (List.mem_map_of_mem (.tail _ (.head _)))) next
      refine ⟨k,?_⟩
      intro j m
      rcases List.mem_cons.mp m with rfl|m
      · exact e.trans (all _ (.head _))
      · exact all j m

theorem row_sublist {rows : Chain} (m : row ∈ rows) : row.Sublist rows.flatten := by
  induction rows with
  | nil => contradiction
  | cons s ss ih =>
    rw [List.flatten_cons]
    rcases List.mem_cons.mp m with rfl|m
    · exact List.sublist_append_left _ _
    · exact (ih m).trans (List.sublist_append_right _ _)

theorem constant {src : Edges} {job : Nat → Nat}
    (same : Same src goal job)
    (valid : Valid a.rows.flatten) (out : a.out = PhaseRows.out src)
    (inside : a.rows.flatten.map visitIndex ⊆ ids src)
    (m : row ∈ a.rows) : ∃ z, ∀ j ∈ row.map visitIndex, job j = z := by
  have sub := row_sublist m
  refine throughout same (fun p => valid.2 (sub.subset p))
    (List.Subset.trans (sub.map visitIndex).subset inside) ?_
  intro e me
  rw [← out] at me
  exact a.installed.mem_iff.mp (List.mem_flatMap.mpr ⟨_,m,me⟩)

variable {xs ys : Word} {past : List Phase} {disp : List Phase → Display}
    {rest : List Nat} {ps : List Piece} {right : Nat → Bool} {us : List Interval}
    {bad : Nat → Bool} {W : Nat}

theorem distinct {rows : Chain} {src : Edges}
    (inventory : (rest ++ rows.flatten.map visitIndex).Perm (ids src)) :
    (rows.flatten.map visitIndex).Nodup :=
  (List.nodup_append.mp (inventory.symm.nodup List.nodup_range)).2.1

theorem included {rows : Chain} {src : Edges}
    (inventory : (rest ++ rows.flatten.map visitIndex).Perm (ids src)) :
    rows.flatten.map visitIndex ⊆ ids src :=
  fun _ m => inventory.subset (List.mem_append_right _ m)

theorem target_same (vy : Valid ys)
    (trace : Trace disp (requests xs ys) (Incidences.size xs ys) h past) :
    Same (residual ys xs) (Incidences.installed xs ys past) (ownerBlue (chosen past)) := by
  obtain ⟨once,live⟩ := trace.fresh (on_live xs ys)
  rw [← spent_eq] at once live
  have nd := (List.nodup_append.mp (unique_ports vy xs)).2.1
  intro e m
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
  have ok : ∀ i ∈ cuts r, i ∈ ids (residual ys xs) :=
    fun i mi => (List.mem_filter.mp (live (List.mem_flatMap.mpr ⟨r,mr,mi⟩))).1
  obtain ⟨l,g,_⟩ := blue_pair once mr
  refine ⟨r.a.1,?_⟩
  intro s ms hit
  simp only [ports,contact,Int.neg_neg,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with p|p
  · rw [endpoint_inj nd ms (mem_names.mpr (ok _ (.head _))) p]
    exact l
  · rw [endpoint_inj nd ms (mem_names.mpr (ok _ (.tail _ (.head _)))) p]
    exact g

theorem target_short {b : Roster free (Incidences.installed xs ys past) h}
    (vy : Valid ys) (trace : Trace disp (requests xs ys) (Incidences.size xs ys) h past)
    (valid : Valid b.rows.flatten) (out : b.out = PhaseRows.out (residual ys xs))
    (inventory : (rest ++ b.rows.flatten.map visitIndex).Perm (ids (residual ys xs)))
    (m : row ∈ b.rows) : row.length ≤ 2 := by
  have once := (trace.fresh (on_live xs ys)).1
  rw [← spent_eq] at once
  obtain ⟨z,ok⟩ := constant (target_same vy trace) valid out (included inventory) m
  have nd := (row_sublist m).map visitIndex |>.nodup (distinct inventory)
  have short : row.map visitIndex ⊆ [z,partner (chosen past) z] := by
    intro x mx
    have e := ok x mx
    rcases blue_member once x with l|⟨g,_⟩
    · rw [← e,l]
      exact .head _
    · rw [← e,g]
      exact .tail _ (.head _)
  simpa using subset_length nd short

/-- A lone fired probe can pay for either one or two removed visits. -/
noncomputable def targetOwners {b : Roster free (Incidences.installed xs ys past) h}
    (vy : Valid ys) (trace : Trace disp (requests xs ys) (Incidences.size xs ys) h past)
    (valid : Valid b.rows.flatten) (out : b.out = PhaseRows.out (residual ys xs))
    (inventory : (rest ++ b.rows.flatten.map visitIndex).Perm (ids (residual ys xs)))
    (fired : List Nat) (dir : Word → Bool) :
    Owners (trim b 0 fired dir) fired :=
  owners dir (distinct inventory)
    (fun _ m => .inl (target_short vy trace valid out inventory m))

section Paths
open Dependencies
variable {board : Board} {kept : List Nat} {x y i : Nat}

private theorem terminal (ok : Sound board kept h) (hp : 0 < h)
    (e : Edge board kept x i y) : last board kept x = last board kept y := by
  have end_of_path {a b k : Nat} (path : Route board kept a b k)
      (stop : Terminal board kept b) : last board kept a = b := by
    obtain ⟨end',m,q⟩ := stops hp ok a
    generalize last board kept a = c at end' q ⊢
    induction path generalizing m with
    | done =>
      cases q with
      | done => rfl
      | step l _ => exact False.elim (stop ⟨_,_,l⟩)
    | step l _ ih =>
      cases q with
      | done => exact False.elim (end' ⟨_,_,l⟩)
      | step r v =>
        cases (forward ok l r).2
        exact ih stop _ v
  obtain ⟨stop,_,path⟩ := stops hp ok y
  exact end_of_path (.step e path) stop

private theorem slot_inside {d : Display} {s : Slot} {r : Bool}
    (m : At (Dependencies.input xs ys past d) x s) :
    (x,r) ∈ names (ids (active xs ys past)) := by
  obtain ⟨_,he,_⟩ := m
  have lt := (List.getElem?_eq_some_iff.mp he).choose
  exact mem_names.mpr (List.mem_range.mpr (by simpa [Dependencies.input,sites] using lt))

theorem input_same {p : Pool n h} {d : Display}
    (nd : ((active xs ys past).flatMap ports).Nodup)
    (r : Local (Dependencies.input xs ys past d) p ps right)
    (sub : kept ⊆ available p) :
    Same (active xs ys past) (picked xs ys kept)
      (last (Dependencies.input xs ys past d) kept) := by
  intro e m
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,y,bonded⟩ := r.present j (sub mj)
  obtain ⟨f,face⟩ := facing r.ok
  have term := terminal (r.ok.sub sub) r.pos
    (show Edge (Dependencies.input xs ys past d) kept x j y from ⟨mj,bonded.2⟩)
  refine ⟨last (Dependencies.input xs ys past d) kept y,?_⟩
  intro s ms hit
  have ends := (edgePorts face bonded).mem_iff.mpr hit
  rcases List.mem_cons.mp ends with eq | eq
  · rw [endpoint_inj nd ms (slot_inside bonded.2.1) eq]
    exact term
  · rw [endpoint_inj nd ms (slot_inside bonded.2.2) (List.mem_singleton.mp eq)]

end Paths

section Trials
variable {p : Pool n h} {board : Dependencies.Board} {i : Nat}
    {r : Local board p ps right} {q : Parameters h} {part : Partition board (available p) us}

theorem sample_low {v w : State}
    (agree : ∀ i < Timing.offset p, v i = w i) : sample p v = sample p w := by
  have picks (xs : List (List Nat)) (j : Nat) (room : j + xs.length ≤ Timing.offset p) :
      decodePicks p.blocked xs j v = decodePicks p.blocked xs j w := by
    induction xs generalizing j with
    | nil => rfl
    | cons a xs ih =>
      rw [List.length_cons] at room
      rw [decodePicks,decodePicks,ih _ (by omega),agree j (by omega)]
  have marks : decodeMarks (List.range p.N) v = decodeMarks (List.range p.N) w := by
    funext j
    by_cases m : j ∈ List.range p.N
    · have lt := List.mem_range.mp m
      rw [decodeMarks,decodeMarks,agree j (by unfold Timing.offset; omega)]
    · simp [decodeMarks,m]
  rw [sample,sample,marks,picks _ p.N (Nat.le_refl _)]

theorem high (w : Work r part q W) {k : Nat} (m : k ∈ w.wheels.map Prod.fst) :
    Timing.offset p ≤ k := by
  let ss := (us.map (w.f.segment board)).map (localize board q.R)
  have := (catalog p ss w.prior w.jobs).high q.ticks _ m
  unfold tickBase at this
  omega

theorem choice (w : Work r part q W) (mem : i ∈ p.trials w.trials) :
    p.choice w.trials i = sample p (w.stateAt i) := by
  let ss := (us.map (w.f.segment board)).map (localize board q.R)
  let more := w.wheels ++ (corrections r.guide r.distinct ss ++ extra p)
  have low : ∀ k ∈ more.map Prod.fst, p.N + p.pieces.length ≤ k := by
    intro k hit
    change Timing.offset p ≤ k
    unfold more at hit
    rw [List.map_append,List.map_append] at hit
    rcases List.mem_append.mp hit with t | q
    · exact high w t
    rcases List.mem_append.mp q with t | q
    · obtain ⟨_,_,rfl⟩ := correction_key r.guide r.distinct ss k t
      omega
    · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp q
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mz
      exact Nat.le_add_right _ _
  have eq := sample_choice p r.pos more low i mem
  unfold more at eq
  rw [List.append_assoc] at eq
  exact eq

/-- Job owners are computed before the tick coordinates are revealed.
Their dependency paths use precisely the retained physical cuts. -/
theorem selected (w : Work r part q W) (mem : i ∈ p.trials w.trials) :
    arrows p (Windows.strip w.wheels (w.stateAt i)) = p.kept w.trials i := by
  rw [Pool.kept,choice w mem,arrows]
  congr 1
  apply sample_low
  intro j hj
  exact if_neg (fun m => Nat.not_le_of_lt hj (high w m))

theorem shared_job (w : Work r part q W) (b : Booking n h)
    (jobs : w.jobList i = b.jobs)
    (probes : ∀ z ∈ w.probeList i, z.row < n)
    {x y : Nat} (same : b.owner (n+x) = b.owner (n+y))
    (lim : y < n) (hit : n+x ∈ w.fired i) : n+y ∈ w.fired i := by
  rw [w.mem_fired] at hit ⊢
  rcases hit with ⟨j,mj,bad,visit⟩|⟨z,mz,eq,_⟩
  · refine .inl ⟨j,mj,bad,?_⟩
    rw [jobs] at mj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mj
    exact b.member.mpr ⟨by omega,same.symm.trans (b.member.mp visit).2⟩
  · have := probes _ mz
    omega

end Trials

/-- Every input row is contained in one booked job. The visit numbers are
shifted by the length of the physical input to avoid target probes. -/
noncomputable def inputOwners {p : Pool xs.length h} {i : Nat}
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length) (enough : 24 ≤ W)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (r : Local (Dependencies.input xs ys past (disp past)) p ps right)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (plan : Policy h)
    (mem : i ∈ p.trials (compileClock vx vy labels ne hh hn enough pre r part plan).trials)
    {a : Roster free (picked xs ys (p.kept
      (compileClock vx vy labels ne hh hn enough pre r part plan).trials i)) h}
    (valid : Valid a.rows.flatten) (out : a.out = PhaseRows.out (active xs ys past))
    (inventory : (rest ++ a.rows.flatten.map visitIndex).Perm (ids (active xs ys past)))
    (dir : Word → Bool) :
    let w := compileClock vx vy labels ne hh hn enough pre r part plan
    Owners (trim a xs.length (w.fired i) dir) (w.fired i) := by
  intro w
  have ports := active_ports vx vy (pre.trimmed w.trials i mem)
  have eq := selected w mem
  have sub := (selected_sub p (Windows.strip w.wheels (w.stateAt i))).subset
  rw [eq] at sub
  have same := input_same ports r sub
  have size := labels.length_eq
  rw [List.length_map,List.length_map] at size
  have blue := physical_targets size.symm ne pre
  let loop := assignedBooking hh r blue us (facing r.ok).choose plan
  let v := Windows.strip w.wheels (w.stateAt i)
  let u := Windows.strip (marksFor p) (w.stateAt i)
  have small : ∀ z ∈ w.probeList i, z.row < xs.length :=
    fun z m => ((loop u).probed (plan.follow u)).2 z m |>.1
  refine owners dir (distinct inventory) ?_
  intro s ms
  obtain ⟨z,all⟩ := constant same valid out (included inventory) ms
  right
  intro j mj hit k mk
  have lim : k < xs.length := by
    have := r.inside
    simp only [Dependencies.input,sites,List.length_map] at this
    exact Nat.lt_of_lt_of_le (List.mem_range.mp
      (included inventory (((row_sublist ms).map visitIndex).subset mk))) this
  apply shared_job w (loop v) rfl small _ lim hit
  have sameLast := (all _ mj).trans (all _ mk).symm
  rw [← eq] at sameLast
  simp only [loop,assignedBooking,book,Rate.owner,Nat.not_lt_of_ge (Nat.le_add_right _ _),
    ↓reduceIte,Nat.add_sub_cancel_left]
  exact congrArg (fun x => xs.length + origin p v _ x) sameLast

end Thinning
end BurntLimit.Rate
