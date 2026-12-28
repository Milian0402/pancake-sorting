import rate.Dials
import rate.Thinning

/-!
Physical names of the active entries of the trial clock. There is one
inlet and one outlet per interval, plus the two ports of every link
which opened. Entries beyond the realized trace never receive names.
-/
namespace BurntLimit.Rate.Domains
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Wiring Timing FinalSteps Clocks Readings Phases

variable {xs ys : Word} {h n i W : Nat} {ps : List Piece} {p : Pool n h}
    {board : Dependencies.Board} {right : Nat → Bool}
    {r : Wiring.Local board p ps right} {us : List Interval}
    {part : Partition board (available p) us} {q : Parameters h}
    {g : Guide p} {v : State}

def readings (es : List End) (v : State) := es.filterMap (fun e => e.role v)

def namePair (blue : Edges) (d : Display) (q : Link) : Word :=
  [endpoint blue (tailSlot d q.blue), endpoint blue (headSlot d q.blue)]

def flags (red blue : Edges) (d : Display) (dir : Nat → Bool) (kept : List Nat)
    (s : Segment) : Word :=
  inlet red dir (front s.links s.last) ::
    ((s.boundaries kept).flatMap (namePair blue d) ++ [outlet red dir s.last])

theorem width (red blue : Edges) (d : Display) (dir : Nat → Bool) (kept : List Nat)
    (s : Segment) : (flags red blue d dir kept s).length =
       2*(s.boundaries kept).length + 2 := by
  have two (ls : List Link) : (ls.flatMap (namePair blue d)).length = 2*ls.length := by
    induction ls with
    | nil => rfl
    | cons l ls ih => simp [namePair] at ih ⊢; omega
  rw [flags,List.length_cons,List.length_append,two]
  simp

private theorem trace_length (a b : Balance.Port) (x : Balance.World) :
    (Balance.trace a b x).length = 2*(x.trial.early.toList.length+x.trial.inner.length) + 2 := by
  have len (ys : List (Bool × Bool)) :
      (Balance.late a b x.last ys).length = 2*ys.length + 2 := by
    induction ys generalizing a with
    | nil => rfl
    | cons y ys ih =>
      obtain ⟨r,s⟩ := y
      simp only [Balance.late,List.length_cons,ih]
      omega
  unfold Balance.trace
  cases x.trial.early <;> simp [len] <;> omega

private theorem local_view (s : Segment) (p : Pool n h) (v : State) :
    s.boundaries (s.view p v) = s.boundaries (arrows p v) := by
  rw [Segment.boundaries_eq,Segment.boundaries_eq]
  apply List.filter_congr
  intro l m
  have hit : l.blue ∈ s.queries := List.mem_append_left _ (List.mem_map_of_mem m)
  simp [Segment.openAt,Segment.view,hit]

theorem active (s : Segment) (nd : p.pieces.flatten.Nodup)
    (base ws : List Wheel) (v : State) :
    (readings ((s.wiring g nd).entries base ws) v).length =
      2*(s.boundaries (arrows p (Windows.strip ws v))).length + 2 := by
  have exact' := congrArg List.length ((s.wiring g nd).realize base ws v)
  have read : (incidence ((s.wiring g nd).entries base ws) v).length =
      (readings ((s.wiring g nd).entries base ws) v).length := by
    rw [← List.length_map (f := Visit.timed) (as := readings _ _)]
    simp [readings,incidence,List.map_filterMap]
  rw [List.length_map,read,List.length_take,trace_length] at exact'
  rw [exact',← local_view]
  let keep := s.view p (Windows.strip ws v)
  have size := List.length_filter_le (Segment.openAt keep) s.links
  rw [← s.boundaries_eq] at size
  have lim : 2*(s.boundaries keep).length + 2 ≤ s.size := by
    rw [Segment.size_eq]
    omega
  have opt (f : Link → Bool) (x : Option Link) : (x.map f).toList.length = x.toList.length := by
    cases x <;> rfl
  change min s.size _ = _
  rw [Nat.min_eq_right]
  · simp [Segment.path,Windows.world,Windows.Chain.orient,Segment.trial,opt,Segment.boundaries]
  · simpa [keep,Segment.path,Windows.world,Windows.Chain.orient,Segment.trial,opt,
      Segment.boundaries] using lim

theorem inventory (ss : List Segment) (nd : p.pieces.flatten.Nodup)
    (base ws : List Wheel) (v : State) (red blue : Edges) (d : Display) (dir : Nat → Bool) :
    (ss.flatMap (flags red blue d dir (arrows p (Windows.strip ws v)))).length =
      (readings (Windows.install (cables g nd ss) base ws) v).length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons,List.length_append,width,ih]
    have split : readings (Windows.install (cables g nd (s::ss)) base ws) v =
        readings ((s.wiring g nd).entries base ws) v ++
        readings (Windows.install (cables g nd ss) base ws) v := List.filterMap_append
    rw [split,List.length_append,active]

section Actual
variable {p : Pool xs.length h} {r : Wiring.Local board p ps right}
    {part : Partition board (available p) us}

noncomputable def domain (w : Work r part q W) (red blue : Edges) (d : Display)
    (dir : Nat → Bool) (i : Nat) : Word :=
  let ss := (us.map (w.f.segment board)).map (localize board q.R)
  ss.flatMap (flags red blue d dir (p.kept w.trials i))

theorem exact_length (w : Work r part q W) (mem : i ∈ p.trials w.trials)
    (red blue : Edges) (d : Display) (dir : Nat → Bool) :
    (domain w red blue d dir i).length = (readings (eventsFor w) (w.stateAt i)).length := by
  let ss := (us.map (w.f.segment board)).map (localize board q.R)
  let ws := corrections r.guide r.distinct ss
  have eq : arrows p (Windows.strip ws (w.stateAt i)) = p.kept w.trials i := by
    rw [Pool.kept,Thinning.choice w mem,arrows]
    congr 1
    apply Thinning.sample_low
    intro k hk
    apply if_neg
    intro m
    obtain ⟨_,_,e⟩ := correction_key r.guide r.distinct ss _ m
    omega
  have count := inventory (g := r.guide) ss r.distinct (extra p ++ axes p) ws
    (w.stateAt i) red blue d dir
  rw [eq] at count
  exact count

end Actual

variable {red blue E F : Edges} {a : Roster red E h} {b : Roster blue F h}
    {x : Trim a} {y : Trim b} {ds flags' : Word} {J K : Nat} {keys : List Balance.Key}
    {es : List End} {ws : List Wheel}

/-- Only the surviving common tips need simultaneous roles. State the
local conditions on actual signed ends, without numbering them. -/
def Covers (x : Trim a) (y : Trim b) (marks : Word) (v : State)
    (es : List End) (J K : Nat) (keys : List Balance.Key) : Prop :=
  ∀ z ∈ tips a.out x.live, z ∈ tips b.out y.live →
    ∃ t, (z,t) ∈ marks.zip (readings es v) ∧ tick v t ∈ grid J K keys ∧
      z ∈ x.live.map (Arrows.endAt a.out t.timed.slot.p) ∧
      z ∈ y.live.map (Arrows.endAt b.out t.timed.slot.q.dir)

def number (ds : Word) (p : Int × Visit) := (ds.idxOf p.1,p.2)

/-- The clock contributes exactly one entry per physical flag, in order.
The two projections of this zip certify the distinct physical names and
the complete clock readings, including names with no surviving role. -/
def record (size : flags'.length = (readings es (atTrial ws i)).length)
    (unique : flags'.Nodup) (sub : flags' ⊆ ds) (distinct : ds.Nodup)
    (use : Covers x y flags' (atTrial ws i) es J K keys) :
    Records x y ds J K keys ws es i := by
  let ts := flags'.zip (readings es (atTrial ws i))
  have lhs : ts.map Prod.fst = flags' := List.map_fst_zip (Nat.le_of_eq size)
  have rhs : ts.map Prod.snd = readings es (atTrial ws i) := List.map_snd_zip (Nat.le_of_eq size.symm)
  have ids : (ts.map (number ds)).map Prod.fst = flags'.map ds.idxOf := by
    rw [← lhs,List.map_map,List.map_map]
    rfl
  refine ⟨ts.map (number ds),?_,?_,?_,?_⟩
  · rw [ids]
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ unique
    intro l r ml mr ne e
    exact ne ((label_find (sub ml)).symm.trans ((congrArg (label ds) e).trans
      (label_find (sub mr))))
  · rw [ids]
    intro j mj
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp mj
    exact List.mem_range.mpr (List.idxOf_lt_length_iff.mpr (sub m))
  · rw [List.map_map]
    exact rhs
  · intro j lt shared
    obtain ⟨l,r⟩ := of_decide_eq_true shared
    obtain ⟨t,m,good,left,right⟩ := use _ l r
    obtain ⟨u,v,w⟩ := member.mp good
    exact ⟨t,List.mem_map.mpr ⟨_,m,by simp [number,find_label distinct lt]⟩,
      u,v,w,⟨lt,left⟩,⟨lt,right⟩⟩

/-- The extra domain entries after thinning are precisely the exposed
ports of lost bonds and the two ends of the physical word. -/
theorem exposed (x : Trim a) (xs : Word) (more : Edges)
    (pm : (flags' ++ E.flatMap ports).Perm (red.flatMap ports)) :
    (exposedEnds xs x more).Perm
      (flags' ++ x.lost.flatMap ports ++ more.flatMap ports ++ outside xs) := by
  apply List.perm_iff_count.mpr
  intro j
  have inv : (labelsOf (x.live.flatMap (openings a.out)) ++
      labelsOf (both (x.separated more))).Perm (labelsOf (both (red ++ more))) := by
    unfold labelsOf
    rw [← List.map_append]
    exact (x.inventory more).map _
  have saved : (labelsOf (both x.saved) ++ labelsOf (both x.lost)).Perm (labelsOf (both E)) := by
    unfold labelsOf
    rw [← List.map_append]
    exact x.stock.map _
  have c := List.perm_iff_count.mp pm j
  have d := List.perm_iff_count.mp inv j
  have u := List.perm_iff_count.mp saved j
  have t := List.perm_iff_count.mp (row_inventory x) j
  simp only [exposedEnds,missing,both_ports,List.flatMap_append,List.count_append]
    at c d u t ⊢
  omega

theorem included (x : Trim a) (xs : Word) (more : Edges)
    (pm : (flags' ++ E.flatMap ports).Perm (red.flatMap ports)) :
    flags' ⊆ exposedEnds xs x more := by
  intro z m
  apply (exposed x xs more pm).symm.subset
  simp [m]

theorem fresh (nd : (red.flatMap ports).Nodup)
    (pm : (flags' ++ E.flatMap ports).Perm (red.flatMap ports)) : flags'.Nodup :=
  (List.nodup_append.mp (pm.symm.nodup nd)).1

/-- Before thinning, every input tip was recorded by the domain.
Reinsert the cancelled rows to see that this remains true for all
surviving tips, regardless of the choice of direction. -/
theorem tips_covered (x : Trim a)
    (pm : (flags' ++ E.flatMap ports).Perm (red.flatMap ports)) :
    tips a.out x.live ⊆ flags' := by
  let full : Trim a := ⟨x.live ++ x.gone,[],by simpa using x.cover⟩
  have inv := exposed full [] [] pm
  have lost : full.lost = [] := rfl
  rw [exposedEnds,lost,List.flatMap_nil,List.append_nil,List.append_nil,
    show outside [] = [] from rfl,List.append_nil] at inv
  intro z m
  apply inv.subset
  apply List.mem_append_left
  change z ∈ tips a.out (x.live ++ x.gone)
  rw [tips,List.flatMap_append]
  exact List.mem_append_left _ m

theorem represented (x : Trim a)
    (pm : (flags' ++ E.flatMap ports).Perm (red.flatMap ports))
    (size : flags'.length = (readings es v).length) {z : Int} (m : z ∈ tips a.out x.live) :
    ∃ t, (z,t) ∈ flags'.zip (readings es v) := by
  have p := tips_covered x pm m
  rw [← List.map_fst_zip (Nat.le_of_eq size)] at p
  obtain ⟨⟨z',t⟩,mt,e⟩ := List.mem_map.mp p
  exact ⟨t,by rw [← e]; exact mt⟩

/-- The remaining pointwise test. Every actual entry at a shared tip
must have its local tick in range and both of its prescribed signs. -/
def Compatible (x : Trim a) (y : Trim b) (marks : Word) (v : State)
    (es : List End) (J K : Nat) (keys : List Balance.Key) : Prop :=
  ∀ z ∈ tips a.out x.live, z ∈ tips b.out y.live →
    ∀ t, (z,t) ∈ marks.zip (readings es v) → tick v t ∈ grid J K keys ∧
      z ∈ x.live.map (Arrows.endAt a.out t.timed.slot.p) ∧
      z ∈ y.live.map (Arrows.endAt b.out t.timed.slot.q.dir)

theorem covers_of_local
    (pm : (flags' ++ E.flatMap ports).Perm (red.flatMap ports))
    (size : flags'.length = (readings es v).length)
    (localSigns : Compatible x y flags' v es J K keys) : Covers x y flags' v es J K keys := by
  intro z l r
  obtain ⟨t,m⟩ := represented x pm size l
  exact ⟨t,m,localSigns z l r t m⟩

end BurntLimit.Rate.Domains
