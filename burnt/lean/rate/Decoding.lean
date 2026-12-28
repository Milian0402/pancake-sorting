import rate.Domains

/-!
Decode the complete segment traces of the actual trial. Local filtering
changes neither the early link nor the intervening links. Taking the
allocated prefix drops no slot, so the global zip can be split exactly
at interval boundaries.
-/
namespace BurntLimit.Rate.Domains

open Centers.Projection Incidences Ledger
open Assembly Wiring Timing FinalSteps Clocks Phases

variable {xs : Word} {h n i W : Nat} {ps : List Piece} {p : Pool n h}
    {board : Dependencies.Board} {right : Nat → Bool} {us : List Interval}
    {q : Parameters h} {v : State}

theorem early_view (s : Segment) (p : Pool n h) (v : State) :
    s.early (s.view p v) = s.early (arrows p v) := by
  unfold Segment.early
  cases e : s.first with
  | none => rfl
  | some l =>
    have hit : l.blue ∈ s.queries := by simp [Segment.queries,Segment.links,e]
    simp [Segment.openAt,Segment.view,hit,Option.filter]

theorem breaks_view (s : Segment) (p : Pool n h) (v : State) :
    s.breaks (s.view p v) = s.breaks (arrows p v) := by
  apply List.filter_congr
  intro l m
  have link : l ∈ s.links := List.mem_append_right _ m
  have hit : l.blue ∈ s.queries := List.mem_append_left _ (List.mem_map_of_mem link)
  simp [Segment.openAt,Segment.view,hit]

theorem boundaries_view (s : Segment) (p : Pool n h) (v : State) :
    s.boundaries (s.view p v) = s.boundaries (arrows p v) := by
  rw [Segment.boundaries,early_view,breaks_view]
  rfl

theorem trace_size (s : Segment) (p : Pool n h) (base ws : List Wheel) (v : State) :
    (Balance.trace s.a s.b (Windows.world base ws (s.path p) v)).length =
      2*(s.boundaries (arrows p (Windows.strip ws v))).length + 2 := by
  have late (a : Balance.Port) (b : Bool) (ts : List (Bool × Bool)) :
      (Balance.late a s.b b ts).length = 2*ts.length + 2 := by
    induction ts generalizing a with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨u,w⟩ := t
      simp only [Balance.late,List.length_cons,ih]
      omega
  rw [← boundaries_view]
  simp only [Balance.trace,Windows.world,Windows.Chain.orient,Segment.path,
    Segment.trial,Segment.boundaries,List.length_append]
  cases s.early (s.view p (Windows.strip ws v)) <;> simp [late] <;> omega

theorem readings_eq (s : Segment) (g : Guide p) (nd : p.pieces.flatten.Nodup)
    (base ws : List Wheel) (v : State) :
    (readings ((s.wiring g nd).entries base ws) v).map (fun r => r.timed.slot) =
      Balance.trace s.a s.b (Windows.world base ws (s.path p) v) := by
  have len := List.length_filter_le (Segment.openAt (arrows p (Windows.strip ws v))) s.links
  rw [← Segment.boundaries_eq] at len
  have fits : (Balance.trace s.a s.b (Windows.world base ws (s.path p) v)).length ≤ s.size := by
    rw [trace_size,Segment.size_eq]
    omega
  have read := (s.wiring g nd).realize base ws v
  change _ = (Balance.trace s.a s.b (Windows.world base ws (s.path p) v)).take s.size at read
  rw [List.take_of_length_le fits] at read
  simpa only [readings,incidence,List.map_filterMap,Option.map_map,Function.comp_def]
    using read

/-- The local signs still read the actual segment view, while the
physical positions are the globally retained boundaries. -/
theorem trace_selected (s : Segment) (p : Pool n h) (base ws : List Wheel) (v : State)
    {kept : List Nat} (eq : arrows p (Windows.strip ws v) = kept) :
    let localState := Windows.strip ws v
    let x := Windows.world base ws (s.path p) v
    let early := (s.early kept).map (fun _ => localState (s.earlyCoin p) == 0)
    let inner := (s.breaks kept).map (fun l => (s.sign (s.view p localState) l.src,l.dir))
    Balance.trace s.a s.b x =
      Balance.trace s.a s.b ⟨⟨early,inner,x.trial.fixed⟩,x.last⟩ := by
  intro localState x early inner
  have one : x.trial.early = early := by
    unfold early
    rw [← eq,← early_view]
    rfl
  have two : x.trial.inner = inner := by
    unfold inner
    rw [← eq,← breaks_view]
    rfl
  rw [← one,← two]

/-- An installation concatenates whole physical zips. Its boundaries
are exact, even when some candidate visits are absent. -/
theorem zip_install (ss : List Segment) (g : Guide p) (nd : p.pieces.flatten.Nodup)
    (base ws : List Wheel) (v : State) (red blue : Edges) (d : Display) (dir : Nat → Bool)
    {kept : List Nat} (eq : arrows p (Windows.strip ws v) = kept) :
    (ss.flatMap (flags red blue d dir kept)).zip
      (readings (Windows.install (cables g nd ss) base ws) v) =
    ss.flatMap (fun s => (flags red blue d dir kept s).zip
      (readings ((s.wiring g nd).entries base ws) v)) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have len : (flags red blue d dir kept s).length =
        (readings ((s.wiring g nd).entries base ws) v).length := by
      rw [width,active,eq]
    have split : readings (Windows.install (cables g nd (s::ss)) base ws) v =
        readings ((s.wiring g nd).entries base ws) v ++
        readings (Windows.install (cables g nd ss) base ws) v := List.filterMap_append
    rw [List.flatMap_cons,split,List.zip_append len,ih,List.flatMap_cons]

section Actual
variable {p : Pool xs.length h} {r : Wiring.Local board p ps right}
    {part : Partition board (available p) us}

theorem selected_view (w : Work r part q W) (mem : i ∈ p.trials w.trials) :
    arrows p (Windows.strip (corrections r.guide r.distinct
      ((us.map (w.f.segment board)).map (localize board q.R))) (w.stateAt i)) =
        p.kept w.trials i := by
  rw [Pool.kept,Thinning.choice w mem,arrows]
  congr 1
  apply Thinning.sample_low
  intro k hk
  apply if_neg
  intro m
  obtain ⟨_,_,e⟩ := correction_key r.guide r.distinct _ _ m
  omega

theorem mem_assignment (w : Work r part q W) (mem : i ∈ p.trials w.trials)
    (red blue : Edges) (d : Display) (dir : Nat → Bool) {z : Int} {t : Visit} :
    (z,t) ∈ (domain w red blue d dir i).zip (readings (eventsFor w) (w.stateAt i)) ↔
      ∃ u ∈ us,
        let s := localize board q.R (w.f.segment board u)
        let ss := (us.map (w.f.segment board)).map (localize board q.R)
        (z,t) ∈ (flags red blue d dir (p.kept w.trials i) s).zip
          (readings ((s.wiring r.guide r.distinct).entries
            (extra p ++ axes p) (corrections r.guide r.distinct ss)) (w.stateAt i)) := by
  let ss := (us.map (w.f.segment board)).map (localize board q.R)
  have eq := zip_install ss r.guide r.distinct (extra p ++ axes p) _
    (w.stateAt i) red blue d dir (selected_view w mem)
  unfold domain eventsFor
  dsimp only
  rw [eq]
  unfold ss
  rw [List.flatMap_map,List.flatMap_map,List.mem_flatMap]

/-- Locate a physical visit in the complete trace of its interval. -/
theorem mem_trace (w : Work r part q W) (mem : i ∈ p.trials w.trials)
    {red blue : Edges} {d : Display} {dir : Nat → Bool} {z : Int} {t : Visit}
    (m : (z,t) ∈ (domain w red blue d dir i).zip (readings (eventsFor w) (w.stateAt i))) :
    ∃ u ∈ us,
      let s := localize board q.R (w.f.segment board u)
      let ss := (us.map (w.f.segment board)).map (localize board q.R)
      let x := Windows.world (extra p ++ axes p) (corrections r.guide r.distinct ss)
        (s.path p) (w.stateAt i)
      (z,t.timed.slot) ∈ (flags red blue d dir (p.kept w.trials i) s).zip
        (Balance.trace s.a s.b x) := by
  obtain ⟨u,mu,hit⟩ := (mem_assignment w mem red blue d dir).mp m
  refine ⟨u,mu,?_⟩
  intro s ss x
  unfold x
  rw [← readings_eq s r.guide r.distinct,List.zip_map_right]
  exact List.mem_map.mpr ⟨(z,t),hit,rfl⟩

end Actual
end BurntLimit.Rate.Domains
