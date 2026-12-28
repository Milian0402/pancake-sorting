import rate.Times
import rate.Flagging

/-!
Color the physical target ends using the actual ordered clock readings.
On each interval the outer flags have their encoded roles. Every internal
pair, including a possible early pair, has opposite roles on one cut.
At a phase contact the two hidden ends inherit the negated roles of the
other ends of the same two target cuts.
-/
namespace BurntLimit.Rate.Domains

open Centers.Projection Incidences Ledger
open Assembly Wiring Timing FinalSteps Clocks Phases
open scoped Classical
open Times (QColor pairsOf)

variable {xs ys : Word} {h i W : Nat} {ps : List Piece} {p : Pool xs.length h}
    {right : Nat → Bool} {us : List Interval} {q : Parameters h}
    {past : List Phase} {disp : List Phase → Display} {bad : Nat → Bool}
    {d : Display} {free : List Nat} {base : Int → QColor} {blue : Edges}
    {a b : List (Int × QColor)}

private theorem pair_count (ds : List QColor) : (pairsOf ds).length = 2*ds.length := by
  induction ds with
  | nil => rfl
  | cons x ds ih =>
    change (x::(Times.flip x)::pairsOf ds).length = _
    simp [ih]
    omega

private def Paired (blue : Edges) (free : List Nat) (base : Int → QColor)
    (pairs : List (Int × QColor)) : Prop :=
  ∀ z l, (z,l) ∈ pairs → l = base z ∨ ∃ s : Slot, s.1 ∈ free ∧
    endpoint blue s = z ∧ (endpoint blue (across s),Times.flip l) ∈ pairs

private theorem combine (x : Paired blue free base a) (y : Paired blue free base b) :
    Paired blue free base (a ++ b) := by
  intro z l e
  rcases List.mem_append.mp e with m|m
  · rcases x _ _ m with h|⟨s,u,v,f⟩
    · exact .inl h
    · exact .inr ⟨s,u,v,List.mem_append_left _ f⟩
  · rcases y _ _ m with h|⟨s,u,v,f⟩
    · exact .inl h
    · exact .inr ⟨s,u,v,List.mem_append_right _ f⟩

private theorem outer (z : Int) (x : QColor) (e : x = base z) :
    Paired blue free base [(z,x)] := by
  intro w y h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
  exact .inl e

private theorem inner_pairs (ls : List Link) (ds : List QColor) (size : ds.length = ls.length)
    (live : ∀ l ∈ ls, l.blue ∈ free) :
    Paired blue free base ((ls.flatMap (namePair blue d)).zip (pairsOf ds)) := by
  induction ls generalizing ds with
  | nil => simp [Paired]
  | cons k ks ih =>
    cases ds with
    | nil => simp at size
    | cons x ds =>
      let a := tailSlot d k.blue
      let b := headSlot d k.blue
      have pair : Paired blue free base [(endpoint blue a,x),(endpoint blue b,Times.flip x)] := by
        intro z l e
        rcases List.mem_cons.mp e with eq|e
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact .inr ⟨a,live k (.head _),rfl,by simp [a,b,tailSlot,headSlot,across]⟩
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
          exact .inr ⟨b,live k (.head _),rfl,by simp [a,b,tailSlot,headSlot,across]⟩
      exact combine pair (ih ds (Nat.succ.inj size) (fun _ m => live _ (.tail _ m)))

private theorem per_interval {n : Nat} {p : Pool n h} (s : Segment) (g : Guide p)
    (nd : p.pieces.flatten.Nodup) (ax ws : List Wheel) (v : State)
    (red blue : Edges) (d : Display) (dir : Nat → Bool) (keep : List Nat)
    (kept : arrows p (Windows.strip ws v) = keep)
    (live : ∀ l ∈ s.links, l.blue ∈ free)
    (left : (s.a.dir,s.a.win,v (Timing.target p s.left)) = base (inlet red dir (front s.links s.last)))
    (right : (s.b.dir,s.b.win,v (Timing.target p s.right)) = base (outlet red dir s.last)) :
    Paired blue free base ((flags red blue d dir keep s).zip
      ((readings ((s.wiring g nd).entries ax ws) v).map (Times.blue v))) := by
  obtain ⟨ds,same⟩ := Times.blue_roles s g nd ax ws v
  have size := congrArg List.length same
  rw [List.length_map,active,kept,List.length_cons,List.length_append,pair_count,
    List.length_singleton] at size
  have len : ((s.boundaries keep).flatMap (namePair blue d)).length = (pairsOf ds).length := by
    have := width red blue d dir keep s
    rw [flags,List.length_cons,List.length_append,List.length_singleton] at this
    rw [pair_count]
    omega
  rw [same,flags,List.zip_cons_cons,List.zip_append len]
  have bound : ∀ l ∈ s.boundaries keep, l.blue ∈ free := by
    rw [Segment.boundaries_eq]
    exact fun _ m => live _ (List.mem_filter.mp m).1
  exact combine (outer _ _ left)
    (combine (inner_pairs _ _ (by omega) bound) (outer _ _ right))

private theorem projected {zs : Word} {ts : List Visit} {z : Int} {b : QColor} {v : State} :
    (z,b) ∈ zs.zip (ts.map (Times.blue v)) ↔
      ∃ t, (z,t) ∈ zs.zip ts ∧ Times.blue v t = b := by
  rw [List.zip_map_right]
  constructor
  · intro m
    obtain ⟨⟨a,t⟩,h,e⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,Times.blue v t) = (z,b) from e)
    exact ⟨_,h,rfl⟩
  · rintro ⟨t,m,rfl⟩
    exact List.mem_map.mpr ⟨(z,t),m,rfl⟩

private noncomputable def standard (xs ys : Word) (past : List Phase) (f : Instructions)
    (p : Pool xs.length h) (v : State) (z : Int) : QColor :=
  let a := encode xs ys past z
  ((f.port a).dir,(f.port a).win,v (Timing.target p a.1))

variable {r : Wiring.Local (Dependencies.input xs ys past d) p ps right}
    {part : Partition (Dependencies.input xs ys past d) (available p) us}

private theorem all_pairs (w : Work r part q W) (mem : i ∈ p.trials w.trials)
    (dir : Nat → Bool)
    (left : ∀ j, w.f.left j = encode xs ys past (inlet (Incidences.active xs ys past) dir j))
    (right : ∀ j, w.f.right j = encode xs ys past (outlet (Incidences.active xs ys past) dir j)) :
    let red := Incidences.active xs ys past
    let blue := residual ys xs
    let v := w.stateAt i
    Paired blue (available p) (standard xs ys past w.f p v)
      ((domain w red blue d dir i).zip ((readings (eventsFor w) v).map (Times.blue v))) := by
  intro red blue v z l e
  obtain ⟨t,m,rfl⟩ := projected.mp e
  obtain ⟨u,mu,hit⟩ := (mem_assignment w mem red blue d dir).mp m
  let board := Dependencies.input xs ys past d
  let s := localize board q.R (w.f.segment board u)
  have link : s.links = u.steps := w.f.links board u
  have live : ∀ l ∈ s.links, l.blue ∈ available p := by
    intro l ml
    rw [link] at ml
    apply (IdealRows.labels part r.ok (List.filter_sublist.nodup r.distinct) r.present).subset
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨u,mu,ml⟩)
  have lh : (s.a.dir,s.a.win,v (Timing.target p s.left)) =
      standard xs ys past w.f p v (inlet red dir (front s.links s.last)) := by
    rw [link]
    let a := w.f.left u.start
    change ((w.f.port a).dir,(w.f.port a).win,v (Timing.target p a.1)) =
      standard xs ys past w.f p v (inlet red dir (front u.steps u.finish))
    unfold a
    rw [(part.paths _ mu).walk.first,left]
    rfl
  have rh : (s.b.dir,s.b.win,v (Timing.target p s.right)) =
      standard xs ys past w.f p v (outlet red dir s.last) := by
    let a := w.f.right u.finish
    change ((w.f.port a).dir,(w.f.port a).win,v (Timing.target p a.1)) = _
    unfold a
    rw [right]
    rfl
  have paired := per_interval s r.guide r.distinct (extra p ++ axes p) _ (w.stateAt i)
    red blue d dir _ (selected_view w mem) live lh rh
  rcases paired z (Times.blue v t) (projected.mpr ⟨t,hit,rfl⟩) with a|⟨j,hj,b,mate⟩
  · exact .inl a
  obtain ⟨v,mv,same⟩ := projected.mp mate
  exact .inr ⟨j,hj,b,projected.mpr ⟨v,(mem_assignment w mem red blue d dir).mpr
    ⟨u,mu,mv⟩,same⟩⟩

private theorem tentative (nd : (a.map Prod.fst).Nodup)
    (fresh : (blue.flatMap ports).Nodup) (valid : free ⊆ ids blue)
    (linked : Paired blue free base a) :
    ∃ raw : Int → QColor, (∀ z c, (z,c) ∈ a → raw z = c) ∧
      ∀ s : Slot, s.1 ∈ ids blue → raw (endpoint blue s) = base (endpoint blue s) ∨
        (s.1 ∈ free ∧ raw (endpoint blue (across s)) = Times.flip (raw (endpoint blue s))) := by
  let raw := fun z => if m : ∃ c, (z,c) ∈ a then m.choose else base z
  have act (z c) (m : (z,c) ∈ a) : raw z = c := by
    have e : ∃ c, (z,c) ∈ a := ⟨c,m⟩
    rw [show raw z = e.choose from dif_pos e]
    exact congrArg Prod.snd (Tiles.Orbit.inject_names nd e.choose_spec m rfl)
  refine ⟨raw,act,?_⟩
  intro s ms
  by_cases hit : ∃ c, (endpoint blue s,c) ∈ a
  · rcases linked _ _ hit.choose_spec with e|⟨t,m,eq,other⟩
    · exact .inl ((act _ _ hit.choose_spec).trans e)
    have ht := endpoint_inj fresh (mem_names.mpr (valid m)) (mem_names.mpr ms) eq
    subst t
    exact .inr ⟨m,by rw [act _ _ hit.choose_spec]; exact act _ _ other⟩
  · exact .inl (dif_neg hit)

private theorem active_away (vx : Valid xs) (vy : Valid ys)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    {s : Slot} (m : s ∈ arms past) :
    endpoint (residual ys xs) s ∉ (Incidences.active xs ys past).flatMap ports := by
  have spec := installed_spec vy pre.trace
  have d := (List.nodup_append.mp (unique_ports vx ys)).2.1
  have perm := Tally.remove_reserved (Tally.ports_nodup d) spec.1 spec.2.1
  have nd := d.perm (perm.flatMap_right ports)
  rw [List.flatMap_append,List.nodup_append] at nd
  have fixed : endpoint (residual ys xs) s ∈ (Incidences.installed xs ys past).flatMap ports := by
    obtain ⟨r,mr,ls⟩ := List.mem_flatMap.mp m
    refine List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem mr,?_⟩
    rcases List.mem_cons.mp ls with rfl|e
    · simp [ports,contact]
    · rw [List.mem_singleton.mp e]
      simp [ports,contact]
  exact fun u => nd.2.2 _ fixed _ u rfl

private theorem slot_used {s : Slot} (m : s ∈ arms past) : s.1 ∈ spent past := by
  rw [← arm_indices]
  exact List.mem_map_of_mem m

private theorem other_off {s : Slot} (nd : (spent past).Nodup) (m : s ∈ arms past) :
    across s ∉ arms past := by
  rw [← arm_indices] at nd
  intro e
  have same := Tiles.Orbit.inject_names nd m e rfl
  have t : s.2 = !s.2 := congrArg Prod.snd same
  simp at t

private theorem opposite {s : Slot} (vy : Valid ys) (ne : ys ≠ [])
    (size : ys.length = xs.length) (pre : Physical.Prepared xs ys disp h past bad ps p)
    (f : Instructions) (v : State) (ok : s.1 ∈ ids (residual ys xs)) (free : s.1 ∉ spent past) :
    standard xs ys past f p v (endpoint (residual ys xs) (across s)) =
      Times.flip (standard xs ys past f p v (endpoint (residual ys xs) s)) := by
  have lt : s.1 < xs.length := by
    have := residual_count ne xs
    have := List.mem_range.mp ok
    omega
  unfold standard
  rw [encode_singleton vy pre (s := s) lt free ok,
    encode_singleton vy pre (s := across s) lt free ok]
  cases e : s.2 <;> simp [Instructions.port,Balance.Port.flip,across,Times.flip,e]

private theorem arm_pair {u : Request} (vy : Valid ys)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (f : Instructions) (v : State) (m : u ∈ chosen past) :
    let t := f.color u.a.1
    Times.flip (standard xs ys past f p v (endpoint (residual ys xs) (across u.a))) =
      (!t.dir,t.win,v (Timing.target p u.a.1)) ∧
    Times.flip (standard xs ys past f p v (endpoint (residual ys xs) (across u.b))) =
      (t.dir,t.win,v (Timing.target p u.a.1)) := by
  have fresh : ((chosen past).flatMap Phases.cuts).Nodup := by
    rw [Rate.spent_eq]
    exact (pre.trace.fresh (on_live xs ys)).1
  obtain ⟨left,right,_⟩ := blue_pair fresh m
  have ua : u.a ∈ arms past := List.mem_flatMap.mpr ⟨_,m,.head _⟩
  have ub : u.b ∈ arms past := List.mem_flatMap.mpr ⟨_,m,.tail _ (.head _)⟩
  unfold standard
  rw [encode_arm vy pre ua,encode_arm vy pre ub]
  simp [Instructions.port,keyOf,left,right,u.distinct,Balance.Port.flip,Times.flip]

private theorem spent_arms {s : Slot} (used : s.1 ∈ spent past) :
    s ∈ arms past ∨ across s ∈ arms past := by
  rw [← arm_indices] at used
  obtain ⟨⟨j,b⟩,m,same⟩ := List.mem_map.mp used
  obtain ⟨i,l⟩ := s
  change j = i at same
  subst j
  cases b <;> cases l <;> simp [across,m]

private theorem paint (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (pre : Physical.Prepared xs ys disp h past bad ps p)
    (f : Instructions) (v : State)
    (nd : (a.map Prod.fst).Nodup)
    (sub : a.map Prod.fst ⊆ (Incidences.active xs ys past).flatMap ports)
    (linked : Paired (residual ys xs) (available p) (standard xs ys past f p v) a) :
    ∃ color : Int → QColor,
      (∀ e ∈ residual ys xs ++ Incidences.installed xs ys past,
        color e.2 = Times.flip (color (-e.1))) ∧
      (∀ z l, (z,l) ∈ a → color z = l) ∧
      ∀ u ∈ chosen past,
        let t := f.color u.a.1
        color (endpoint (residual ys xs) u.a) = (!t.dir,t.win,v (Timing.target p u.a.1)) ∧
        color (endpoint (residual ys xs) u.b) = (t.dir,t.win,v (Timing.target p u.a.1)) := by
  let c := residual ys xs
  let ref := standard xs ys past f p v
  have fresh := (List.nodup_append.mp (unique_ports vy xs)).2.1
  have safe (j) (m : j ∈ available p) : j ∈ ids c ∧ j ∉ spent past := by
    have d := List.mem_filter.mp (avail_inside vx vy labels pre m)
    exact ⟨(List.mem_filter.mp d.1).1,of_decide_eq_true d.2⟩
  have spent := pre.trace.fresh (on_live xs ys)
  have inside {s : Slot} (m : s ∈ arms past) : s.1 ∈ ids c :=
    (List.mem_filter.mp (spent.2 (slot_used m))).1
  obtain ⟨raw,hit,props⟩ := tentative nd fresh (fun j m => (safe j m).1) linked
  let color := fun z => if m : ∃ s ∈ arms past, endpoint c s = z then
      Times.flip (ref (endpoint c (across m.choose))) else raw z
  have arm {s : Slot} (m : s ∈ arms past) :
      color (endpoint c s) = Times.flip (ref (endpoint c (across s))) := by
    have e : ∃ q ∈ arms past, endpoint c q = endpoint c s := ⟨s,m,rfl⟩
    have same := endpoint_inj fresh (mem_names.mpr (inside e.choose_spec.1))
      (mem_names.mpr (inside m)) e.choose_spec.2
    unfold color
    rw [dif_pos e,same]
  have outer {s : Slot} (ms : s.1 ∈ ids c) (off : s ∉ arms past) :
      color (endpoint c s) = raw (endpoint c s) := by
    apply dif_neg
    rintro ⟨q,m,e⟩
    have same := endpoint_inj fresh (mem_names.mpr (inside m)) (mem_names.mpr ms) e
    exact off (same ▸ m)
  have partner {s : Slot} (m : s ∈ arms past) :
      color (endpoint c (across s)) = Times.flip (color (endpoint c s)) := by
    rw [arm m,Times.flip_flip,outer (s := across s) (inside (s := s) m) (other_off spent.1 m)]
    exact (props (across s) (inside (s := s) m)).resolve_right
      (fun h => (safe _ h.1).2 (slot_used (s := s) m))
  have cut (s : Slot) (ms : s.1 ∈ ids c) :
      color (endpoint c (across s)) = Times.flip (color (endpoint c s)) := by
    by_cases used : s.1 ∈ Phases.spent past
    · rcases spent_arms used with l|r
      · exact partner l
      · have opp := congrArg Times.flip (partner r)
        rw [Times.flip_flip] at opp
        simpa [across] using opp.symm
    rw [outer (s := across s) ms (fun h => used (slot_used (s := across s) h)),
      outer (s := s) ms (fun h => used (slot_used h))]
    rcases props s ms with eq|e
    · rcases props (across s) ms with h|h
      · have size := labels.length_eq
        rw [List.length_map,List.length_map] at size
        rw [eq,h]
        exact opposite vy ne size.symm pre f v ms used
      · have opp := congrArg Times.flip h.2
        rw [Times.flip_flip] at opp
        simpa [across] using opp.symm
    · exact e.2
  have exactPair (u : Request) (mu : u ∈ chosen past) :
      let t := f.color u.a.1
      color (endpoint c u.a) = (!t.dir,t.win,v (Timing.target p u.a.1)) ∧
      color (endpoint c u.b) = (t.dir,t.win,v (Timing.target p u.a.1)) := by
    have ua : u.a ∈ arms past := List.mem_flatMap.mpr ⟨_,mu,.head _⟩
    have ub : u.b ∈ arms past := List.mem_flatMap.mpr ⟨_,mu,.tail _ (.head _)⟩
    rw [arm ua,arm ub]
    exact arm_pair vy pre f v mu
  refine ⟨color,?_,?_,exactPair⟩
  · intro e m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp l
      have z := cut (j,false) (List.mem_range.mpr hj)
      simpa [endpoint,across,atCut,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,c] using z
    · obtain ⟨u,mu,rfl⟩ := List.mem_map.mp r
      obtain ⟨ha,hb⟩ := exactPair u mu
      simp only [contact,Int.neg_neg]
      rw [ha,hb]
      simp [Times.flip]
  · intro z l e
    have ok : z ∈ (Incidences.active xs ys past).flatMap ports :=
      sub (List.mem_map.mpr ⟨_,e,rfl⟩)
    have away : ¬ ∃ s ∈ arms past, endpoint c s = z := by
      rintro ⟨s,m,rfl⟩
      exact active_away vx vy pre m ok
    unfold color
    rw [dif_neg away,hit _ _ e]

section Compiled

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length) (enough : 24 ≤ W)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (plan : Policy h) (i : Nat)

/-- A single target coloring realizes every reading and keeps the
window and target time constant across cuts and contacts. On each
installed contact its hidden ends have the prescribed phase roles. -/
theorem compiled_blue_exact :
    let w := compileClock vx vy labels ne hh hn enough pre r part plan
    i ∈ p.trials w.trials →
    ∃ color : Int → QColor,
      (∀ e ∈ Tally.unpicked xs ys (p.kept w.trials i) ++ Incidences.installed xs ys past,
        color e.2 = Times.flip (color (-e.1))) ∧
      (∀ z t, (z,t) ∈ (domain w (Incidences.active xs ys past) (residual ys xs) (disp past)
        (facing r.ok).choose i).zip (readings (eventsFor w) (w.stateAt i)) →
        color z = Times.blue (w.stateAt i) t) ∧
      ∀ u ∈ chosen past,
        let t := phasePort disp past u.a.1
        color (endpoint (residual ys xs) u.a) = (!t.dir,t.win,w.stateAt i (Timing.target p u.a.1)) ∧
        color (endpoint (residual ys xs) u.b) = (t.dir,t.win,w.stateAt i (Timing.target p u.a.1)) := by
  intro w mem
  let names := domain w (Incidences.active xs ys past) (residual ys xs) (disp past)
    (facing r.ok).choose i
  let ts := readings (eventsFor w) (w.stateAt i)
  let a := names.zip (ts.map (Times.blue (w.stateAt i)))
  have size : names.length = ts.length := exact_length w mem _ _ _ _
  have fst : a.map Prod.fst = names := List.map_fst_zip (by rw [List.length_map,size]; exact Nat.le_refl _)
  have perm := partitioned w mem (facing r.ok).choose_spec
  have nd : (a.map Prod.fst).Nodup := by rw [fst]; exact fresh (active_distinct vx vy pre) perm
  have sub : a.map Prod.fst ⊆ (Incidences.active xs ys past).flatMap ports := by
    rw [fst]
    exact fun _ m => perm.subset (List.mem_append_left _ m)
  have matched : Paired (residual ys xs) (available p) (standard xs ys past w.f p (w.stateAt i)) a :=
    all_pairs w mem (facing r.ok).choose (fun _ => rfl) (fun _ => rfl)
  obtain ⟨color,edges,live,hidden⟩ := paint vx vy labels ne pre w.f (w.stateAt i) nd sub matched
  refine ⟨color,?_,fun z t m => live z _ (projected.mpr ⟨t,m,rfl⟩),hidden⟩
  intro e m
  apply edges
  rcases List.mem_append.mp m with l|r
  · exact List.mem_append_left _ (List.mem_filter.mp l).1
  · exact List.mem_append_right _ r

theorem compiled_blue_roles :
    let w := compileClock vx vy labels ne hh hn enough pre r part plan
    i ∈ p.trials w.trials →
    ∃ color : Int → QColor,
      (∀ e ∈ Tally.unpicked xs ys (p.kept w.trials i) ++ Incidences.installed xs ys past,
        color e.2 = Times.flip (color (-e.1))) ∧
      ∀ z t, (z,t) ∈ (domain w (Incidences.active xs ys past) (residual ys xs) (disp past)
        (facing r.ok).choose i).zip (readings (eventsFor w) (w.stateAt i)) →
        color z = Times.blue (w.stateAt i) t := by
  intro w mem
  obtain ⟨color,edges,live,_⟩ := compiled_blue_exact vx vy labels ne hh hn enough pre r part plan i mem
  exact ⟨color,edges,live⟩

theorem compiled_blue :
    let w := compileClock vx vy labels ne hh hn enough pre r part plan
    i ∈ p.trials w.trials →
    ∃ color : Int → Bool,
      (∀ e ∈ Tally.unpicked xs ys (p.kept w.trials i) ++ Incidences.installed xs ys past,
        color (-e.1) ≠ color e.2) ∧
      ∀ z t, (z,t) ∈ (domain w (Incidences.active xs ys past) (residual ys xs) (disp past)
        (facing r.ok).choose i).zip (readings (eventsFor w) (w.stateAt i)) →
        color z = t.timed.slot.q.dir := by
  intro w mem
  obtain ⟨color,edges,live⟩ := compiled_blue_roles vx vy labels ne hh hn enough pre r part plan i mem
  refine ⟨fun z => (color z).1,?_,fun z t m => congrArg Prod.fst (live z t m)⟩
  intro e m
  simp [edges e m,Times.flip]

theorem compiled_blue_stamp :
    let w := compileClock vx vy labels ne hh hn enough pre r part plan
    i ∈ p.trials w.trials →
    ∃ stamp : Int → Nat × Nat,
      (∀ e ∈ Tally.unpicked xs ys (p.kept w.trials i) ++ Incidences.installed xs ys past,
        stamp (-e.1) = stamp e.2) ∧
      ∀ z t, (z,t) ∈ (domain w (Incidences.active xs ys past) (residual ys xs) (disp past)
        (facing r.ok).choose i).zip (readings (eventsFor w) (w.stateAt i)) →
        stamp z = (t.timed.slot.q.win,w.stateAt i t.target) := by
  intro w mem
  obtain ⟨color,edges,live⟩ := compiled_blue_roles vx vy labels ne hh hn enough pre r part plan i mem
  exact ⟨fun z => (color z).2,fun e m => (congrArg Prod.snd (edges e m)).symm,
    fun z t m => congrArg Prod.snd (live z t m)⟩

end Compiled
end BurntLimit.Rate.Domains
