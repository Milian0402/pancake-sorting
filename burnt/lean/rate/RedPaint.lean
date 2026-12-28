import rate.Times

/-!
Coloring the physical input ports. Along an interval the clock trace
assigns opposite input signs in consecutive pairs. Crossing a retained
link carries the current pair forward, with the same inlet sign. An
open link ends the current pair and starts the next one.
-/
namespace BurntLimit.Rate.RedPaint
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Wiring Timing FinalSteps Clocks Phases

variable {xs ys : Word} {h i x y z W : Nat} {ps : List Piece} {p : Pool xs.length h}
    {d : Display} {past : List Phase} {right dir : Nat → Bool} {us : List Interval}
    {r : Wiring.Local (Dependencies.input xs ys past d) p ps right}
    {part : Partition (Dependencies.input xs ys past d) (available p) us}
    {q : Parameters h} {keep live : List Nat} {qs : List Link}

open Times (Color Pairs)

private abbrev Paint := List (Int × Color)

private def Contrast (cs : Paint) (e : Cut) :=
  ∃ b, (-e.1,b) ∈ cs ∧ (e.2,Times.flip b) ∈ cs

private theorem extend {cs more : Paint} {e : Cut} (t : Contrast cs e) (sub : cs ⊆ more) :
    Contrast more e := by
  obtain ⟨b,l,r⟩ := t
  exact ⟨b,sub l,sub r⟩

private structure Good (a c : Edges) (keep vs js : List Nat)
    (marks : Word) (bits : List Color) (cs : Paint) : Prop where
  size : marks.length = bits.length
  names : (cs.map Prod.fst).Perm (vs.flatMap (endsAt a))
  cells : ∀ j ∈ vs, Contrast cs (atCut a j)
  links : ∀ j ∈ js, j ∈ keep → Contrast cs (atCut c j)
  seen : marks.zip bits ⊆ cs

private def block (a : Edges) (dir : Nat → Bool) (x : Nat) (b : Color) : Paint :=
  [(inlet a dir x,b),(outlet a dir x,Times.flip b)]

private theorem block_ok (a : Edges) (dir : Nat → Bool) (x : Nat) (b : Color) :
    Contrast (block a dir x b) (atCut a x) := by
  cases e : dir x
  · exact ⟨Times.flip b,by simp [block,inlet,outlet,e,endpoint]⟩
  · exact ⟨b,by simp [block,inlet,outlet,e,endpoint]⟩

private theorem physical {s : Slot} {r : Bool}
    (m : Dependencies.side xs ys past x r = some s) :
    endpoint (active xs ys past) (x,r) = endpoint (residual ys xs) s := by
  unfold Dependencies.side at m
  obtain ⟨e,he,eq⟩ := Option.bind_eq_some_iff.mp m
  rw [(lookup_sound eq).2]
  simp [endpoint,atCut,List.getD_eq_getElem?_getD,he]

private theorem at_link (face : Facing xs ys past d live dir)
    (e : Dependencies.Edge (Dependencies.input xs ys past d) live x i y) :
    Domains.namePair (residual ys xs) d ⟨i,x,i,false⟩ =
      [outlet (active xs ys past) dir x,inlet (active xs ys past) dir y] := by
  rw [outlet,inlet,physical (face.out _ _ _ e),physical (face.incoming _ _ _ e)]
  rfl

private theorem bridge {cs : Paint} {b : Color} (face : Facing xs ys past d live dir)
    (e : Dependencies.Edge (Dependencies.input xs ys past d) live x i y)
    (m : (inlet (active xs ys past) dir y,b) ∈ cs) :
    Contrast (block (active xs ys past) dir x b ++ cs) (atCut (residual ys xs) i) := by
  have left : (outlet (active xs ys past) dir x,Times.flip b) ∈
      block (active xs ys past) dir x b ++ cs := List.mem_append_left _ (.tail _ (.head _))
  have right := List.mem_append_right (block (active xs ys past) dir x b) m
  rw [outlet,physical (face.out _ _ _ e)] at left
  rw [inlet,physical (face.incoming _ _ _ e)] at right
  cases t : d.reversed i
  · simp only [tailSlot,headSlot,endpoint,t,Bool.not_false,↓reduceIte,Bool.false_eq_true] at left right
    exact ⟨b,right,left⟩
  · simp only [tailSlot,headSlot,endpoint,t,Bool.not_true,↓reduceIte,Bool.false_eq_true] at left right
    exact ⟨Times.flip b,left,by simpa using right⟩

private def visible (a c : Edges) (d : Display) (dir : Nat → Bool)
    (keep : List Nat) (x z : Nat) (qs : List Link) : Word :=
  inlet a dir x :: ((qs.filter (Segment.openAt keep)).flatMap (Domains.namePair c d)
    ++ [outlet a dir z])

private theorem prepend {a c : Edges} {marks old : Word} {bs bits : List Color}
    {cs : Paint} {b : Color} (oldOK : Good a c keep (red qs z) (qs.map Link.blue) old bs cs)
    (size : marks.length = bits.length)
    (step : i ∈ keep → Contrast (block a dir x b ++ cs) (atCut c i))
    (seen : marks.zip bits ⊆ block a dir x b ++ cs) :
    Good a c keep (x :: red qs z) (i :: qs.map Link.blue) marks bits (block a dir x b ++ cs) := by
  refine ⟨size,?_,?_,?_,seen⟩
  · rw [List.map_append,List.flatMap_cons]
    exact (arrangedPair a dir x).symm.append oldOK.names
  · intro j m
    rcases List.mem_cons.mp m with rfl|u
    · exact extend (block_ok _ _ _ _) (List.sublist_append_left _ _).subset
    · exact extend (oldOK.cells _ u) (List.sublist_append_right _ _).subset
  · intro j m live
    rcases List.mem_cons.mp m with rfl|u
    · exact step live
    · exact extend (oldOK.links _ u live) (List.sublist_append_right _ _).subset

private theorem walk (face : Facing xs ys past d live dir)
    (path : StringOf (Dependencies.input xs ys past d) live x z qs)
    {bits : List Color} (paired : Pairs bits)
    (size : (visible (active xs ys past) (residual ys xs) d dir keep x z qs).length =
      bits.length) :
    ∃ cs, Good (active xs ys past) (residual ys xs) keep (red qs z) (qs.map Link.blue)
      (visible (active xs ys past) (residual ys xs) d dir keep x z qs) bits cs := by
  let a := active xs ys past
  let c := residual ys xs
  induction path generalizing bits with
  | point x =>
    cases paired with
    | nil => simp [visible] at size
    | @next b bs rest =>
      have empty : bs = [] := by simpa [visible] using size.symm
      subst bs
      refine ⟨block a dir x b,size,?_,?_,by simp,fun _ m => m⟩
      · change ((block a dir x b).map Prod.fst).Perm (endsAt a x ++ [])
        rw [List.append_nil]
        exact (arrangedPair _ _ _).symm
      · intro j m
        rw [show j = x from List.mem_singleton.mp m]
        exact block_ok _ _ _ _
  | @next x i y z qs e _ ih =>
    cases paired with
    | nil => simp [visible] at size
    | @next b bs rest =>
      let l : Link := ⟨i,x,i,false⟩
      let tail := (qs.filter (Segment.openAt keep)).flatMap (Domains.namePair c d)
        ++ [outlet a dir z]
      have view : visible a c d dir keep y z qs = inlet a dir y :: tail := rfl
      by_cases m : i ∈ keep
      · have hide : visible a c d dir keep x z (l::qs) = inlet a dir x :: tail := by
          simp [visible,l,tail,Segment.openAt,m]
        rw [hide] at size
        have len : (visible a c d dir keep y z qs).length = (b :: (Times.flip b) :: bs).length := by
          rw [view]
          exact size
        obtain ⟨cs,ok⟩ := ih (.next b rest) len
        have first : (inlet a dir y,b) ∈ cs := ok.seen (.head _)
        refine ⟨block a dir x b ++ cs,prepend ok ?_ (fun _ => bridge face e first) ?_⟩
        · rw [hide]
          exact size
        · rw [hide,List.zip_cons_cons]
          intro v hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact .head _
          · exact List.mem_append_right _ (ok.seen (.tail _ hv))
      · have openStep : visible a c d dir keep x z (l::qs) =
            inlet a dir x :: outlet a dir x :: visible a c d dir keep y z qs := by
          have t : Segment.openAt keep l = true := decide_eq_true m
          rw [visible,List.filter_cons_of_pos t,List.flatMap_cons,show Domains.namePair c d l =
            [outlet a dir x,inlet a dir y] from at_link face e]
          rfl
        rw [openStep] at size
        obtain ⟨cs,ok⟩ := ih rest (by simpa using size)
        refine ⟨block a dir x b ++ cs,prepend ok ?_ (fun u => (m u).elim) ?_⟩
        · rw [openStep]
          exact size
        · rw [openStep,List.zip_cons_cons,List.zip_cons_cons]
          intro v hv
          rcases List.mem_cons.mp hv with rfl|u
          · exact .head _
          rcases List.mem_cons.mp u with rfl|u
          · exact .tail _ (.head _)
          · exact .tail _ (.tail _ (ok.seen u))

private theorem interval {u : Interval}
    (face : Facing xs ys past d live dir)
    (path : StringOf (Dependencies.input xs ys past d) live u.start u.finish u.steps)
    (f : Instructions) (R : Nat) (g : Guide p) (nd : p.pieces.flatten.Nodup)
    (base ws : List Wheel) (v : State) (eq : arrows p (Windows.strip ws v) = keep) :
    let b := Dependencies.input xs ys past d
    let s := localize b R (f.segment b u)
    let a := active xs ys past
    let c := residual ys xs
    ∃ cs, Good a c keep u.vertices (u.steps.map Link.blue) (Domains.flags a c d dir keep s)
      ((Domains.readings ((s.wiring g nd).entries base ws) v).map (Times.red v)) cs := by
  intro b s a c
  have view : Domains.flags a c d dir keep s = visible a c d dir keep u.start u.finish u.steps := by
    have e : s.links = u.steps := f.links b u
    rw [Domains.flags,Segment.boundaries_eq,e]
    change inlet a dir (front u.steps u.finish) :: _ = _
    rw [path.first]
    rfl
  rw [view]
  exact walk face path (Times.paired s g nd base ws v) (by rw [← view,List.length_map,Domains.width,Domains.active,eq])

private theorem combine {a c : Edges} {vs vs' js js' : List Nat}
    {fs fs' : Word} {bs bs' : List Color} {cs cs' : Paint}
    (left : Good a c keep vs js fs bs cs) (right : Good a c keep vs' js' fs' bs' cs') :
    Good a c keep (vs ++ vs') (js ++ js') (fs ++ fs') (bs ++ bs') (cs ++ cs') := by
  have l := (List.sublist_append_left cs cs').subset
  have h := (List.sublist_append_right cs cs').subset
  refine ⟨by rw [List.length_append,List.length_append,left.size,right.size],?_,?_,?_,?_⟩
  · rw [List.map_append,List.flatMap_append]
    exact left.names.append right.names
  · intro j m
    rcases List.mem_append.mp m with u|u
    · exact extend (left.cells j u) l
    · exact extend (right.cells j u) h
  · intro j m kept
    rcases List.mem_append.mp m with u|u
    · exact extend (left.links j u kept) l
    · exact extend (right.links j u kept) h
  · rw [List.zip_append left.size]
    intro z m
    rcases List.mem_append.mp m with u|u
    · exact l (left.seen u)
    · exact h (right.seen u)

private theorem paint (face : Facing xs ys past d live dir)
    (paths : ∀ u ∈ us, Whole (Dependencies.input xs ys past d) live u)
    (f : Instructions) (R : Nat) (g : Guide p) (nd : p.pieces.flatten.Nodup)
    (base ws : List Wheel) (v : State) (eq : arrows p (Windows.strip ws v) = keep) :
    let b := Dependencies.input xs ys past d
    let ss := (us.map (f.segment b)).map (localize b R)
    let a := active xs ys past
    let c := residual ys xs
    ∃ cs, Good a c keep (us.flatMap Interval.vertices) ((us.flatMap Interval.steps).map Link.blue)
      (ss.flatMap (Domains.flags a c d dir keep))
      ((Domains.readings (Windows.install (cables g nd ss) base ws) v).map (Times.red v)) cs := by
  induction us with
  | nil => exact ⟨[],rfl,.nil,by simp,by simp,fun _ m => m⟩
  | cons u us ih =>
    obtain ⟨cs,left⟩ := interval face (paths u (.head _)).walk f R g nd base ws v eq
    obtain ⟨ds,right⟩ := ih (fun s m => paths s (.tail _ m))
    let b := Dependencies.input xs ys past d
    let ss := (us.map (f.segment b)).map (localize b R)
    let s := localize b R (f.segment b u)
    have split : Domains.readings (Windows.install (cables g nd (s::ss)) base ws) v =
        Domains.readings ((s.wiring g nd).entries base ws) v ++
        Domains.readings (Windows.install (cables g nd ss) base ws) v := List.filterMap_append
    dsimp only
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_cons,List.map_cons,
      List.flatMap_cons,split,List.map_append]
    exact ⟨_,combine left right⟩

private def pick (cs : Paint) (x : Int) : Color :=
  (cs.lookup x).getD (false,false,0)

private theorem picked_color {cs : Paint} (nd : (cs.map Prod.fst).Nodup)
    {x : Int} {c : Color} (m : (x,c) ∈ cs) : pick cs x = c := by
  induction cs with
  | nil => contradiction
  | cons p ps ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp m with rfl|u
    · simp [pick]
    · have ne : x ≠ p.1 := fun e => nd.1 (List.mem_map.mpr ⟨_,u,e⟩)
      obtain ⟨y,q⟩ := p
      have off : (x == y) = false := beq_eq_false_iff_ne.mpr ne
      simpa [pick,List.lookup,off] using ih nd.2 u

private theorem opposite {cs : Paint} (nd : (cs.map Prod.fst).Nodup)
    {e : Cut} (t : Contrast cs e) : pick cs e.2 = Times.flip (pick cs (-e.1)) := by
  obtain ⟨_,l,r⟩ := t
  rw [picked_color nd l,picked_color nd r]

private theorem at_index {es : Edges} {e : Cut} (m : e ∈ es) :
    ∃ j ∈ ids es, atCut es j = e := by
  obtain ⟨j,lt,rfl⟩ := List.getElem_of_mem m
  exact ⟨j,List.mem_range.mpr lt,by simp [atCut,List.getD_eq_getElem?_getD,lt]⟩

/-- Read the signed input roles and their shifted time together. The
auxiliary map is single valued because the active physical ports are
distinct and the red vertices partition the interval walks. -/
theorem both (w : Work r part q W) (mem : i ∈ p.trials w.trials)
    (face : Facing xs ys past d (available p) dir)
    (nd : ((active xs ys past).flatMap ports).Nodup) :
    ∃ color : Int → Color,
      (∀ e ∈ active xs ys past ++ picked xs ys (p.kept w.trials i),
        color e.2 = Times.flip (color (-e.1))) ∧
      ∀ z t, (z,t) ∈ (Domains.domain w (active xs ys past) (residual ys xs) d dir i).zip
        (Domains.readings (eventsFor w) (w.stateAt i)) → color z = Times.red (w.stateAt i) t := by
  let a := active xs ys past
  let c := residual ys xs
  let u := p.kept w.trials i
  have v : (us.flatMap Interval.vertices).Perm (ids a) := by
    simpa [Dependencies.input,sites,ids,a] using part.vertices
  have links := IdealRows.labels part r.ok (List.filter_sublist.nodup r.distinct) r.present
  have sub : u ⊆ available p := by
    unfold u
    rw [← Thinning.selected w mem]
    exact (selected_sub _ _).subset
  obtain ⟨cs,ok⟩ := paint face part.paths w.f q.R r.guide r.distinct
    (extra p ++ axes p) _ (w.stateAt i) (Domains.selected_view w mem)
  have names := ok.names.trans (v.flatMap_right (endsAt a))
  rw [ends_at_ids] at names
  have unique := names.symm.nodup nd
  refine ⟨pick cs,?_,?_⟩
  · intro e m
    apply opposite unique
    rcases List.mem_append.mp m with l|t
    · obtain ⟨j,mj,rfl⟩ := at_index l
      exact ok.cells _ (v.symm.subset mj)
    · obtain ⟨j,mj,rfl⟩ := List.mem_map.mp t
      exact ok.links _ (links.symm.subset (sub mj)) mj
  · intro z t hit
    apply picked_color unique
    apply ok.seen
    rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨(z,t),hit,rfl⟩

theorem colored (w : Work r part q W) (mem : i ∈ p.trials w.trials)
    (face : Facing xs ys past d (available p) dir)
    (nd : ((active xs ys past).flatMap ports).Nodup) :
    ∃ color : Int → Bool,
      (∀ e ∈ active xs ys past ++ picked xs ys (p.kept w.trials i), color (-e.1) ≠ color e.2) ∧
      ∀ z t, (z,t) ∈ (Domains.domain w (active xs ys past) (residual ys xs) d dir i).zip
        (Domains.readings (eventsFor w) (w.stateAt i)) → color z = t.timed.slot.p := by
  obtain ⟨paint,flip,hit⟩ := both w mem face nd
  refine ⟨fun x => (paint x).1,?_,fun z t m => congrArg Prod.fst (hit z t m)⟩
  intro e m
  simp [flip e m,Times.flip]

theorem stamped (w : Work r part q W) (mem : i ∈ p.trials w.trials)
    (face : Facing xs ys past d (available p) dir)
    (nd : ((active xs ys past).flatMap ports).Nodup) :
    ∃ stamp : Int → Bool × Nat,
      (∀ e ∈ active xs ys past ++ picked xs ys (p.kept w.trials i), stamp (-e.1) = stamp e.2) ∧
      ∀ z t, (z,t) ∈ (Domains.domain w (active xs ys past) (residual ys xs) d dir i).zip
        (Domains.readings (eventsFor w) (w.stateAt i)) →
        stamp z = (t.timed.slot.early,w.stateAt i t.input + t.timed.shift) := by
  obtain ⟨paint,flip,hit⟩ := both w mem face nd
  exact ⟨fun x => (paint x).2,fun e m => (congrArg Prod.snd (flip e m)).symm,
    fun z t m => congrArg Prod.snd (hit z t m)⟩

end BurntLimit.Rate.RedPaint
