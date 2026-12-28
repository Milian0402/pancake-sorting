import rate.OverlapPolicy

/-!
Physical interpretation of a continuation probe. At the start of
a target tick, a continuation crosses the other port of an item,
then either a pending cut or an already installed phase contact.
-/
namespace BurntLimit.Rate.Overlap
open Assembly Wiring Timing FinalSteps Clocks Phases Incidences
open Centers.Projection Batching Tally Ledger Splices Payment

variable {xs ys : Word} {h n i j x y : Nat} {ps : List Piece} {p : Pool n h}
    {past : List Phase} {dir : Nat → Bool} {us : List Interval}
    {disp : List Phase → Display} {keep : List Nat} {bad : Nat → Bool}
    {v : State} {s t u : Slot} {clock : Nat → Nat × Nat}

private theorem unique {a b : Request} {rs : List Request} {i : Nat}
    (nd : (rs.flatMap Phases.cuts).Nodup) (ma : a ∈ rs) (mb : b ∈ rs)
    (l : i ∈ Phases.cuts a) (r : i ∈ Phases.cuts b) : a = b := by
  induction rs with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp ma with rfl|u
    · rcases List.mem_cons.mp mb with rfl|v
      · rfl
      · exact False.elim (nd.2.2 i l i (List.mem_flatMap.mpr ⟨_,v,r⟩) rfl)
    rcases List.mem_cons.mp mb with rfl|v
    · exact False.elim (nd.2.2 i r i (List.mem_flatMap.mpr ⟨_,u,l⟩) rfl)
    · exact ih nd.2.1 u v

private theorem mate_pair (blue : Targets n past) {a : Request} (m : a ∈ chosen past)
    (e : (t = a.a ∧ u = a.b) ∨ (t = a.b ∧ u = a.a)) :
    partnerSlot past t = some u := by
  have hits : t = a.a ∨ t = a.b := e.imp And.left And.left
  have cut {q : Request} (h : t = q.a ∨ t = q.b) : t.1 ∈ Phases.cuts q := by
    rcases h with l|l <;> simp [Phases.cuts,l]
  have ne : a.b ≠ a.a := by
    intro eq
    have nd := (List.pairwise_flatMap.mp blue.unique).1 a m
    simp [Phases.cuts,eq] at nd
  unfold partnerSlot
  cases h : (chosen past).find? _ with
  | none => exact False.elim ((List.find?_eq_none.mp h) a m (decide_eq_true hits))
  | some q =>
    have eq := unique blue.unique m (List.mem_of_find?_eq_some h)
      (cut hits) (cut (of_decide_eq_true (List.find?_some (p := fun r : Request => decide (t = r.a ∨ t = r.b)) h)))
    subst q
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ne]

/-- t is the other port of the physical item at s, and u is reached
by crossing its incident edge. -/
structure Step (xs ys : Word) (past : List Phase) (keep : List Nat)
    (clock : Nat → Nat × Nat) (start : Nat) (s t u : Slot) : Prop where
  other : mate (labels xs ys keep) (endpoint (residual ys xs) s) =
    some (endpoint (residual ys xs) t)
  index : t.1 ∈ ids (residual ys xs)
  pending : t.1 ∉ IdealRows.exterior xs ys
  linked : if earlier (clock (ownerBlue (chosen past) t.1)) (clock start) then
      ∃ r ∈ chosen past, (t = r.a ∧ u = r.b) ∨ (t = r.b ∧ u = r.a)
    else u = across t

theorem Step.read (e : Step xs ys past keep clock i s t u)
    (vy : Valid ys) (blue : Targets n past) :
    advance xs ys past keep clock i s = some (ownerBlue (chosen past) t.1,u) := by
  have nd := (List.nodup_append.mp (unique_ports vy xs)).2.1
  have look := lookup_complete nd (List.Subset.refl _) e.index
  have choice := e.linked
  simp only [advance,e.other,Option.bind_eq_bind,Option.bind_some,look,if_neg e.pending]
  split at choice
  · rename_i earlier'
    obtain ⟨a,m,ends⟩ := choice
    rw [if_pos earlier',mate_pair blue m ends]
    rfl
  · rw [if_neg (by assumption),choice]

inductive Passage (xs ys : Word) (past : List Phase) (keep : List Nat)
    (clock : Nat → Nat × Nat) (start : Nat) : Slot → Slot → List Nat → Prop
  | stop (s : Slot) : Passage xs ys past keep clock start s s []
  | next {s t u z : Slot} {is : List Nat} (e : Step xs ys past keep clock start s t u)
      (rest : Passage xs ys past keep clock start u z is) :
      Passage xs ys past keep clock start s z (t.1::is)

variable {is : List Nat}

theorem Passage.traced (path : Passage xs ys past keep clock i s u is)
    (vy : Valid ys) (blue : Targets n past) (k : Nat) (room : k ≤ is.length) :
    trail (advance xs ys past keep clock i) k s =
      (is.take k).map (ownerBlue (chosen past)) := by
  induction path generalizing k with
  | stop => cases k with
    | zero => rfl
    | succ k => simp at room
  | next e _ ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [trail,e.read vy blue]
      simp only [List.take_succ_cons,List.map_cons,ih k (Nat.le_of_succ_le_succ room)]

theorem Passage.within (path : Passage xs ys past keep clock i s u is) :
    is ⊆ ids (residual ys xs) := by
  induction path with
  | stop => simp
  | next e _ ih =>
    intro j mj
    rcases List.mem_cons.mp mj with rfl|v
    · exact e.index
    · exact ih v

theorem twice (blue : Targets n past) (nd : is.Nodup) (j : Nat) :
    (is.map (ownerBlue (chosen past))).count j ≤ 2 := by
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  apply subset_length (ys := [j,partner (chosen past) j]) (List.filter_sublist.nodup nd)
  intro x mx
  have eq : ownerBlue (chosen past) x = j := beq_iff_eq.mp (List.mem_filter.mp mx).2
  rcases blue_member blue.unique x with f | ⟨f,_⟩
  · rw [← eq,f]
    exact .head _
  · rw [← eq,f]
    exact .tail _ (.head _)

noncomputable def clockAt (xs ys : Word) (disp : List Phase → Display) (past : List Phase)
    (p : Pool xs.length h) (us : List Interval) (dir : Nat → Bool) (v : State) (x : Nat) :=
  (window xs ys disp past us dir x,v (Timing.target p x))

section Clock

variable {p : Pool xs.length h} {W : Nat} {b : Dependencies.Board} {right : Nat → Bool}
    {r : Wiring.Local b p ps right} {part : Partition b (available p) us}
    {q : Parameters h} {probe : Booking xs.length h}

/-- A simple physical continuation of a surviving cut, through edges
whose rows survive, is short. No independence assumption on the visits
of the continuation is needed. -/
theorem continuation (w : Work r part q W)
    (probes : w.probeList i = probe.probes (follow xs ys disp past p us dir v))
    (owners : ∀ j < xs.length, probe.owner j = ownerBlue (chosen past) j)
    (vy : Valid ys) (blue : Targets xs.length past)
    (limit : (residual ys xs).length ≤ xs.length)
    (start : s.1 < xs.length) (live : ownerBlue (chosen past) s.1 ∉ w.fired i)
    (path : Passage xs ys past (arrows p v) (clockAt xs ys disp past p us dir v)
      (ownerBlue (chosen past) s.1) s u is)
    (simple : is.Nodup) (clear : ∀ y ∈ is, ownerBlue (chosen past) y ∉ w.fired i) :
    is.length < 2*(h*h) := by
  apply Nat.lt_of_not_ge
  intro long
  have eq : follow xs ys disp past p us dir v s.1 s.2 =
      (is.take (2*(h*h))).map (ownerBlue (chosen past)) :=
    path.traced vy blue _ long
  have avoid : probe.owner s.1 ∉ w.fired i := by rwa [owners _ start]
  have lt : probe.owner s.1 < xs.length := by rw [owners _ start];exact blue.bound _ start
  have brief : (follow xs ys disp past p us dir v s.1 s.2).length < 2*(h*h) := by
    refine short w probes start lt avoid _ ?_ ?_ ?_
    · rw [eq]
      intro z m
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact blue.bound _ (Nat.lt_of_lt_of_le
        (List.mem_range.mp (path.within (List.mem_of_mem_take mx))) limit)
    · rw [eq]
      exact twice blue ((List.take_sublist _ _).nodup simple)
    · rw [eq]
      intro z m
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact clear _ (List.mem_of_mem_take mx)
  rw [eq,List.length_map,List.length_take,Nat.min_eq_left long] at brief
  exact Nat.lt_irrefl _ brief

end Clock

def atPost (xs ys : Word) (keep : List Nat) (s : Slot) :=
  post (labels xs ys keep) (endpoint (residual ys xs) s)

private theorem side (es : Edges) (s : Slot) : endpoint es s ∈ endsAt es s.1 := by
  cases h : s.2 <;> simp [endsAt,endpoint,ports,h]

private theorem present (vy : Valid ys)
    (ok : Admissible xs ys disp h past bad ps keep)
    (ctx : t.1 ∈ ids (residual ys xs))
    (seen : endpoint (residual ys xs) t ∈ labels xs ys keep) :
    atCut (residual ys xs) t.1 ∈ unpicked xs ys keep := by
  let c := residual ys xs
  have e : atCut c t.1 ∈ c := by
    have lt : t.1 < c.length := List.mem_range.mp ctx
    simp [atCut,List.getD_eq_getElem?_getD,lt]
  rcases List.mem_append.mp ((blue_perm vy ok).subset e) with taken|used
  · have pm := (blue_perm vy ok).flatMap_right ports
    rw [List.flatMap_append] at pm
    have nd := pm.nodup (List.nodup_append.mp (unique_ports vy xs)).2.1
    exact False.elim ((List.nodup_append.mp nd).2.2 _
      (List.mem_flatMap.mpr ⟨_,taken,side c t⟩) _ seen rfl)
  · exact used

private theorem arm_seen (vy : Valid ys)
    (ok : Admissible xs ys disp h past bad ps keep)
    {r : Request} (m : r ∈ chosen past) (h : u = r.a ∨ u = r.b) :
    endpoint (residual ys xs) u ∈ labels xs ys keep := by
  have fresh := (ok.trace.fresh (on_live xs ys)).2
  rw [← spent_eq] at fresh
  have used : u.1 ∈ ids (residual ys xs) :=
    (List.mem_filter.mp (fresh (List.mem_flatMap.mpr
      ⟨r,m,by rcases h with rfl|rfl <;> simp [Phases.cuts]⟩))).1
  have pm := (blue_perm vy ok).flatMap_right ports
  rw [List.flatMap_append] at pm
  have all : endpoint (residual ys xs) u ∈ (residual ys xs).flatMap ports := by
    rw [← ends_at_ids]
    exact List.mem_flatMap.mpr ⟨_,used,side _ _⟩
  apply (List.mem_append.mp (pm.subset all)).resolve_left
  intro t
  have nd := ok.matching
  rw [List.flatMap_append] at nd
  have z : endpoint (residual ys xs) u ∈ (installed xs ys past).flatMap ports := by
    refine List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem m,?_⟩
    rcases h with rfl|rfl <;> simp [ports,contact]
  exact (List.nodup_append.mp nd).2.2 _ z _ t rfl

theorem Step.moves (e : Step xs ys past keep clock i s t u)
    (vx : Valid xs) (vy : Valid ys) (hh : 4 ≤ h)
    (ok : Admissible xs ys disp h past bad ps keep) :
    atPost xs ys keep u ∈ (station vx vy hh past keep).neighbors (atPost xs ys keep s) := by
  let c := residual ys xs
  have other := mate_post (ds := labels xs ys keep) (unpicked_ports vy ok) e.other
  have flip {z w} (near : z ∈ (station vx vy hh past keep).neighbors w) :
      w ∈ (station vx vy hh past keep).neighbors z :=
    (station vx vy hh past keep).symmetric _ _ near
  unfold atPost
  rw [other.2.2]
  have link := e.linked
  split at link
  · obtain ⟨r,m,l⟩ := link
    have a := arm_seen vy ok m (u := r.a) (.inl rfl)
    have b := arm_seen vy ok m (u := r.b) (.inr rfl)
    have edge : contact c r ∈ installed xs ys past := List.mem_map_of_mem m
    have near := crosses vx vy hh (keep := keep) (.inr ⟨ok.red edge,edge⟩)
      (by simpa [contact,c] using a) b
    simp only [contact,Int.neg_neg] at near
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact near
    · exact flip near
  · rw [link]
    have used := present vy ok e.index other.2.1
    have near := crosses vx vy hh (keep := keep) (past := past) (.inl (List.mem_filter.mp used).1)
      (List.mem_flatMap.mpr ⟨_,used,.head _⟩)
      (List.mem_flatMap.mpr ⟨_,used,.tail _ (.head _)⟩)
    cases h : t.2
    · simpa only [across,endpoint,h,Bool.not_false,Bool.false_eq_true,↓reduceIte] using near
    · simpa only [across,endpoint,h,Bool.not_true,Bool.false_eq_true,↓reduceIte] using flip near

theorem Passage.reaches (path : Passage xs ys past keep clock i s u is)
    (vx : Valid xs) (vy : Valid ys) (hh : 4 ≤ h)
    (ok : Admissible xs ys disp h past bad ps keep)
    {k : Nat} (room : is.length ≤ k) :
    atPost xs ys keep u ∈ (station vx vy hh past keep).region k (atPost xs ys keep s) := by
  induction path generalizing k with
  | stop => exact Venue.center _ _ _
  | next e _ ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Venue.region]
      exact List.mem_flatMap.mpr ⟨_,.tail _ (e.moves vx vy hh ok),
        ih (Nat.le_of_succ_le_succ room)⟩

section Clock
variable {p : Pool xs.length h} {W : Nat} {b : Dependencies.Board} {right : Nat → Bool}
    {r : Wiring.Local b p ps right} {part : Partition b (available p) us}
    {q : Parameters h} {probe jobs : Booking xs.length h}

/-- A physical path between distinct surviving target jobs cannot
connect them at the same tick. The two endpoint slots belong to the
visited cuts, and the intervening edges must survive as well. -/
theorem apart (w : Work r part q W)
    (vx : Valid xs) (vy : Valid ys) (hh : 4 ≤ h)
    (planned : w.jobList i = jobs.jobs)
    (actual : jobs.venue = station vx vy hh past (arrows p v))
    (ok : Admissible xs ys disp h past bad ps (arrows p v))
    (probes : w.probeList i = probe.probes (follow xs ys disp past p us dir v))
    (owners : ∀ j < xs.length, probe.owner j = ownerBlue (chosen past) j)
    (blue : Targets xs.length past) (limit : (residual ys xs).length ≤ xs.length)
    (ix : s.1 ∈ ids (residual ys xs)) (iy : u.1 ∈ ids (residual ys xs))
    (left : endpoint (residual ys xs) s ∈ labels xs ys (arrows p v))
    (right : endpoint (residual ys xs) u ∈ labels xs ys (arrows p v))
    (live : ownerBlue (chosen past) s.1 ∉ w.fired i)
    (liveCut : s.1 ∉ w.fired i)
    (path : Passage xs ys past (arrows p v) (clockAt xs ys disp past p us dir v)
      (ownerBlue (chosen past) s.1) s u is)
    (simple : is.Nodup) (clear : ∀ y ∈ is, ownerBlue (chosen past) y ∉ w.fired i)
    (ne : (jobs.job (jobs.owner s.1)).key p ≠ (jobs.job (jobs.owner u.1)).key p) :
    let a := (jobs.job (jobs.owner s.1)).key p
    let b := (jobs.job (jobs.owner u.1)).key p
    w.stateAt i a + q.K ≤ w.stateAt i b ∨ w.stateAt i b + q.K ≤ w.stateAt i a := by
  have sx := Nat.lt_of_lt_of_le (List.mem_range.mp ix) limit
  have sy := Nat.lt_of_lt_of_le (List.mem_range.mp iy) limit
  have brief := continuation w probes owners vy blue limit sx live path simple clear
  apply disjoint w planned liveCut (by omega) (by omega) ne
    (u := atPost xs ys (arrows p v) s) (z := atPost xs ys (arrows p v) u)
  · rw [actual]
    exact blue_post vx vy hh past sx ix (side _ _) left
  · rw [actual]
    exact blue_post vx vy hh past sy iy (side _ _) right
  · rw [actual]
    exact path.reaches vx vy hh ok (by unfold reachLength;rw [Nat.mul_assoc];omega)

end Clock

end BurntLimit.Rate.Overlap
