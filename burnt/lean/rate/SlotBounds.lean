import rate.Domains

/-!
Every active reading of a compiled clock belongs to its finite grid.
The two starts use the actual wheels of that clock, and all intervening
incidences use one of the segment's two endpoint windows.
-/
namespace BurntLimit.Rate.Domains

open Centers.Projection Assembly Wiring Timing FinalSteps Clocks Readings Phases

variable {xs ys : Word} {h n i W : Nat} {ps : List Incidences.Piece} {p : Pool xs.length h}
    {board : Dependencies.Board} {right : Nat → Bool}
    {r : Wiring.Local board p ps right} {us : List Interval}
    {part : Partition board (available p) us} {q : Parameters h}
    {past : List Phase} {disp : List Phase → Display} {bad : Nat → Bool}

private theorem draw_below {ws : List Wheel} {v : State} {j J : Nat}
    (m : v ∈ draw ws) (f : ws.lookup j = some J) : v j < J := by
  induction ws generalizing v with
  | nil => contradiction
  | cons a ws ih =>
    obtain ⟨k,d⟩ := a
    obtain ⟨x,hx,t⟩ := List.mem_flatMap.mp m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp t
    by_cases e : j = k
    · subst k
      simp at f
      simpa [Clocks.put,f] using List.mem_range.mp hx
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr e] at f
      simpa [Clocks.put,e] using ih hu f

theorem trial_below {ws more : List Wheel} {i j J : Nat}
    (jp : 0 < J) (f : ws.lookup j = some J) : atTrial (ws ++ more) i j < J := by
  unfold atTrial
  cases e : (draw (ws ++ more))[i]? with
  | none => exact jp
  | some v =>
    exact draw_below (List.mem_of_getElem? e) (by rw [List.lookup_append,f]; rfl)

private theorem trace_windows {a b : Balance.Port} {x : Balance.World}
    (l : a.win ≤ n) (r : b.win ≤ n) :
    ∀ z ∈ Balance.trace a b x, z.q.win ≤ n := by
  have inside (a : Balance.Port) (m : a.win ≤ n) (ts : List (Bool × Bool)) :
      ∀ z ∈ Balance.late a b x.last ts, z.q.win ≤ n := by
    induction ts generalizing a with
    | nil => simp [Balance.late,m,r]
    | cons t ts ih =>
      obtain ⟨s,u⟩ := t
      simp only [Balance.late,List.mem_cons]
      rintro z (rfl|rfl|mz)
      · exact m
      · exact m
      · exact ih ⟨a.win,!u⟩ m z mz
  unfold Balance.trace
  cases x.trial.early with
  | none => exact inside _ l _
  | some s =>
    rintro z mz
    rcases List.mem_cons.mp mz with rfl|mz
    · exact l
    rcases List.mem_cons.mp mz with rfl|mz
    · exact l
    · exact inside _ l _ z mz

private theorem on_cable {z : Windows.Cable} {ticks base ws prior : List Wheel}
    {J K : Nat} {t : Visit} {keys : List Balance.Key}
    (jp : 0 < J) (good : Windows.Clocked z ticks J K)
    (l : z.path.a.win ≤ n) (r : z.path.b.win ≤ n)
    (range : ∀ b u, u ≤ n → (b,u) ∈ keys)
    (m : t ∈ readings (z.wire.entries base ws) (atTrial (ticks ++ prior) i)) :
    tick (atTrial (ticks ++ prior) i) t ∈ Readings.grid J K keys := by
  let v := atTrial (ticks ++ prior) i
  obtain ⟨e,he,hr⟩ := List.mem_filterMap.mp m
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  change z.wire.visitAt base ws j v = some t at hr
  unfold Windows.Wiring.visitAt at hr
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨_,f,g,d⟩ := good.2 j (List.mem_range.mp hj) (Windows.strip ws v)
    (Windows.world base ws z.path v).last
  apply Readings.member.mpr
  refine ⟨trial_below jp g,range _ _ (trace_windows l r s (List.mem_of_getElem? hs)),?_⟩
  exact Nat.add_lt_add_of_lt_of_le (trial_below jp f) d

theorem in_grid (w : Work r part q W)
    (bound : ∀ i, (w.f.color i).win ≤ n)
    (range : ∀ b u, u ≤ n → (b,u) ∈ q.keys)
    {t : Visit} (m : t ∈ readings (eventsFor w) (w.stateAt i)) :
    tick (w.stateAt i) t ∈ Readings.grid q.ticks q.K q.keys := by
  let ss := (us.map (w.f.segment board)).map (localize board q.R)
  let base := extra p ++ axes p
  let ws := corrections r.guide r.distinct ss
  let c := catalog p ss w.prior w.jobs
  have lay := r.layout (w.f.intervals r.toStatic part r.pos w.bounded w.unique) q.wide
  have valid := c.clocked r.guide r.distinct lay.tagged q.ticks q.K lay.orders
  obtain ⟨e,he,hr⟩ := List.mem_filterMap.mp m
  obtain ⟨z,hz,entry⟩ := List.mem_flatMap.mp he
  have port (x : Wiring.Name) : (w.f.port x).win ≤ n := by
    unfold Instructions.port
    split <;> exact bound x.1
  apply on_cable (base := base) (ws := ws) (prior := w.prior) (i := i)
    (Nat.succ_pos _) (valid z hz) _ _ range (List.mem_filterMap.mpr ⟨e,entry,hr⟩)
  · obtain ⟨s,ms,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ms
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ma
    exact port (w.f.left u.start)
  · obtain ⟨s,ms,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ms
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ma
    exact port (w.f.right u.finish)

/-- Every actual incidence lies in a board cell. Even the default state
outside the trial list is covered, since both starts then read zero. -/
theorem compiled_grid (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length) (enough : 24 ≤ W)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (plan : Policy h) (i : Nat) :
    let w := compileClock vx vy labels ne hh hn enough pre r part plan
    let q := Rate.clocks h
    ∀ t ∈ readings (eventsFor w) (w.stateAt i),
      tick (w.stateAt i) t ∈ Readings.grid q.ticks q.K q.keys := by
  intro w q t m
  exact in_grid w (n := 6*h)
    (fun j => Nat.le_trans (window_bound disp past j) pre.phases)
    (fun b u => (window_mem h b u).mpr) m

end BurntLimit.Rate.Domains
