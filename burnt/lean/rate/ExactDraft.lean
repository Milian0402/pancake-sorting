import rate.LocalTests

/-! Preserve every installed phase contact's two roles and its clock in the compiled draft. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Assembly Phases Wiring Timing FinalSteps Readings Clocks
namespace Schedule

variable {xs ys : Word} {h i W : Nat} {ps : List Piece} {keep fired : List Nat}
    {past : List Phase} {disp : List Phase → Display} {bad : Nat → Bool}
    {p : Pool xs.length h} {right : Nat → Bool} {us : List Interval}
    {r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right}
    {part : Partition (Dependencies.input xs ys past (disp past)) (available p) us}

def Sequence.Faithful {display : Display} {ws : List Wheel} {es : List End} {marks : Word}
    (s : Sequence xs ys past keep display h ws es i marks) (disp : List Phase → Display) : Prop :=
  ∀ u ∈ chosen past,
    let t := phasePort disp past u.a.1
    s.right.sign (endpoint (residual ys xs) u.a) = (!t.dir) ∧
    s.right.sign (endpoint (residual ys xs) u.b) = t.dir ∧
    ∃ tick < (clocks h).ticks,
      s.right.time (endpoint (residual ys xs) u.a) = Classes.blueRank h (t.win,tick) ∧
      s.right.time (endpoint (residual ys xs) u.b) = Classes.blueRank h (t.win,tick)

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)

/-- The catalog contains a target start for every physical target index,
even if that index has no active reading. -/
theorem target_tick (plan : Policy h) (i j : Nat) (lt : j < xs.length) :
    let w := compileClock vx vy labels ne hh hn enough pre r part plan
    w.stateAt i (Timing.target p j) < (clocks h).ticks := by
  intro w
  let board := Dependencies.input xs ys past (disp past)
  let ss := (us.map (w.f.segment board)).map (localize board (clocks h).R)
  let c := catalog p ss w.prior w.jobs
  have drawn : 0 < (draw w.prior).length := by
    have free := Windows.admissible p r.pos _ (Timing.separated p) r.distinct _
      (Timing.forced r.guide r.distinct ss)
    have corr : 0 < (draw (corrections r.guide r.distinct ss)).length :=
      Windows.positive _ _ (base_pos p r.pos) free
    change 0 < (draw ((corrections r.guide r.distinct ss ++ extra p) ++ axes p)).length
    rw [List.append_assoc,product_size]
    exact Nat.mul_pos corr (base_pos p r.pos)
  let v := (draw w.prior)[0]
  have size := labels.length_eq
  rw [List.length_map,List.length_map] at size
  let blue := physical_targets size.symm ne pre
  let b := assignedBooking hh r blue us (facing r.ok).choose plan v
  have member : b.job j ∈ w.jobs v :=
    List.mem_map_of_mem (List.mem_range.mpr (by omega : j < 2*xs.length))
  have key := c.used v (List.getElem_mem drawn) _ member
  simp only [Booking.job,Job.key,lt,decide_true,↓reduceIte] at key
  exact Domains.trial_below (ws := w.wheels) (more := w.prior) (i := i)
    (Nat.succ_pos _) (c.hit (clocks h).ticks _ key)

theorem compile_exact (ord : Positioned (disp past)) (plan : Policy h) (i : Nat) :
    let w := compileClock vx vy labels ne hh hn enough pre r part plan
    Physical.Good disp ys past bad ps (w.clock (Nat.le_trans (by decide : 10 ≤ 24) enough) hn) i →
    ∃ t : Draft w i, t.rows.Faithful disp := by
  intro w good
  obtain ⟨a,b,ea,eb,oa,ob,va,vb⟩ := trial_rosters vx vy labels pre good ord (by omega)
  have ia := input_indices vx vy good.contacts a ea oa
  have ib := goal_indices vy good.contacts b eb ob
  have face := (facing r.ok).choose_spec
  have nd := active_distinct vx vy pre
  obtain ⟨c,hc,m⟩ := RedPaint.colored w good.mem face nd
  obtain ⟨q,crosses,live,hidden⟩ :=
    Domains.compiled_blue_exact vx vy labels ne hh hn enough pre r part plan i good.mem
  let d := fun z => (q z).1
  let v := fun z => (q z).2
  have hd : Polarity.Crosses d (unpicked xs ys (p.kept w.trials i) ++ Incidences.installed xs ys past) := by
    intro e me
    simp [d,crosses e me,Times.flip]
  have hv : ∀ e ∈ unpicked xs ys (p.kept w.trials i) ++ Incidences.installed xs ys past,
      v (-e.1) = v e.2 := fun e me => (congrArg Prod.snd (crosses e me)).symm
  obtain ⟨u,hu,tu⟩ := RedPaint.stamped w good.mem face nd
  have gridOk := Domains.compiled_grid vx vy labels ne hh hn enough pre r part plan i
  let s : Rows w i := {
    a := a, b := b, ea := ea, eb := eb, oa := oa, ob := ob
    left := Ink.assign c hc m u hu (Classes.redRank h)
      (fun z t hit => congrArg (Classes.redRank h) (tu z t hit))
      (fun _ _ hit => (Classes.ranks (gridOk _ (List.of_mem_zip hit).2)).1)
    right := Ink.assign d hd (fun z t hit => congrArg Prod.fst (live z t hit)) v hv
      (Classes.blueRank h)
      (fun z t hit => congrArg (Classes.blueRank h) (congrArg Prod.snd (live z t hit)))
      (fun _ _ hit => (Classes.ranks (gridOk _ (List.of_mem_zip hit).2)).2)
  }
  have pm := Domains.partitioned w good.mem face
  have fresh := Domains.fresh nd pm
  have size := Domains.exact_length w good.mem (active xs ys past) (residual ys xs)
    (disp past) (facing r.ok).choose
  have distinct : (s.names (w.fired i)).Nodup := by
    have inventory := Rate.inventory (s.x (w.fired i)) (s.y (w.fired i))
      (red_inventory vx vy good.contacts)
    exact (List.nodup_append.mp (inventory.nodup (distinct_faces vx))).2.1
  refine ⟨⟨s,s.bind pm fresh distinct size gridOk,?_,?_⟩,?_⟩
  · exact Thinning.inputOwners vx vy labels ne hh hn enough pre r part plan good.mem
      (a := a) va oa ia (Polarity.direction a.out c)
  · exact Thinning.targetOwners (b := b) vy pre.trace vb ob ib (w.fired i)
      (Polarity.direction b.out d)
  · intro j mj t
    obtain ⟨ha,hb⟩ := hidden _ mj
    have length := labels.length_eq
    rw [List.length_map,List.length_map] at length
    have targets := physical_targets length.symm ne pre
    have lt : j.a.1 < xs.length :=
      List.mem_range.mp (targets.inside (List.mem_flatMap.mpr ⟨_,mj,.head _⟩))
    let k := w.stateAt i (Timing.target p j.a.1)
    have small : k < (clocks h).ticks :=
      target_tick vx vy labels ne hh hn pre r part plan i _ lt
    have window : t.win ≤ 6*h := Nat.le_trans (window_bound _ _ _) pre.phases
    have cap : Classes.blueRank h (t.win,k) ≤ (clocks h).cells := by
      apply Nat.le_trans _ (Classes.widths h).2
      have lim := Nat.mul_le_mul_right (clocks h).ticks (Nat.succ_le_succ window)
      rw [Nat.succ_mul,Nat.succ_eq_add_one] at lim
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt small) _) lim
    refine ⟨congrArg Prod.fst ha,congrArg Prod.fst hb,k,small,?_,?_⟩
    · change min (Classes.blueRank h (q _).2) (clocks h).cells = _
      rw [ha]
      exact Nat.min_eq_left cap
    · change min (Classes.blueRank h (q _).2) (clocks h).cells = _
      rw [hb]
      exact Nat.min_eq_left cap

end Schedule
end BurntLimit.Rate
