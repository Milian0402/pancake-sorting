import rate.BoundaryRoles

/-!
Build the actual clock input from a physical partition, the target
phases and the local policy. Window bounds, paired labels, the budget
for missing ends, job multiplicities and probes are consequences.
Legality of the local choice of directions and execution order for
the resulting trial is a separate question.
-/
namespace BurntLimit.Rate

open Assembly Wiring Timing Incidences Phases Trimming Clocks Dependencies FinalSteps
open scoped Classical

variable {n h i j W A : Nat} {xs ys : List Int} {past : List Phase}
    {disp : List Phase → Display} {ps : List Piece} {bad : Nat → Bool}
    {d : Display} {p : Pool xs.length h} {us : List Interval} {dir : Nat → Bool}

/-- The first cut of a phase pair contributes an input when the
phase's chosen presentation visits it first, an output otherwise. -/
noncomputable def phasePort (disp : List Phase → Display) :
    List Phase → Nat → Balance.Port
  | [], _ => ⟨0,false⟩
  | p :: tail, i =>
    if hit : ∃ r ∈ p.pairs, r.a.1 = i then
      let r := hit.choose
      ⟨tail.length, if PhaseRows.Preferred (disp tail) p.turn p.style r.a r.b
                    then false else true⟩
    else phasePort disp tail i

theorem window_bound (disp : List Phase → Display) (past : List Phase) (i : Nat) :
    (phasePort disp past i).win ≤ past.length := by
  induction past with
  | nil => exact Nat.le_refl _
  | cons p tail ih =>
    rw [phasePort,List.length_cons]
    split
    · exact Nat.le_succ _
    · exact Nat.le_succ_of_le ih

structure Policy (h : Nat) where
  order : List Nat → Nat → List Nat
  sign : List Nat → Nat → Bool
  scene : State → Venue h
  follow : State → Nat → Bool → List Nat

noncomputable def instructions (xs ys : List Int) (disp : List Phase → Display) (past : List Phase)
    (dir : Nat → Bool) (plan : Policy h) : Instructions where
  left i := encode xs ys past (inlet (active xs ys past) dir i)
  right i := encode xs ys past (outlet (active xs ys past) dir i)
  color := phasePort disp past
  order selected x := (plan.order selected x).take (componentSize h)
  sign := plan.sign

theorem instruction_bounds (plan : Policy h) (selected : List Nat) (x : Nat) :
    ((instructions xs ys disp past dir plan).order selected x).length ≤ (clocks h).K :=
  by simp [instructions,clocks,Nat.min_le_left]

theorem instruction_labels (plan : Policy h) :
    us.flatMap (instructions xs ys disp past dir plan).labels =
    (us.flatMap (intervalEnds (active xs ys past) dir)).map (encode xs ys past) := by
  rw [List.map_flatMap]
  rfl

theorem tips_unique (vx : Valid xs) (vy : Valid ys)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (stat : Static (Dependencies.input xs ys past (disp past)) p)
    (face : Facing xs ys past (disp past) (available p) dir)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (blue : Targets xs.length past) (plan : Policy h) :
    (us.flatMap (instructions xs ys disp past dir plan).labels).Nodup := by
  have nd : (available p).Nodup := List.filter_sublist.nodup pre.distinct
  have perm := boundaries face part stat nd rfl
  have intervalEnds := (List.nodup_append.mp (perm.nodup (active_distinct vx vy pre))).1
  rw [instruction_labels]
  exact List.Pairwise.map _ (fun _ _ ne eq => ne (encode_injective blue eq)) intervalEnds

def unmatched (past : List Phase) (us : List Interval) (f : Instructions) :=
  (us.flatMap f.labels).filter (fun x => x ∉ names (targetIds past))

theorem tips_paired (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (stat : Static (Dependencies.input xs ys past (disp past)) p)
    (face : Facing xs ys past (disp past) (available p) dir)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (blue : Targets xs.length past) (plan : Policy h) :
    let f := instructions xs ys disp past dir plan
    (us.flatMap f.labels).Perm (names (targetIds past) ++ unmatched past us f) := by
  exact Tally.remove_reserved (tips_unique vx vy pre stat face part blue plan)
    (targetIds_unique blue) (by rw [instruction_labels]; exact listed vx vy labels pre stat face part blue)

theorem tips_limit (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (stat : Static (Dependencies.input xs ys past (disp past)) p)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    {f : Instructions}
    (paired : (us.flatMap f.labels).Perm (names (targetIds past) ++ unmatched past us f))
    (hp : 0 < h) (hn : h ≤ xs.length) (enough : 24 ≤ W) :
    (unmatched past us f).length ≤ W*(xs.length/h) := by
  have len := paired.length_eq
  have count := ends_census vx vy labels pre stat part
  have rows : (targetIds past).length = p.F := by
    simp [targetIds,chosen,pre.pairs,countPairs,List.length_flatMap]
  have work : 2*us.length = 2*p.F + (unmatched past us f).length := by
    simpa [List.length_flatMap,Instructions.labels,names,List.map_const',List.sum_replicate_nat,
      rows,Nat.mul_comm] using len
  have splits := p.few_splits
  have quota := p.few_blocked
  have size := p.contracted
  have left := Nat.div_add_mod xs.length h
  have rest := Nat.mod_lt xs.length hp
  have pos := Nat.le_mul_of_pos_right h (Nat.div_pos hn hp)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ enough)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.mul_left_comm h 24]
  have eq : h*(unmatched past us f).length =
      2*(h*p.splits) + 2*(h*(p.pieces.flatten.filter p.blocked).length) := by
    rw [show (unmatched past us f).length = 2*p.splits +
      2*(p.pieces.flatten.filter p.blocked).length by omega,Nat.mul_add,Nat.mul_left_comm,
      Nat.mul_left_comm h 2]
  have := Nat.mul_le_mul_left h splits
  omega

/-- Use the same input-start key as the timing of the corresponding
pair of slots. Each late order is read only in the segment's region.
An early singleton gets its unshifted, independent start. -/
noncomputable def proposed (b : Board) (p : Pool n h) (us : List Interval) (f : Instructions)
    (v : State) (x : Nat) : Nat :=
  if has : ∃ t ∈ us, x ∈ t.vertices then
    let s := localize b (extent h) (f.segment b has.choose)
    let selected := s.view p v
    if x = has.choose.start ∧ (s.early selected).isSome then x
    else (s.lateOrder selected x).head?.getD x
  else x

variable {right : Nat → Bool}

noncomputable def assignedBooking (hh : 4 ≤ h)
    (r : Local (Dependencies.input xs ys past (disp past)) p ps right)
    (blue : Targets xs.length past) (us : List Interval)
    (dir : Nat → Bool) (plan : Policy h) (v : State) : Booking xs.length h :=
  let f := instructions xs ys disp past dir plan
  let b := Dependencies.input xs ys past (disp past)
  book hh r blue (plan.scene v) v (proposed b p us f v)

/-- All fields of Work for an arbitrary policy. The trial, charge
list, and columns refer to this same input. -/
noncomputable def compileClock (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length) (enough : 24 ≤ W)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (r : Local (Dependencies.input xs ys past (disp past)) p ps right)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (plan : Policy h) : Work r part (clocks h) W := by
  have size := labels.length_eq
  rw [List.length_map,List.length_map] at size
  have blue := physical_targets size.symm ne pre
  let dir := (facing r.ok).choose
  have face := (facing r.ok).choose_spec
  let f := instructions xs ys disp past dir plan
  have paired := tips_paired vx vy labels pre r.toStatic face part blue plan
  let loop := assignedBooking hh r blue us dir plan
  exact {
    f := f
    bounded := instruction_bounds plan
    unique := tips_unique vx vy pre r.toStatic face part blue plan
    rows := targetIds past
    missing := unmatched past us f
    paired := paired
    few := tips_limit vx vy labels pre r.toStatic part paired r.pos hn enough
    jobs := fun v => (loop v).jobs
    packed := fun v _ => (loop v).packed hh
    probes := fun v => (loop v).probes (plan.follow v)
    probed := fun v _ => (loop v).probed _
  }

/-- Only compatibility of the geometric policy with the actual
joined walks remains for this reduction. -/
def Works (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length) (budget : factor A ≤ W) : Prop :=
  let ds := Reassembly.readout xs ys
  ∀ past bad ps (p : Pool xs.length h),
    ∀ pre : Physical.Prepared xs ys ds h past bad ps p,
    Orientation.Execution xs ys past (Reassembly.target xs ys past) →
    ∀ r : Local (Dependencies.input xs ys past (ds past)) p ps
        (Dependencies.direction xs ys past (ds past)),
    ∀ us, ∀ part : Partition (Dependencies.input xs ys past (ds past)) (available p) us,
    ∃ plan : Policy h, ∀ i,
      let w := compileClock vx vy labels ne hh hn (W := W) (by unfold factor at budget; omega)
        pre r part plan
      let clock := w.clock (by unfold factor at budget; omega) hn
      Physical.Good ds ys past bad ps clock i →
      (∀ j, ∃ vs : List Nat, vs.length ≤ componentSize h ∧
        ∀ k, Connected (p.graph (p.kept w.trials i)) j k → k ∈ vs) →
      Provide xs ys past (p.kept w.trials i) (ds past) h clock.cells i A (w.fired i)

theorem connect_of_policy {vx : Valid xs} {vy : Valid ys}
    {labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)}
    {ne : ys ≠ []} {hh : 4 ≤ h} {hn : h ≤ xs.length} {budget : factor A ≤ W}
    (run : Works vx vy labels ne hh hn budget) :
    Connect xs ys (clocks h) A budget hn := by
  intro past bad ps p pre active r us part
  obtain ⟨plan,ok⟩ := run past bad ps p pre active r us part
  exact ⟨compileClock vx vy labels ne hh hn (by unfold factor at budget; omega)
    pre r part plan,ok⟩

def Policies : Prop :=
  ∃ (A W C : Nat) (budget : factor A ≤ W), 128 ≤ C ∧
    ∀ h : Nat, ∀ hh : 4 ≤ h, ∀ n : Nat, ∀ xs : List Int,
      ∀ perm : (xs.map Int.natAbs).Perm (List.range' 1 n),
      let N := n - commonCount xs (sorted n)
      n ≤ 4*N → C*h^3*(h.log2+1) ≤ N.log2.log2 →
        ∀ le : h ≤ xs.length, ∀ vy : Valid (sorted n),
        ∀ labels : (xs.map Int.natAbs).Perm ((sorted n).map Int.natAbs),
        ∀ ne : sorted n ≠ [], Works (valid_of_labels perm) vy labels ne hh le budget

theorem construction_of_policies (run : Policies) : Construction := by
  obtain ⟨A,W,C,budget,hc,policy⟩ := run
  refine fixed_construction budget hc ?_
  intro h hh n xs perm _ size room le
  have lab : ((sorted n).map Int.natAbs).Perm (List.range' 1 n) := by
    simp [sorted,List.map_map,Function.comp_def]
  have ne : sorted n ≠ [] := by
    have length := (perm.trans lab.symm).length_eq
    rw [List.length_map,List.length_map] at length
    intro e
    rw [e,List.length_nil] at length
    omega
  exact connect_of_policy (policy h hh n xs perm size room le (valid_of_labels lab)
    (perm.trans lab.symm) ne)

theorem rate_of_policies (run : Policies) : Cubic :=
  rate_of_plans (construction_of_policies run)

theorem limit_of_policies (run : Policies) : TendsToThreeHalves diameter :=
  limit_of_plans (construction_of_policies run)

private theorem phase_key {before tail : List Phase} {q : Phase} {t : Request}
    (nd : (targetIds (before ++ q :: tail)).Nodup) (m : t ∈ q.pairs)
    (disp : List Phase → Display) :
    phasePort disp (before ++ q :: tail) t.a.1 =
      ⟨tail.length, if PhaseRows.Preferred (disp tail) q.turn q.style t.a t.b
        then false else true⟩ := by
  induction before with
  | nil =>
    have h : ∃ r ∈ q.pairs, r.a.1 = t.a.1 := ⟨_,m,rfl⟩
    rw [List.nil_append,phasePort,dif_pos h]
    have nodup : (q.pairs.map (fun r => r.a.1)).Nodup := by
      unfold targetIds chosen at nd
      rw [List.nil_append,List.flatMap_cons,List.map_append,List.nodup_append] at nd
      exact nd.1
    rw [Tiles.Orbit.inject_names nodup h.choose_spec.1 m h.choose_spec.2]
  | cons a before ih =>
    rw [List.cons_append] at nd ⊢
    change ((a.pairs ++ chosen (before ++ q :: tail)).map (fun r => r.a.1)).Nodup at nd
    rw [List.map_append,List.nodup_append] at nd
    have mt : t ∈ chosen (before ++ q :: tail) := List.mem_flatMap.mpr
      ⟨q,List.mem_append_right _ (.head _),m⟩
    have no : ¬∃ r ∈ a.pairs, r.a.1 = t.a.1 := by
      rintro ⟨r,mr,e⟩
      exact nd.2.2 _ (List.mem_map_of_mem mr) _ (List.mem_map_of_mem mt) e
    rw [phasePort,dif_neg no]
    exact ih nd.2.1

theorem pair_direction {before tail : List Phase} {q : Phase} {t : Request}
    (eq : past = before ++ q :: tail)
    (blue : Targets xs.length past) (m : t ∈ q.pairs)
    (vy : Valid ys) (pre : Physical.Prepared xs ys disp h past bad ps p)
    (plan : Policy h) (dir : Nat → Bool) :
    let f := instructions xs ys disp past dir plan
    let row := PhaseRows.plan (disp tail) q t
    let out := PhaseRows.out (residual ys xs)
    f.port (encode xs ys past (-out (-row.headD 0))) = ⟨tail.length,false⟩ ∧
    f.port (encode xs ys past (-out (row.getLastD 0))) = ⟨tail.length,true⟩ := by
  have mt : t ∈ chosen past := List.mem_flatMap.mpr
    ⟨q,by rw [eq]; exact List.mem_append_right _ (.head _),m⟩
  have unique : (targetIds past).Nodup := by
    have short (ids : List Nat) : (ids.map (fun x => (x,false))).Sublist (names ids) := by
      induction ids with
      | nil => exact .slnil
      | cons i ids ih => exact List.Sublist.cons_cons _ (.cons _ ih)
    exact ((short _).nodup (targetIds_unique blue)).of_map _ (fun _ _ h e => h (by rw [e]))
  have port := phase_key (before := before) (tail := tail) (by rwa [← eq]) m disp
  rw [← eq] at port
  obtain ⟨a,b,_⟩ := blue_pair blue.unique mt
  have visible (s : Slot) (hit : s ∈ arms past) :
      encode xs ys past (-PhaseRows.out (residual ys xs) (-PhaseRows.name s)) = keyOf past s := by
    rw [← PhaseRows.name_opp,PhaseRows.output,Int.neg_neg]
    exact encode_arm vy pre hit
  have l := visible t.a (List.mem_flatMap.mpr ⟨_,mt,.head _⟩)
  have r := visible t.b (List.mem_flatMap.mpr ⟨_,mt,.tail _ (.head _)⟩)
  dsimp only [PhaseRows.plan]
  split <;> rename_i branch <;>
    simp [PhaseRows.visits,l,r,keyOf,a,b,t.distinct,Instructions.port,
      instructions,port,branch,Balance.Port.flip]

/-- Ends of an unpaired cut outside the selected intervals carry
one target job and opposite roles, even at a permanent exclusion. -/
theorem singleton_direction (vy : Valid ys)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (plan : Policy h) (dir : Nat → Bool)
    {j : Nat} (lt : j < xs.length) (free : j ∉ spent past)
    (valid : j ∈ ids (residual ys xs)) :
    let f := instructions xs ys disp past dir plan
    let l := encode xs ys past (endpoint (residual ys xs) (j,false))
    let r := encode xs ys past (endpoint (residual ys xs) (j,true))
    l.1 = j ∧ r.1 = j ∧ f.port r = (f.port l).flip := by
  intro f l r
  have a : l = (j,false) := encode_singleton vy pre lt free valid
  have b : r = (j,true) := encode_singleton vy pre lt free valid
  rw [a,b]
  exact ⟨rfl,rfl,rfl⟩

end BurntLimit.Rate
