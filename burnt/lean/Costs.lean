import Plans

/-!
Cost of both signed schedules for a trial of the physical clock.
The final hypothesis is geometric. It contains no visit count,
total packet cost, directed loss inequality or sorting distance.
-/
namespace BurntLimit.Payment
open Centers.Projection Tally Phases Incidences Assembly FinalSteps Wiring

variable {xs ys : Word} {h i W R L : Nat} {ps : List Piece} {keep : List Nat}
  {past : List Phase} {bad : Nat → Bool} {d : List Phase → Display}
  {p : Pool xs.length h} {board : Dependencies.Board}
  {right : Nat → Bool} {r : Local board p ps right} {us : List Interval}
  {part : Partition board (available p) us} {q : Parameters h}

/-- The two row inventories are given to the construction, including
the indices of the visits on the original words. -/
def Supply (xs ys : Word) (past : List Phase) (keep : List Nat) (display : Display)
    (h : Nat) (cols : Columns) (i R L : Nat) (fired : List Nat) : Prop :=
  ∀ (a : Roster (active xs ys past) (picked xs ys keep) h)
    (b : Roster (unpicked xs ys keep) (Incidences.installed xs ys past) h),
    a.initial = (IdealRows.changes xs ys past display h).map (atCut (active xs ys past)) →
    b.initial = (IdealRows.exterior xs ys).map (atCut (residual ys xs)) →
    a.out = PhaseRows.out (active xs ys past) → b.out = PhaseRows.out (residual ys xs) →
    Valid a.rows.flatten → Valid b.rows.flatten →
    (IdealRows.changes xs ys past display h ++ a.rows.flatten.map visitIndex).Perm
      (ids (active xs ys past)) →
    (keep ++ IdealRows.exterior xs ys ++ b.rows.flatten.map visitIndex).Perm
      (ids (residual ys xs)) →
    Nonempty (Plan xs ys a b (common xs ys) (size xs ys) cols i R L fired)

def minimum (h cells R L : Nat) :=
  max (Runs.start h R L (Runs.recordSize h R)) (threshold h (radius h) cells R L)

/-- Sort the chosen trial. The order and the physical coordinates of
the input and target refer to the same selection of cuts. -/
theorem payment (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ord : Positioned (d past)) (hp : 2 ≤ h) (le : h ≤ xs.length)
    (budget : 200 ≤ W) (large : minimum h q.cells R L ≤ xs.length)
    (pre : Physical.Prepared xs ys d h past bad ps p)
    (w : Work r part q W)
    (good : Physical.Good d ys past bad ps (w.clock (by omega) le) i)
    (supply : Supply xs ys past (p.kept w.trials i) (d past) h
      (w.clock (by omega) le).cells i R L (w.fired i)) :
    ∃ m, Path xs ys m ∧ 2*m ≤ 3*xs.length + allowance (16+W)*(xs.length/h) := by
  obtain ⟨big,room⟩ := Nat.max_le.mp large
  obtain ⟨a,b,ea,eb,oa,ob,va,vb⟩ := trial_rosters v u labels pre good ord hp
  have ok := good.contacts
  obtain ⟨plan⟩ := supply a b ea eb oa ob va vb
    (input_indices v u ok a ea oa) (goal_indices u ok b eb ob)
  exact settle v u labels (by omega) le budget room pre w good
    ⟨a,b,ea,eb,plan.pair (by omega) big (active_ports v u ok)
      (unpicked_ports u ok) (red_inventory v u ok) (blue_inventory v u ok)⟩

/-- The construction for one pair. Use the actual target
and the physically derived pruning graph. Plans are only needed for
trials passing the weighted estimate with small components. -/
def Build (xs ys : List Int) (q : Parameters h) (R L : Nat) (budget : 200 ≤ W)
    (hn : h ≤ xs.length) : Prop :=
  let ds := Reassembly.readout xs ys
  ∀ past bad ps (p : Pool xs.length h),
    Physical.Prepared xs ys ds h past bad ps p →
    Orientation.Execution xs ys past (Reassembly.target xs ys past) →
    ∀ r : Local (Dependencies.input xs ys past (ds past)) p ps
        (Dependencies.direction xs ys past (ds past)),
    ∀ us, ∀ part : Partition (Dependencies.input xs ys past (ds past)) (available p) us,
    ∃ w : Work r part q W, ∀ i,
      let clock := w.clock (by omega) hn
      Physical.Good ds ys past bad ps clock i →
      (∀ j, ∃ vs : List Nat, vs.length ≤ (h+2)^(h*h+h*h) * h ∧
        ∀ k, Trimming.Connected (p.graph (p.kept w.trials i)) j k → k ∈ vs) →
      Supply xs ys past (p.kept w.trials i) (ds past) h clock.cells i R L (w.fired i)

theorem route {q : Parameters h} {budget : 200 ≤ W} {hn : h ≤ xs.length}
    (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 4 ≤ h)
    (big : minimum h q.cells R L ≤ xs.length)
    (large : fluctuationThreshold h q.cells q.degree ≤ xs.length)
    (finish : Build xs ys q R L budget hn) :
    ∃ m, Path xs ys m ∧ 2*m ≤ 3*xs.length + allowance (16+W) * (xs.length/h) := by
  have pos : 0 < h := by omega
  obtain ⟨past,bad,ps,p,ready,run,_,coherent,small⟩ := Reassembly.prepare v u ne labels pos
  have r := physical_local v u ne labels (Reassembly.positioned u xs past) pos ready coherent
  obtain ⟨us,part⟩ := partitioned pos r.ok
  obtain ⟨w,install⟩ := finish past bad ps p ready run r us part
  obtain ⟨i,good⟩ := ready.choose (w.clock (by omega) hn) pos w.positive hn large
  exact payment v u labels (Reassembly.positioned u xs past) (by omega) hn budget big
    ready w good (install i good (small w.trials i good.mem))

/-- The uniform budget W is chosen before the accuracy h. All other
parameters can grow with h but are fixed before the input is given. -/
def LocalPlans : Prop :=
  ∃ (W : Nat) (budget : 200 ≤ W), ∀ h : Nat, 4 ≤ h →
    ∃ (q : Parameters h) (R L start : Nat), ∀ n : Nat, start ≤ n →
      ∀ xs : List Int, (xs.map Int.natAbs).Perm (List.range' 1 n) →
        commonCount xs (sorted n) + 3*n/4 < n →
        commonCount xs (negative n) + n/h < n →
        ∀ hn : h ≤ xs.length, Build xs (sorted n) q R L budget hn

theorem upper_of_plans (build : LocalPlans) : Upper diameter := by
  apply Physical.upper_of_routes
  obtain ⟨W,budget,build⟩ := build
  refine ⟨16+W,?_⟩
  intro h hh
  obtain ⟨q,R,L,start,finish⟩ := build h hh
  refine ⟨q.degree,q.cells,max start (minimum h q.cells R L),?_⟩
  intro n hn xs perm a b v u ne labels len large
  obtain ⟨hs,big⟩ := Nat.max_le.mp hn
  have eq := perm.length_eq
  rw [List.length_map,List.length_range'] at eq
  exact route v u ne labels hh (by rw [eq]; exact big) large (finish _ hs _ perm a b len)

/-- Conditional until the construction of the two schedules is complete. -/
theorem limit_of_plans (build : LocalPlans) : TendsToThreeHalves diameter :=
  limit_of_upper diameter sufficient_diameter (upper_of_plans build)

end BurntLimit.Payment
