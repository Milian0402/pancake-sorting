import rate.Joining

/-!
Insert the quantitative two-walk estimate into the physical clock
argument. Keep the contracted size N in the leading term.
-/
namespace BurntLimit.Rate
open Centers.Projection Tally Payment Phases Incidences Assembly FinalSteps Wiring

variable {xs ys : Word} {h i W A : Nat} {ps : List Piece} {keep : List Nat}
  {past : List Phase} {bad : Nat → Bool} {d : List Phase → Display}
  {p : Pool xs.length h} {board : Dependencies.Board}
  {right : Nat → Bool} {r : Local board p ps right} {us : List Interval}
  {part : Partition board (available p) us} {q : Parameters h}

/-- A single pair of physical rosters suffices for the chosen trial. -/
def Provide (xs ys : Word) (past : List Phase) (keep : List Nat) (display : Display)
    (h : Nat) (cols : Columns) (i A : Nat) (fired : List Nat) : Prop :=
  ∃ (a : Roster (active xs ys past) (picked xs ys keep) h)
    (b : Roster (unpicked xs ys keep) (Incidences.installed xs ys past) h),
    a.initial = (IdealRows.changes xs ys past display h).map (atCut (active xs ys past)) ∧
    b.initial = (IdealRows.exterior xs ys).map (atCut (residual ys xs)) ∧
    Nonempty (Joint xs ys a b (common xs ys) (size xs ys) cols i A fired)

theorem payment (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (hp : 2 ≤ h) (le : h ≤ xs.length)
    (budget : factor A ≤ W) (large : 16*5^(Rate.radius h)*q.cells*h ≤ xs.length)
    (pre : Physical.Prepared xs ys d h past bad ps p)
    (w : Work r part q W)
    (good : Physical.Good d ys past bad ps (w.clock (by unfold factor at budget; omega) le) i)
    (supply : Provide xs ys past (p.kept w.trials i) (d past) h
      (w.clock (by unfold factor at budget; omega) le).cells i A (w.fired i)) :
    ∃ m, Path xs ys m ∧ 2*m ≤ 3*size xs ys + allowance (16+W)*(xs.length/h) := by
  obtain ⟨a,b,ea,eb,⟨plan⟩⟩ := supply
  have ok := good.contacts
  have enough : 10 ≤ W := by unfold factor at budget; omega
  let c := w.clock enough le
  have room : 16*5^(Rate.radius h)*c.cells.length ≤ xs.length/h := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ c.bounded_cells) ((Nat.le_div_iff_mul_le (by omega)).mpr large)
  have x : a.initial.length + 1 ≤ 48*(xs.length/h) := by
    rw [ea,List.length_map]
    exact IdealRows.changes_cost v u ok (by omega) le
  have y : b.initial.length ≤ 2 := by
    rw [eb,List.length_map,IdealRows.exterior_length]
    exact ok.splits
  have fm := (installed_spec u ok.trace).2.2
  have em : (picked xs ys (p.kept w.trials i)).length = (p.kept w.trials i).length :=
    List.length_map _
  have := ok.total
  have base : (common xs ys).length + 2*size xs ys = 2*xs.length := by
    rw [common_length ok]; omega
  have left := active_length v u ok
  have right := unpicked_length u ok
  obtain ⟨m,path,cost⟩ :=
    plan.sort v u labels (by omega) (red_inventory v u ok) (blue_inventory v u ok)
      (Nat.le_trans budget (Nat.le_add_left W 16)) room x y (active_ports v u ok)
      (unpicked_ports u ok) (by omega) (by omega) base
  rw [fm,em] at cost
  have loss : (w.fired i).length ≤ c.loss i := w.withdrawals enough le i
  have maxLoss := Nat.mul_le_mul_left (16+W)
    (Nat.add_le_add_right (Nat.add_le_add_left loss (xs.length/h)) (delta c.cells i))
  unfold c at maxLoss
  have cheap := good.cost
  rw [Physical.budget,pre.count,pre.pairs] at cheap
  exact ⟨m,path,by omega⟩

/-- The construction for one pair. Use the actual target
and the physically derived pruning graph. Plans are only needed for
trials passing the weighted estimate with small components. -/
def Connect (xs ys : List Int) (q : Parameters h) (A : Nat) (budget : factor A ≤ W)
    (hn : h ≤ xs.length) : Prop :=
  let ds := Reassembly.readout xs ys
  ∀ past bad ps (p : Pool xs.length h),
    Physical.Prepared xs ys ds h past bad ps p →
    Orientation.Execution xs ys past (Reassembly.target xs ys past) →
    ∀ r : Local (Dependencies.input xs ys past (ds past)) p ps
        (Dependencies.direction xs ys past (ds past)),
    ∀ us, ∀ part : Partition (Dependencies.input xs ys past (ds past)) (available p) us,
    ∃ w : Work r part q W, ∀ i,
      let clock := w.clock (by unfold factor at budget; omega) hn
      Physical.Good ds ys past bad ps clock i →
      (∀ j, ∃ vs : List Nat, vs.length ≤ (h+2)^(h*h+h*h) * h ∧
        ∀ k, Trimming.Connected (p.graph (p.kept w.trials i)) j k → k ∈ vs) →
      Provide xs ys past (p.kept w.trials i) (ds past) h clock.cells i A (w.fired i)

theorem path_of_clock {q : Parameters h} {budget : factor A ≤ W} {hn : h ≤ xs.length}
    (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 4 ≤ h)
    (big : 16*5^(Rate.radius h)*q.cells*h ≤ xs.length)
    (large : fluctuationThreshold h q.cells q.degree ≤ xs.length)
    (finish : Connect xs ys q A budget hn) :
    ∃ m, Path xs ys m ∧ 2*m ≤ 3*size xs ys + allowance (16+W) * (xs.length/h) := by
  have pos : 0 < h := by omega
  obtain ⟨past,bad,ps,p,ready,run,_,coherent,small⟩ := Reassembly.prepare v u ne labels pos
  have r := physical_local v u ne labels (Reassembly.positioned u xs past) pos ready coherent
  obtain ⟨us,part⟩ := partitioned pos r.ok
  obtain ⟨w,install⟩ := finish past bad ps p ready run r us part
  obtain ⟨i,good⟩ := ready.choose (w.clock (by unfold factor at budget; omega) hn) pos w.positive hn large
  exact payment v u labels (by unfold factor at budget; omega) hn budget big
    ready w good (install i good (small w.trials i good.mem))

end BurntLimit.Rate
