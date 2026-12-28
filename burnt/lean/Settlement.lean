import Both
import ClockLoss

/-!
Apply both cost bounds to the trial selected by the physical clocks.
There is one uniform multiplier, independent of all choices made after
the accuracy h. The construction of schedules is still an input.
-/
namespace BurntLimit.Payment
open Centers.Projection Tally Phases Incidences Assembly FinalSteps

variable {xs ys : Word} {h i g R L : Nat} {ps : List Piece} {keep : List Nat}
  {past : List Phase} {bad : Nat → Bool} {d : List Phase → Display}
  {fired : List Nat} {cols : Columns}

/-- Fix the actual splits on both reference sides. A certificate can
choose directions and orders. No estimate on visits, joins, packet
cost or final distance is supplied. -/
structure Trial (xs ys : Word) (past : List Phase) (keep : List Nat) (d : Display)
    (h : Nat) (cols : Columns) (i g R L : Nat) (fired : List Nat) where
  input : Roster (active xs ys past) (picked xs ys keep) h
  goal : Roster (unpicked xs ys keep) (Incidences.installed xs ys past) h
  first : input.initial = (IdealRows.changes xs ys past d h).map (atCut (active xs ys past))
  second : goal.initial = (IdealRows.exterior xs ys).map (atCut (residual ys xs))
  pair : Pair xs ys input goal (size xs ys) cols i g R L fired

theorem Trial.bound (q : Trial xs ys past keep (d past) h cols i g R L fired)
    (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys d h past bad ps keep)
    (hp : 0 < h) (le : h ≤ xs.length)
    (large : Runs.cutoff h R L ≤ xs.length) (room : 16*5^g*cols.length ≤ xs.length/h) :
    ∃ m, Path xs ys m ∧ m + keep.length + countPairs past ≤
      2*size xs ys + 597*(xs.length/h) + 92*fired.length + 2*delta cols i := by
  have x : q.input.initial.length + 1 ≤ 48*(xs.length/h) := by
    rw [q.first,List.length_map]
    exact IdealRows.changes_cost v u ok hp le
  have y : q.goal.initial.length ≤ 2 := by
    rw [q.second,List.length_map,IdealRows.exterior_length]
    exact ok.splits
  have fm := (installed_spec u ok.trace).2.2
  have em : (picked xs ys keep).length = keep.length := List.length_map _
  have sz := ok.total
  have base : (common xs ys).length + 2*size xs ys = 2*xs.length := by
    rw [common_length ok]; omega
  have left := active_length v u ok
  have right := unpicked_length u ok
  have b := q.pair.sort v u labels hp large room x y (red_inventory v u ok) (blue_inventory v u ok)
    (by omega) (by omega) base
  rw [fm,em] at b
  exact b

variable {W : Nat} {p : Pool xs.length h} {b : Dependencies.Board}
  {right : Nat → Bool} {r : Wiring.Local b p ps right} {us : List Wiring.Interval}
  {part : Wiring.Partition b (Wiring.available p) us} {q : Parameters h}

def threshold (h g cells R L : Nat) := max (Runs.cutoff h R L) (16*5^g*cells*h)

private theorem final_cost {W N n m a e k l d A : Nat}
    (big : 200 ≤ W) (small : N ≤ n)
    (time : m + a ≤ 2*N + 597*k + 92*e + 2*d) (fires : e ≤ l)
    (cheap : N + 8*((16+W)*(k+l+d)) ≤ 2*a + A) :
    2*m ≤ 3*n + A := by
  have := Nat.mul_le_mul_right (k+l+d) (show 200 ≤ 16+W by omega)
  omega

theorem settle (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (hp : 0 < h) (le : h ≤ xs.length) (budget : 200 ≤ W)
    (large : threshold h g q.cells R L ≤ xs.length)
    (pre : Physical.Prepared xs ys d h past bad ps p)
    (w : Work r part q W)
    (good : Physical.Good d ys past bad ps (w.clock (by omega) le) i)
    (t : Trial xs ys past (p.kept w.trials i) (d past) h (w.clock (by omega) le).cells
      i g R L (w.fired i)) :
    ∃ m, Path xs ys m ∧ 2*m ≤ 3*xs.length + allowance (16+W)*(xs.length/h) := by
  have enough : 10 ≤ W := by omega
  let c := w.clock enough le
  obtain ⟨lot,cap⟩ := Nat.max_le.mp large
  have room : 16*5^g*c.cells.length ≤ xs.length/h := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ c.bounded_cells) ((Nat.le_div_iff_mul_le hp).mpr cap)
  obtain ⟨m,path,time⟩ := t.bound v u labels good.contacts hp le lot room
  rw [← pre.count,← pre.pairs,Nat.add_assoc m] at time
  exact ⟨m,path,final_cost budget p.contracted time (w.withdrawals enough le i) good.cost⟩

end BurntLimit.Payment
