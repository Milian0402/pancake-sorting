import rate.PreferredTarget

/-!
Test the unjoined rosters before the layouts are chosen. The signs
and order are chosen by one local policy for all the good trials.
These implications leave the policy and row tests as hypotheses.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Mounting
open Assembly Phases Wiring Timing FinalSteps Readings Clocks
namespace Schedule
variable {xs ys : Word} {h i W : Nat} {ps : List Piece} {keep fired : List Nat}
    {past : List Phase} {disp : List Phase → Display} {bad : Nat → Bool}
    {p : Pool xs.length h} {right : Nat → Bool} {us : List Interval}
    {r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right}
    {part : Partition (Dependencies.input xs ys past (disp past)) (available p) us}
    {w : Work r part (clocks h) W}

def Draft.Tested (t : Draft w i) : Prop :=
  let fired := w.fired i
  let seq := t.rows
  InputsOK (common xs ys ++ both (seq.y fired).saved)
    seq.a.out (seq.x fired).live seq.left.time ∧
  TargetsOK (common xs ys ++ both (seq.x fired).saved)
    seq.b.out (seq.y fired).live seq.right.time

theorem Draft.presented_of_rosters (t : Draft w i)
    (vy : Valid ys) (ok : Admissible xs ys disp h past bad ps (p.kept w.trials i))
    (nx : xs.map Int.natAbs ⊆ List.range' 1 xs.length)
    (ny : ys.map Int.natAbs ⊆ List.range' 1 ys.length)
    (left : RosterTest (common xs ys ++ both (t.rows.y (w.fired i)).saved)
      t.rows.a.out (t.rows.x (w.fired i)).live t.rows.left.time)
    (right : TargetsOK (common xs ys ++ both (t.rows.x (w.fired i)).saved)
      t.rows.b.out (t.rows.y (w.fired i)).live t.rows.right.time) : t.Presented := by
  intro l r gear
  constructor
  · intro s
    exact (Sheet.Display.unjoined_rows (s := s) left).playable.shown nx
  · intro s
    have short := t.rows.short_target vy ok (w.fired i)
    exact (Sheet.Display.unjoined_rows (s := s) (right.test short)).playable.shown ny

theorem Draft.presented (t : Draft w i)
    (vy : Valid ys) (ok : Admissible xs ys disp h past bad ps (p.kept w.trials i))
    (nx : xs.map Int.natAbs ⊆ List.range' 1 xs.length)
    (ny : ys.map Int.natAbs ⊆ List.range' 1 ys.length)
    (checks : t.Tested) : t.Presented :=
  t.presented_of_rosters vy ok nx ny checks.1.test checks.2

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)

def Tests : Prop :=
  ∀ s : System xs ys h, ∃ test : ComponentOrder.Test,
    let plan := s.policy vx vy hh test
    let w := s.work vx vy labels ne hh hn plan
    ∀ i, ∀ good : s.Good vx vy labels ne hh hn plan i, s.Small w.trials i →
      (layouts vx vy labels ne hh hn s plan good).choose.Tested

theorem present (nx : xs.map Int.natAbs ⊆ List.range' 1 xs.length)
    (checks : Tests vx vy labels ne hh hn) : Presentations vx vy labels ne hh hn := by
  have eq : xs.length = ys.length := by simpa using labels.length_eq
  have ny : ys.map Int.natAbs ⊆ List.range' 1 ys.length := by
    rw [← eq]
    exact labels.symm.subset.trans nx
  intro sys
  obtain ⟨test,work⟩ := checks sys
  refine ⟨test,?_⟩
  intro plan wk i good small
  exact Draft.presented _ vy good.contacts nx ny (work i good small)

end Schedule

def TimedTests : Prop :=
    ∀ h : Nat, ∀ hh : 4 ≤ h, ∀ n : Nat, ∀ xs : List Int,
      ∀ perm : (xs.map Int.natAbs).Perm (List.range' 1 n),
      let N := n - commonCount xs (sorted n)
      n ≤ 4*N → 20000*h^3*(h.log2+1) ≤ N.log2.log2 →
        ∀ le : h ≤ xs.length, ∀ vy : Valid (sorted n),
        ∀ labels : (xs.map Int.natAbs).Perm ((sorted n).map Int.natAbs),
        ∀ ne : sorted n ≠ [], Schedule.Tests (valid_of_labels perm) vy labels ne hh le

theorem presentations_of_timed_tests (tests : TimedTests) : StaticPresentations := by
  intro h hh n xs perm N cap bound le vy labels ne
  have eq : xs.length = n := by simpa using perm.length_eq
  apply Schedule.present _ _ _ _ _ _ _ (tests h hh n xs perm cap bound le vy labels ne)
  rw [eq]
  exact perm.subset

theorem geometry_of_timed_tests (tests : TimedTests) : Geometry :=
  geometry_of_presentations (presentations_of_timed_tests tests)

theorem rate_of_timed_tests (tests : TimedTests) : Cubic :=
  rate_of_geometry (geometry_of_timed_tests tests)

theorem limit_of_timed_tests (tests : TimedTests) : TendsToThreeHalves diameter :=
  limit_of_geometry (geometry_of_timed_tests tests)

end BurntLimit.Rate
