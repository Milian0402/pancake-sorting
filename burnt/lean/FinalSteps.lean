import Reassembly
import Wiring

/-!
Connect the physical construction through the trial selection theorem.
Only the interval, job and schedule data specified below remain as
hypotheses. Target displays, pruning dependencies, wheel supports and
statistical estimates are derived here.
-/
namespace BurntLimit.FinalSteps
open Assembly Phases Incidences Wiring Timing Clocks

variable {xs ys : List Int} {n h W : Nat} {ps : List Piece} {p : Pool n h}
  {b : Dependencies.Board} {right : Nat → Bool}

/-- All of these can depend on h. -/
structure Parameters (h : Nat) where
  K : Nat
  R : Nat
  F : Nat
  U : Nat
  keys : List Balance.Key
  wide : h ≤ R
  unique : keys.Nodup

namespace Parameters
variable (q : Parameters h)
def ticks (q : Parameters h) := span h q.K q.F q.U
def cells (q : Parameters h) := (board q.ticks q.K q.keys).length
def degree (q : Parameters h) :=
  (width h q.R + 2*h*width h q.R) * (2*h*load h q.R)
end Parameters

/-- Inputs for the clock construction, before selecting a trial. -/
structure Work (r : Local b p ps right) {us : List Interval}
    (_part : Partition b (available p) us) (q : Parameters h) (W : Nat) where
  f : Instructions
  bounded : ∀ a x, (f.order a x).length ≤ q.K
  unique : (us.flatMap f.labels).Nodup
  rows : List Nat
  missing : List Wiring.Name
  paired : (us.flatMap f.labels).Perm
    ((rows.flatMap (fun x => [(x,false),(x,true)])) ++ missing)
  few : missing.length ≤ W*(n/h)
  jobs : State → List Job
  packed : ∀ v ∈ draw (before r.guide r.distinct ((us.map (f.segment b)).map (localize b q.R))),
    Packed (jobs v) q.F q.U n
  probes : State → List Probe
  probed : let ss := (us.map (f.segment b)).map (localize b q.R)
    let base := before r.guide r.distinct ss
    let c := catalog p ss base jobs
    ∀ v ∈ draw (axesOf c.ids q.ticks ++ base), Probed n (probes v)

namespace Work
variable {r : Local b p ps right} {us : List Interval} {part : Partition b (available p) us}
    {q : Parameters h}

noncomputable def trials (w : Work r part q W) :=
  copies r.guide r.distinct ((us.map (w.f.segment b)).map (localize b q.R)) w.jobs q.ticks

theorem positive (w : Work r part q W) : 0 < w.trials :=
  copies_pos _ _ _ _ _ (Nat.succ_pos _) r.pos

noncomputable def clock (w : Work r part q W) (budget : 10 ≤ W) (hn : h ≤ n) :
    Assembly.Clocks p w.trials (16+W) q.degree q.cells := by
  have lay := r.layout (w.f.intervals r.toStatic part r.pos w.bounded w.unique) q.wide
  exact Timing.assemble r.guide r.distinct _ r.pos hn q.K _ _ q.F q.U W budget
    lay (w.rows.map w.f.color) (w.missing.map w.f.port)
    (w.f.paired b q.R us w.rows w.missing w.paired) (by simpa using w.few)
    q.keys q.unique w.jobs w.packed w.probes w.probed

end Work
/-- The construction for one pair. Use the actual target
and the physically derived pruning graph. Schedules are only needed for
trials passing the weighted estimate with small components. -/
def Finish (xs ys : List Int) (q : Parameters h) (budget : 10 ≤ W)
    (hn : h ≤ xs.length) : Prop :=
  let ds := Reassembly.readout xs ys
  ∀ past bad ps (p : Pool xs.length h),
    Physical.Prepared xs ys ds h past bad ps p →
    Orientation.Execution xs ys past (Reassembly.target xs ys past) →
    ∀ r : Local (Dependencies.input xs ys past (ds past)) p ps
        (Dependencies.direction xs ys past (ds past)),
    ∀ us, ∀ part : Partition (Dependencies.input xs ys past (ds past)) (available p) us,
    ∃ w : Work r part q W, ∀ i,
      let clock := w.clock budget hn
      Physical.Good ds ys past bad ps clock i →
      (∀ j, ∃ vs : List Nat, vs.length ≤ (h+2)^(h*h+h*h) * h ∧
        ∀ k, Trimming.Connected (p.graph (p.kept w.trials i)) j k → k ∈ vs) →
      Nonempty (Install xs ys clock.cells i ((p.kept w.trials i).length + p.F)
        p.N (Physical.budget clock i))

theorem route {q : Parameters h} {budget : 10 ≤ W} {hn : h ≤ xs.length}
    (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 0 < h)
    (large : fluctuationThreshold h q.cells q.degree ≤ xs.length)
    (finish : Finish xs ys q budget hn) :
    ∃ m, Path xs ys m ∧ 2*m ≤ 3*xs.length + allowance (16+W) * (xs.length/h) := by
  obtain ⟨past,bad,ps,p,ready,run,_,coherent,small⟩ := Reassembly.prepare v u ne labels hp
  have r := physical_local v u ne labels (Reassembly.positioned u xs past) hp ready coherent
  obtain ⟨us,part⟩ := partitioned hp r.ok
  obtain ⟨w,install⟩ := finish past bad ps p ready run r us part
  obtain ⟨i,good⟩ := ready.choose (w.clock budget hn) hp w.positive hn large
  obtain ⟨plan⟩ := install i good (small w.trials i good.mem)
  exact good.sort v u labels plan

/-- The uniform budget W is chosen before the accuracy h. All other
parameters can grow with h but are fixed before the input is given. -/
def Schedules : Prop :=
  ∃ (W : Nat) (budget : 10 ≤ W), ∀ h : Nat, 4 ≤ h →
    ∃ (q : Parameters h) (start : Nat), ∀ n : Nat, start ≤ n →
      ∀ xs : List Int, (xs.map Int.natAbs).Perm (List.range' 1 n) →
        commonCount xs (sorted n) + 3*n/4 < n →
        commonCount xs (negative n) + n/h < n →
        ∀ hn : h ≤ xs.length, Finish xs (sorted n) q budget hn

theorem upper_of_schedules (build : Schedules) : Upper diameter := by
  apply Physical.upper_of_routes
  obtain ⟨W,budget,build⟩ := build
  refine ⟨16+W,?_⟩
  intro h hh
  obtain ⟨q,start,finish⟩ := build h hh
  refine ⟨q.degree,q.cells,start,?_⟩
  intro n hn xs perm a b v u ne labels len large
  exact route v u ne labels (by omega) large (finish _ hn _ perm a b len)

/-- Conditional until the construction of the two schedules is complete. -/
theorem limit_of_schedules (build : Schedules) : TendsToThreeHalves diameter :=
  limit_of_upper diameter sufficient_diameter (upper_of_schedules build)

end BurntLimit.FinalSteps
