import rate.Flagging
import rate.SlotBounds
import rate.Staging

/-!
Interface between physical execution and the quantitative bound.
The hypotheses here concern an ordering of visits and its local
implementation on each side. The packet bound is fixed in advance.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

variable {xs ys : Word} {h : Nat}

open Assembly Phases Wiring Timing FinalSteps

open Trimming Dependencies

def charge := factor packetFactor

theorem enough : 24 ≤ charge := by unfold charge factor; omega

def PhysicalTrial (xs ys : Word) (past : List Phase) (keep : List Nat) (display : Display)
    (h : Nat) (q : Parameters h) (ws : List Clocks.Wheel) (es : List Clocks.End)
    (i : Nat) (fired : List Nat) (marks : Word) : Prop :=
  ∃ (a : Roster (active xs ys past) (picked xs ys keep) h)
    (b : Roster (unpicked xs ys keep) (Incidences.installed xs ys past) h),
    a.initial = (IdealRows.changes xs ys past display h).map (atCut (active xs ys past)) ∧
    b.initial = (IdealRows.exterior xs ys).map (atCut (residual ys xs)) ∧
    a.out = PhaseRows.out (active xs ys past) ∧ b.out = PhaseRows.out (residual ys xs) ∧
    ∃ (l r : Word → Bool),
      let x := Thinning.trim a xs.length fired l
      let y := Thinning.trim b 0 fired r
      let v := Clocks.atTrial ws i
      let ds := exposedEnds xs x y.lost
      (∀ z ∈ tips a.out x.live, z ∈ tips b.out y.live →
        ∀ t, (z,t) ∈ marks.zip (Domains.readings es v) →
          z ∈ x.live.map (Arrows.endAt a.out t.timed.slot.p) ∧
          z ∈ y.live.map (Arrows.endAt b.out t.timed.slot.q.dir)) ∧
      ∀ data : Records x y ds q.ticks q.K q.keys ws es i,
        data.ts = (marks.zip (Domains.readings es v)).map (Domains.number ds) →
        Directions data q.unique xs ys (common xs ys) (Incidences.size xs ys)

def Implements (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length) : Prop :=
  let ds := Reassembly.readout xs ys
  ∀ past bad ps (p : Pool xs.length h),
    ∀ pre : Physical.Prepared xs ys ds h past bad ps p,
    Orientation.Execution xs ys past (Reassembly.target xs ys past) →
    ∀ r : Local (Dependencies.input xs ys past (ds past)) p ps
        (Dependencies.direction xs ys past (ds past)),
    ∀ us, ∀ part : Partition (Dependencies.input xs ys past (ds past)) (available p) us,
    ∃ plan : Policy h, ∀ i,
      let w := compileClock vx vy labels ne hh hn (W := charge) enough
        pre r part plan
      let clock := w.clock (Nat.le_trans (by decide : 10 ≤ 24) enough) hn
      Physical.Good ds ys past bad ps clock i →
      (∀ j, ∃ vs : List Nat, vs.length ≤ componentSize h ∧
        ∀ k, Connected (p.graph (p.kept w.trials i)) j k → k ∈ vs) →
      PhysicalTrial xs ys past (p.kept w.trials i) (ds past) h (clocks h)
        (w.wheels ++ w.prior) (eventsFor w) i (w.fired i)
        (Domains.domain w (active xs ys past) (residual ys xs) (ds past) (facing r.ok).choose i)

def Geometry : Prop :=
    ∀ h : Nat, ∀ hh : 4 ≤ h, ∀ n : Nat, ∀ xs : List Int,
      ∀ perm : (xs.map Int.natAbs).Perm (List.range' 1 n),
      let N := n - commonCount xs (sorted n)
      n ≤ 4*N → 20000*h^3*(h.log2+1) ≤ N.log2.log2 →
        ∀ le : h ≤ xs.length, ∀ vy : Valid (sorted n),
        ∀ labels : (xs.map Int.natAbs).Perm ((sorted n).map Int.natAbs),
        ∀ ne : sorted n ≠ [], Implements (valid_of_labels perm) vy labels ne hh le

theorem works {vx : Valid xs} {vy : Valid ys}
    {labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)}
    {ne : ys ≠ []} {hh : 4 ≤ h} {hn : h ≤ xs.length}
    (room : 20000*h^3*(h.log2+1) ≤ xs.length.log2.log2)
    (run : Implements vx vy labels ne hh hn) :
    Works vx vy labels ne hh hn (show factor packetFactor ≤ charge from Nat.le_refl _) := by
  intro past bad ps p pre active r us part
  obtain ⟨plan,ok⟩ := run past bad ps p pre active r us part
  refine ⟨plan,?_⟩
  intro i w clock good small
  have trial := ok i good small
  obtain ⟨a,b,ea,eb,oa,ob,l,r',signs,ready⟩ := trial
  refine ⟨a,b,ea,eb,?_⟩
  have va := a.single_use (active_ports vx vy good.contacts)
  have vb := b.single_use (unpicked_ports vy good.contacts)
  have ia := input_indices vx vy good.contacts a ea oa
  have ib := goal_indices vy good.contacts b eb ob
  have left := Thinning.inputOwners vx vy labels ne hh hn (W := charge) enough pre r part
    plan (i := i) good.mem (a := a) va oa ia l
  have right := Thinning.targetOwners (b := b) vy pre.trace vb ob ib (w.fired i) r'
  have history := good.contacts
  have := history.total
  have base : (common xs ys).length + 2*Incidences.size xs ys = 2*xs.length := by
    rw [common_length history]; omega
  have nx : xs ≠ [] := by intro e; rw [e,List.length_nil] at hn; omega
  let x := Thinning.trim a xs.length (w.fired i) l
  let y := Thinning.trim b 0 (w.fired i) r'
  have red := red_inventory vx vy history
  have blue := blue_inventory vx vy history
  have face := (facing r.ok).choose_spec
  have pm := Domains.partitioned w good.mem face
  have nd := Domains.fresh (active_distinct vx vy pre) pm
  have inside := Domains.included x xs y.lost pm
  have both := common_ends x y vx vy labels red blue base
  have size := Domains.exact_length w good.mem (Incidences.active xs ys past) (residual ys xs)
    (Reassembly.readout xs ys past) (facing r.ok).choose
  let data := Domains.record (ws := w.wheels ++ w.prior) (i := i) size nd inside both.1
    (Domains.covers_of_local (x := x) (y := y) pm size (fun z l' r'' t m =>
      ⟨Domains.compiled_grid vx vy labels ne hh hn enough pre r part plan i t
        (List.of_mem_zip m).2,signs z l' r'' t m⟩))
  exact realize vx vy nx ne labels red blue base hh room left right data (clocks h).unique
    (ready data rfl)

theorem construction (run : Geometry) : Construction := by
  apply construction_of_policies
  refine ⟨packetFactor,charge,20000,Nat.le_refl _,by decide,?_⟩
  intro h hh n xs perm N cap bound hn vy labels ne
  have le : N ≤ xs.length := by
    have length : xs.length = n := by simpa using perm.length_eq
    unfold N
    omega
  have mono (x y : Nat) (l : x ≤ y) : x.log2 ≤ y.log2 := by
    by_cases z : x = 0
    · simp [z]
    exact (Nat.le_log2 (by omega : y ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le z) l)
  exact works (Nat.le_trans bound (mono _ _ (mono _ _ le))) (run h hh n xs perm cap bound hn vy labels ne)

theorem rate_of_geometry (run : Geometry) : Cubic :=
  rate_of_plans (construction run)

theorem limit_of_geometry (run : Geometry) : TendsToThreeHalves diameter :=
  limit_of_plans (construction run)

end BurntLimit.Rate
