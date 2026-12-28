import rate.ExactDraft

/-!
Separate the two sides of the physical implementation. The target
argument works for every faithful draft. The input policy may therefore
supply its own concrete draft with the required signs and times.
-/
namespace BurntLimit.Rate.Schedule
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Mounting Assembly Phases Wiring Timing FinalSteps Readings Clocks

variable {xs ys : Word} {h i W : Nat} {ps : List Piece}
    {past : List Phase} {disp : List Phase → Display} {bad : Nat → Bool}
    {p : Pool xs.length h} {right : Nat → Bool} {us : List Interval}
    {r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right}
    {part : Partition (Dependencies.input xs ys past (disp past)) (available p) us}
    {w : Work r part (clocks h) W}

def Draft.Red (t : Draft w i) : Prop :=
  RosterTest (common xs ys ++ both (t.rows.y (w.fired i)).saved)
    t.rows.a.out (t.rows.x (w.fired i)).live t.rows.left.time

theorem Draft.present_both (t : Draft w i)
    (vy : Valid ys) (ne : ys ≠ [])
    (ok : Admissible xs ys disp h past bad ps (p.kept w.trials i))
    (nx : xs.map Int.natAbs ⊆ List.range' 1 xs.length)
    (ny : ys.map Int.natAbs ⊆ List.range' 1 ys.length)
    (red : t.Red)
    (blue : ByPhase xs ys (common xs ys ++ both (t.rows.x (w.fired i)).saved)
      (t.rows.y (w.fired i)).live t.rows.right.time) : t.Presented := by
  intro l r gear
  exact t.presented_of_rosters vy ok nx ny red (blue.target vy ne r t.rows.ob) l r gear

def Blue : Prop :=
  ∀ {xs ys : Word} {h : Nat} (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : System xs ys h) (plan : Policy h) (i : Nat),
    sys.Good vx vy labels ne hh hn plan i →
      ∀ t : Draft (sys.work vx vy labels ne hh hn plan) i,
        t.rows.Faithful (Reassembly.readout xs ys) →
          let fired := (sys.work vx vy labels ne hh hn plan).fired i
          ByPhase xs ys (common xs ys ++ both (t.rows.x fired).saved)
            (t.rows.y fired).live t.rows.right.time

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)

def RedPolicy : Prop :=
  ∀ sys : System xs ys h, ∃ test : ComponentOrder.Test,
    let plan := sys.policy vx vy hh test
    let wk := sys.work vx vy labels ne hh hn plan
    ∀ i, sys.Good vx vy labels ne hh hn plan i → sys.Small wk.trials i →
      ∃ t : Draft wk i, t.rows.Faithful (Reassembly.readout xs ys) ∧ t.Red

theorem implement_one (room : 20000*h^3*(h.log2+1) ≤ xs.length.log2.log2)
    (nx : xs.map Int.natAbs ⊆ List.range' 1 xs.length)
    (blue : Blue) (red : RedPolicy vx vy labels ne hh hn) :
    Implements vx vy labels ne hh hn := by
  have eq : xs.length = ys.length := by simpa using labels.length_eq
  have ny : ys.map Int.natAbs ⊆ List.range' 1 ys.length := by
    rw [← eq]
    exact labels.symm.subset.trans nx
  intro past bad ps pool pre active wire us part
  let sys : System xs ys h := ⟨past,bad,ps,pool,pre,active,wire,us,part⟩
  obtain ⟨test,work⟩ := red sys
  let plan := sys.policy vx vy hh test
  refine ⟨plan,?_⟩
  intro i wk clock good small
  obtain ⟨t,faithful,ready⟩ := work i good small
  have target := blue vx vy labels ne hh hn sys plan i good t faithful
  exact t.physical hh room eq (t.present_both vy ne good.contacts nx ny ready target)

end BurntLimit.Rate.Schedule
