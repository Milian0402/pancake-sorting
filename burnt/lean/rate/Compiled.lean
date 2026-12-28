import rate.RedPaint
import rate.BluePaint
import rate.Binding

/-!
For any policy, compile every good trial through both signed rosters,
withdrawal charges and timed records. No direction or sign assumption
is needed at the points common to the two walks.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Assembly Phases Wiring Timing FinalSteps Readings Clocks
namespace Schedule

variable {xs ys : Word} {h i W : Nat} {ps : List Piece} {keep fired : List Nat}
    {past : List Phase} {disp : List Phase → Display} {bad : Nat → Bool}
    {p : Pool xs.length h} {right : Nat → Bool} {us : List Interval}
    {r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right}
    {part : Partition (Dependencies.input xs ys past (disp past)) (available p) us}

noncomputable def flags (w : Work r part (clocks h) W) (i : Nat) :=
  Domains.domain w (active xs ys past) (residual ys xs) (disp past) (facing r.ok).choose i

abbrev Rows (w : Work r part (clocks h) W) (i : Nat) :=
  Sequence xs ys past (p.kept w.trials i) (disp past) h (w.wheels ++ w.prior)
    (eventsFor w) i (flags w i)

structure Draft (w : Work r part (clocks h) W) (i : Nat) where
  rows : Rows w i
  book : rows.Bound (w.fired i)
  input : Owners (rows.x (w.fired i)) (w.fired i)
  goal : Owners (rows.y (w.fired i)) (w.fired i)

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)

theorem compile (ord : Positioned (disp past)) (plan : Policy h) (i : Nat) :
    let w := compileClock vx vy labels ne hh hn enough pre r part plan
    Physical.Good disp ys past bad ps (w.clock (Nat.le_trans (by decide : 10 ≤ 24) enough) hn) i →
    Nonempty (Draft w i) := by
  intro w good
  obtain ⟨a,b,ea,eb,oa,ob,va,vb⟩ := trial_rosters vx vy labels pre good ord (by omega)
  have ia := input_indices vx vy good.contacts a ea oa
  have ib := goal_indices vy good.contacts b eb ob
  have face := (facing r.ok).choose_spec
  have nd := active_distinct vx vy pre
  obtain ⟨c,hc,m⟩ := RedPaint.colored w good.mem face nd
  obtain ⟨d,hd,n⟩ := Domains.compiled_blue vx vy labels ne hh hn enough pre r part plan i good.mem
  obtain ⟨u,hu,tu⟩ := RedPaint.stamped w good.mem face nd
  obtain ⟨v,hv,tv⟩ := Domains.compiled_blue_stamp vx vy labels ne hh hn enough pre r part plan i good.mem
  have gridOk := Domains.compiled_grid vx vy labels ne hh hn enough pre r part plan i
  let s : Rows w i := {
    a := a, b := b, ea := ea, eb := eb, oa := oa, ob := ob
    left := Ink.assign c hc m u hu (Classes.redRank h)
      (fun z t hit => congrArg (Classes.redRank h) (tu z t hit))
      (fun _ _ hit => (Classes.ranks (gridOk _ (List.of_mem_zip hit).2)).1)
    right := Ink.assign d hd n v hv (Classes.blueRank h)
      (fun z t hit => congrArg (Classes.blueRank h) (tv z t hit))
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
  refine ⟨s,s.bind pm fresh distinct size gridOk,?_,?_⟩
  · exact Thinning.inputOwners vx vy labels ne hh hn enough pre r part plan good.mem
      (a := a) va oa ia (Polarity.direction a.out c)
  · exact Thinning.targetOwners (b := b) vy pre.trace vb ob ib (w.fired i)
      (Polarity.direction b.out d)

end Schedule
end BurntLimit.Rate
