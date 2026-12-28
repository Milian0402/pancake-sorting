import rate.TargetProof

/-!
Existence of a playable target for the same trial that meets the
quantitative budget. No policy test on the input side is assumed.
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
    {w : Work r part (clocks h) W}

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)

def Draft.Right (t : Draft w i) : Prop :=
  ∀ l r gear, ∀ s : Sequence.RightSheet t.book l r gear, s.Shown

theorem right_shown (ny : ys.map Int.natAbs ⊆ List.range' 1 ys.length)
    (sys : System xs ys h) (plan : Policy h) (good : sys.Good vx vy labels ne hh hn plan i)
    (t : Draft (sys.work vx vy labels ne hh hn plan) i)
    (faith : t.rows.Faithful (Reassembly.readout xs ys)) : t.Right := by
  intro l r gear sheet
  have target := (blue vx vy labels ne hh hn sys plan i good t faith).target vy ne r t.rows.ob
  have short := t.rows.short_target vy good.contacts ((sys.work vx vy labels ne hh hn plan).fired i)
  exact (Sheet.Display.unjoined_rows (s := sheet) (target.test short)).playable.shown ny

theorem target_draft (ny : ys.map Int.natAbs ⊆ List.range' 1 ys.length) (s : System xs ys h) (plan : Policy h)
    (good : s.Good vx vy labels ne hh hn plan i) :
    ∃ t : Draft (s.work vx vy labels ne hh hn plan) i, t.LaidOut ∧ t.Right := by
  obtain ⟨t,faithful⟩ := compile_exact vx vy labels ne hh hn s.pre s.wire s.part
    (Reassembly.positioned vy xs s.past) plan i good
  unfold System.Good at good
  dsimp only at good
  have hist := good.contacts
  have := hist.total
  have base : (common xs ys).length + 2*Incidences.size xs ys = 2*xs.length := by
    rw [common_length hist]; omega
  have nx : xs ≠ [] := by intro e; rw [e,List.length_nil] at hn; omega
  have red := red_inventory vx vy hist
  have blue := blue_inventory vx vy hist
  obtain ⟨l,r,gear⟩ := setup (t.rows.x _) (t.rows.y _) vx vy nx ne labels red blue base
  exact ⟨t,⟨l,r,gear,Sequence.pair t.book l r gear (by omega) red blue⟩,
    right_shown vx vy labels ne hh hn ny s plan good t faithful⟩

theorem universal_target (ny : ys.map Int.natAbs ⊆ List.range' 1 ys.length)
    (room : 20000*h^3*(h.log2+1) ≤ xs.length.log2.log2) :
    ∃ s : System xs ys h, ∀ plan : Policy h, ∃ i,
      let w := s.work vx vy labels ne hh hn plan
      s.Good vx vy labels ne hh hn plan i ∧ s.Small w.trials i ∧
      ∃ t : Draft w i, t.LaidOut ∧ t.Right := by
  obtain ⟨sys,all⟩ := universal vx vy labels ne hh hn room
  refine ⟨sys,fun plan => ?_⟩
  obtain ⟨i,good,small,_⟩ := all plan
  exact ⟨i,good,small,target_draft vx vy labels ne hh hn ny sys plan good⟩

end Schedule
end BurntLimit.Rate
