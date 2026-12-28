import rate.TwoSides

/-!
For any valid pair in the quantitative range there is one preparation
and wiring which works for every policy, up through both ordered and
separated layouts. This does not claim that every policy is playable.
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

def Draft.LaidOut (t : Draft w i) : Prop :=
  ∃ l r gear, Sequence.Paired t.book l r gear

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)

structure System (xs ys : Word) (h : Nat) where
  past : List Phase
  bad : Nat → Bool
  pieces : List Piece
  pool : Pool xs.length h
  pre : Physical.Prepared xs ys (Reassembly.readout xs ys) h past bad pieces pool
  active : Orientation.Execution xs ys past (Reassembly.target xs ys past)
  wire : Wiring.Local (Dependencies.input xs ys past (Reassembly.readout xs ys past))
    pool pieces (Dependencies.direction xs ys past (Reassembly.readout xs ys past))
  intervals : List Interval
  part : Partition (Dependencies.input xs ys past (Reassembly.readout xs ys past))
    (available pool) intervals

noncomputable def System.work (s : System xs ys h) (plan : Policy h) :=
  compileClock vx vy labels ne hh hn enough s.pre s.wire s.part plan

def System.Small (s : System xs ys h) (copies i : Nat) :=
  ∀ j, ∃ vs : List Nat, vs.length ≤ componentSize h ∧
    ∀ k, Trimming.Connected (s.pool.graph (s.pool.kept copies i)) j k → k ∈ vs

def System.Good (s : System xs ys h) (plan : Policy h) (i : Nat) :=
  let w := s.work vx vy labels ne hh hn plan
  Physical.Good (Reassembly.readout xs ys) ys s.past s.bad s.pieces
    (w.clock (Nat.le_trans (by decide : 10 ≤ 24) enough) hn) i

theorem layouts (s : System xs ys h) (plan : Policy h)
    (good : s.Good vx vy labels ne hh hn plan i) :
    ∃ t : Draft (s.work vx vy labels ne hh hn plan) i, t.LaidOut := by
  obtain ⟨t⟩ := compile vx vy labels ne hh hn s.pre s.wire s.part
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
  exact ⟨t,l,r,gear,Sequence.pair t.book l r gear (by omega) red blue⟩

theorem capacity {n : Nat} (hh : 4 ≤ h) (space : 20000*h^3*(h.log2+1) ≤ n.log2.log2) :
    fluctuationThreshold h (clocks h).cells (clocks h).degree ≤ n := by
  have cube := Nat.le_self_pow (by decide : 3 ≠ 0) h
  have up := Nat.le_mul_of_pos_right (h^3) (by omega : 0 < h.log2+1)
  rw [Nat.mul_assoc 20000] at space
  exact (wide_thresholds (by rw [Nat.mul_assoc 128];omega)
    (cells_bound hh (by decide : 128 ≤ 128)) (degree_bound hh (by decide : 128 ≤ 128))
    (Nat.zero_le _) (by rw [Nat.mul_assoc 128];omega)).2

theorem universal (room : 20000*h^3*(h.log2+1) ≤ xs.length.log2.log2) :
    ∃ s : System xs ys h, ∀ plan : Policy h, ∃ i,
      let w := s.work vx vy labels ne hh hn plan
      s.Good vx vy labels ne hh hn plan i ∧ s.Small w.trials i ∧
      ∃ t : Draft w i, t.LaidOut := by
  have hp : 0 < h := by omega
  obtain ⟨past,bad,ps,p,ready,run,_,coherent,small⟩ := Reassembly.prepare vx vy ne labels hp
  have loc := physical_local vx vy ne labels (Reassembly.positioned vy xs past) hp ready coherent
  obtain ⟨us,part⟩ := partitioned hp loc.ok
  let s : System xs ys h := ⟨past,bad,ps,p,ready,run,loc,us,part⟩
  refine ⟨s,fun plan => ?_⟩
  let w := s.work vx vy labels ne hh hn plan
  obtain ⟨i,good⟩ := ready.choose (w.clock (Nat.le_trans (by decide : 10 ≤ 24) enough) hn)
    hp w.positive hn (capacity hh room)
  exact ⟨i,good,small w.trials i good.mem,layouts vx vy labels ne hh hn s plan good⟩

end Schedule
end BurntLimit.Rate
