import rate.ExactDraft
import rate.WhichPair
import rate.PhaseIndex

/-! Recover the planned orientation and time range of a surviving target pair. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks
open scoped Classical
open Mounting Reassembly PhaseIndex
namespace Schedule.Sequence
variable {xs ys : Word} {h i : Nat} {ps : List Piece} {keep fired : List Nat}
    {past : List Phase} {display : Display} {ws : List Wheel} {es : List End} {marks : Word}
    {disp : List Phase → Display} {bad : Nat → Bool}
    {s : Sequence xs ys past keep display h ws es i marks}
    {τ : Word → Nat} {a b : Int} {u v : Request}

def Timed (s : Sequence xs ys past keep display h ws es i marks)
    (disp : List Phase → Display) (fired : List Nat) (r : Request) : Prop :=
  r ∈ chosen past ∧ row disp past r ∈ (s.y fired).live ∧
    ∃ tick < (clocks h).ticks,
      s.right.time (entry (PhaseRows.out (residual ys xs)) (row disp past r)) =
        Classes.blueRank h (win disp past r,tick)

theorem recover (vy : Valid ys) (ok : Admissible xs ys disp h past bad ps keep)
    (faith : s.Faithful disp) (mem : [a,b] ∈ (s.y fired).live) :
    ∃ r, s.Timed disp fired r ∧ [a,b] = row disp past r := by
  obtain ⟨r,m,x,y,swap,vis,first,last,time⟩ := s.which_pair vy ok fired mem
  obtain ⟨l,d,t,lt,ta,tb⟩ := faith r m
  have matchRow : [a,b] = row disp past r := by
    unfold PhaseIndex.row
    rcases swap with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [d] at last
      simpa [last] using vis
    · rw [d] at first
      simpa [first] using vis
  refine ⟨r,⟨m,matchRow ▸ mem,t,lt,?_⟩,matchRow⟩
  rw [← matchRow,← s.ob,time]
  rcases swap with v|v
  · rw [v.1]; exact ta
  · rw [v.1]; exact tb

theorem Timed.earlier (hu : s.Timed disp fired u) (hv : s.Timed disp fired v)
    (refined : Refined (PhaseRows.out (residual ys xs)) (s.y fired).live s.right.time τ)
    (lt : win disp past u < win disp past v) : τ (row disp past u) < τ (row disp past v) := by
  obtain ⟨_,mu,x,tx,eq⟩ := hu
  obtain ⟨_,mv,y,_,eq'⟩ := hv
  apply refined _ mu _ mv
  rw [eq,eq',Classes.blueRank,Classes.blueRank]
  have l := Nat.mul_le_mul_right (clocks h).ticks lt
  rw [Nat.succ_mul] at l
  dsimp only
  omega

end Schedule.Sequence
end BurntLimit.Rate
