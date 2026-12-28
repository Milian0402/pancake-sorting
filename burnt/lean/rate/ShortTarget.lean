import rate.Unjoined

/-!
The selected target roster has rows of at most two visits. Recover
that bound from the contact history and the actual cut indices, then
preserve it under withdrawal and signed reversal.
-/
namespace BurntLimit.Rate.Schedule.Sequence
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks

variable {xs ys : Word} {h i : Nat} {ps : List Piece} {keep : List Nat}
    {past : List Phase} {display : Display} {ws : List Wheel} {es : List End} {marks : Word}
    {disp : List Phase → Display} {bad : Nat → Bool}

theorem short_target (s : Sequence xs ys past keep display h ws es i marks)
    (vy : Valid ys) (ok : Admissible xs ys disp h past bad ps keep) (fired : List Nat) :
    ∀ w ∈ (s.y fired).live, w.length ≤ 2 := by
  have valid := s.b.single_use (unpicked_ports vy ok)
  have indices := goal_indices vy ok s.b s.eb s.ob
  intro w mw
  obtain ⟨u,mu,_,rfl⟩ := Thinning.live_iff.mp mw
  have short := Thinning.target_short (b := s.b) vy ok.trace valid s.ob indices mu
  unfold Thinning.orient
  split
  · exact short
  · simpa [flip] using short

end BurntLimit.Rate.Schedule.Sequence
