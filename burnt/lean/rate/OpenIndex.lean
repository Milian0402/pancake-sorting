import rate.PhaseStock

/-!
Recover the target cut named by a surviving singleton and the target
cuts reserved by surviving input contacts. The initial exterior splits
are disjoint from all such singleton visits.
-/
namespace BurntLimit.Rate.Schedule.Sequence
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks

variable {xs ys : Word} {h i : Nat} {ps : List Piece} {keep : List Nat}
    {past : List Phase} {display : Display} {ws : List Wheel} {es : List End} {marks : Word}
    {disp : List Phase → Display} {bad : Nat → Bool}

private theorem opening_at (blue : Edges) {z : Int} (nz : z ≠ 0) :
    (openings (PhaseRows.out blue) [z]).Perm (PhaseRows.both (atCut blue (visitIndex z))) := by
  rw [openings,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  cases z with
  | ofNat i =>
    cases i with
    | zero => contradiction
    | succ i =>
      change (bond (atCut blue i).1 (- -(atCut blue i).2)).Perm (PhaseRows.both (atCut blue i))
      rw [Int.neg_neg]
      exact .refl _
  | negSucc i =>
    change (bond (-(atCut blue i).2) (-(atCut blue i).1)).Perm (PhaseRows.both (atCut blue i))
    simp only [PhaseRows.both,bond,Int.neg_neg]
    exact .swap _ _ _

theorem live_opening (s : Sequence xs ys past keep display h ws es i marks)
    (vy : Valid ys) (ok : Admissible xs ys disp h past bad ps keep) (fired : List Nat)
    {z : Int} {e : Int × Int} (m : [z] ∈ (s.y fired).live)
    (o : e ∈ openings (PhaseRows.out (residual ys xs)) [z]) :
    visitIndex z ∈ Incidences.initial xs ys ∧
    e ∈ PhaseRows.both (atCut (residual ys xs) (visitIndex z)) := by
  have valid := (s.y fired).single_use (unpicked_ports vy ok)
  have mem : z ∈ (s.y fired).live.flatten := List.mem_flatten.mpr ⟨_,m,.head _⟩
  have nz : z ≠ 0 := fun h => valid.2 (List.mem_append_left _ (h ▸ mem))
  have indices := goal_indices vy ok s.b s.eb s.ob
  have live := (s.y fired).indices.subset (List.mem_append_left _ (List.mem_map_of_mem mem))
  have id := indices.subset (List.mem_append_right _ live)
  have clean := List.nodup_append.mp (indices.symm.nodup List.nodup_range)
  have all := (IdealRows.exterior_all xs ys).symm.subset id
  refine ⟨(List.mem_append.mp all).resolve_left ?_,(opening_at _ nz).subset o⟩
  intro exterior
  exact clean.2.2 _ (List.mem_append_right _ exterior) _ live rfl

theorem saved_opening (s : Sequence xs ys past keep display h ws es i marks)
    (_vx : Valid xs) (_vy : Valid ys) (_ok : Admissible xs ys disp h past bad ps keep)
    (fired : List Nat) {e : Int × Int} (m : e ∈ Tally.both (s.x fired).saved) :
    ∃ j ∈ keep, e ∈ PhaseRows.both (atCut (residual ys xs) j) := by
  have held := (s.x fired).stock.subset (List.mem_append_left _ m)
  obtain ⟨a,ma,hit⟩ := List.mem_flatMap.mp held
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp ma
  exact ⟨j,mj,hit⟩

end BurntLimit.Rate.Schedule.Sequence
