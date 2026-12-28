import rate.SenderPath

/-!
Input rows extend all the way to the two ends of their selected paths.
Even if another row is discarded, its contacts cannot meet the exposed
ends of a surviving row. The colors at those ends determine the display.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks

variable {xs ys : Word} {h i x z : Nat} {ps : List Piece} {keep : List Nat}
    {past : List Phase} {ws : List Wheel} {es : List End} {marks : Word}
    {disp : List Phase → Display} {bad : Nat → Bool} {dir : Nat → Bool}
    {board : Dependencies.Board} {qs : List Link}

namespace Input

/-- Count the row ends before thinning. They are disjoint from all
originally prescribed contacts, including the discarded ones. -/
theorem end_free {free goal : Edges} {a : Roster free goal h}
    (nd : (free.flatMap ports).Nodup) (t : Trim a) {w : Word} (mw : w ∈ t.live)
    {p : Int} (tip : p ∈ [entry a.out w,exitSlot a.out w]) : p ∉ goal.flatMap ports := by
  let full : Trim a := ⟨t.live ++ t.gone,[],by rw [List.append_nil]; exact t.cover⟩
  have inv := (full.inventory []).map (fun e : Int × Int => -e.1)
  rw [List.map_append,List.append_nil] at inv
  have clean : (labelsOf (Tally.both free)).Nodup := by rw [both_ports]; exact nd
  have split := (List.nodup_append.mp (clean.perm inv.symm)).1.perm (row_inventory full)
  have old := full.stock
  change (Tally.both full.saved ++ []).Perm (Tally.both goal) at old
  rw [List.append_nil] at old
  rw [← both_ports]
  intro used
  have m : p ∈ labelsOf (Tally.both full.saved) :=
    (old.symm.map (fun e : Int × Int => -e.1)).subset used
  have hit : p ∈ tips a.out full.live :=
    List.mem_flatMap.mpr ⟨w,List.mem_append_left _ mw,tip⟩
  exact (List.nodup_append.mp split).2.2 _ m _ hit rfl

theorem sender_ends (a : Edges) (dir : Nat → Bool) (p : StringOf board keep x z qs) :
    let w := (Wiring.red qs z).map (senderName dir)
    entry (PhaseRows.out a) w = inlet a dir x ∧
    exitSlot (PhaseRows.out a) w = outlet a dir z := by
  have front : ((Wiring.red qs z).map (senderName dir)).headD 0 = senderName dir x := by
    cases p <;> rfl
  have back : ((Wiring.red qs z).map (senderName dir)).getLastD 0 = senderName dir z := by
    clear front
    induction p with
    | point => rfl
    | @next x i y z qs _ _ ih =>
      change (senderName dir x :: (Wiring.red qs z).map (senderName dir)).getLastD 0 = _
      have ne : (Wiring.red qs z).map (senderName dir) ≠ [] := by simp [Wiring.red]
      cases he : (Wiring.red qs z).map (senderName dir) with
      | nil => contradiction
      | cons b u => rw [he] at ih; exact ih
  dsimp only [entry,exitSlot]
  rw [front,back,senderName,senderName,← PhaseRows.name_opp,PhaseRows.output,PhaseRows.output,
    Int.neg_neg,Int.neg_neg]
  exact ⟨rfl,rfl⟩

private theorem turns (out : Int → Int) (w : Word) :
    entry out (flip w) = exitSlot out w ∧ exitSlot out (flip w) = entry out w := by
  constructor
  · rw [entry,exitSlot,Scan.first_turn,Int.neg_neg]
  · rw [entry,exitSlot,show (flip w).getLastD 0 = -w.headD 0 by
      have := Scan.turn_last w; omega]

private theorem reaches (p : StringOf board keep x z qs) (ne : qs ≠ []) :
    ∃ y, Dependencies.Next board keep y z := by
  induction p with
  | point => contradiction
  | @next x i y z qs e tail ih =>
    by_cases nil : qs = []
    · subst qs
      cases tail
      exact ⟨x,i,e⟩
    exact ih nil

theorem roster_whole
    {roster : Roster (active xs ys past) (picked xs ys keep) h}
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (sub : keep ⊆ retained xs ys past) (face : Facing xs ys past (disp past) keep dir)
    (start : roster.initial =
      (IdealRows.changes xs ys past (disp past) h).map (atCut (active xs ys past)))
    (out : roster.out = PhaseRows.out (active xs ys past))
    (trim : Trim roster) {u : Word} (live : u ∈ trim.live) (len : 2 ≤ u.length) :
    ∃ x z qs, Whole (Dependencies.input xs ys past (disp past)) keep ⟨x,z,qs⟩ ∧
      (∃ y, Dependencies.Next (Dependencies.input xs ys past (disp past)) keep y z) ∧
      (u = (Wiring.red qs z).map (senderName dir) ∨
       u = flip ((Wiring.red qs z).map (senderName dir))) := by
  obtain ⟨x,z,qs,walk,read⟩ := roster_path vx vy labels ok sub face start out trim live len
  have ne : qs ≠ [] := by
    rintro rfl
    rcases read with rfl|rfl <;> simp [Wiring.red,flip] at len
  have last := reaches walk ne
  have slots := sender_ends (active xs ys past) dir walk
  have ends : [inlet (active xs ys past) dir x,outlet (active xs ys past) dir z] ⊆
      [entry roster.out u,exitSlot roster.out u] := by
    rw [out]
    rcases read with rfl|rfl
    · rw [slots.1,slots.2]
      exact List.Subset.refl _
    · rw [(turns _ _).1,(turns _ _).2,slots.1,slots.2]
      exact (List.Perm.swap _ _ _).subset
  have avoid {p : Int} := end_free (p := p) (active_ports vx vy ok) trim live
  refine ⟨x,z,qs,⟨?_,?_,?_,walk⟩,last,read⟩
  · obtain ⟨_,_,_,_,_,e,_⟩ := last
    exact (List.getElem?_eq_some_iff.mp e).choose
  · rintro ⟨y,j,e⟩
    exact avoid (ends (.head _)) (List.mem_flatMap.mpr
      ⟨_,List.mem_map_of_mem e.1,(edgePorts face e).subset (.tail _ (.head _))⟩)
  · rintro ⟨y,j,e⟩
    exact avoid (ends (.tail _ (.head _))) (List.mem_flatMap.mpr
      ⟨_,List.mem_map_of_mem e.1,(edgePorts face e).subset (.head _)⟩)

end Input
namespace Schedule.Sequence
open Input

theorem whole_row (s : Sequence xs ys past keep (disp past) h ws es i marks)
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (sub : keep ⊆ retained xs ys past) (face : Facing xs ys past (disp past) keep dir)
    (fired : List Nat) {u : Word} (live : u ∈ (s.x fired).live) (len : 2 ≤ u.length) :
    ∃ x z qs, Whole (Dependencies.input xs ys past (disp past)) keep ⟨x,z,qs⟩ ∧
      (∃ y, Dependencies.Next (Dependencies.input xs ys past (disp past)) keep y z) ∧
      (u = (Wiring.red qs z).map (senderName dir) ∨
       u = flip ((Wiring.red qs z).map (senderName dir))) :=
  roster_whole vx vy labels ok sub face s.ea s.oa (s.x fired) live len

/-- The trial's own coloring determines exactly which orientation is
used. No agreement hypothesis on a second coloring is needed. -/
theorem oriented_whole (s : Sequence xs ys past keep (disp past) h ws es i marks)
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (sub : keep ⊆ retained xs ys past) (face : Facing xs ys past (disp past) keep dir)
    (fired : List Nat) {u : Word} (live : u ∈ (s.x fired).live) (len : 2 ≤ u.length) :
    ∃ x z qs, Whole (Dependencies.input xs ys past (disp past)) keep ⟨x,z,qs⟩ ∧
      (∃ y, Dependencies.Next (Dependencies.input xs ys past (disp past)) keep y z) ∧
      u = if s.left.sign (outlet (active xs ys past) dir z)
        then (Wiring.red qs z).map (senderName dir)
        else flip ((Wiring.red qs z).map (senderName dir)) := by
  obtain ⟨x,z,qs,whole,last,read⟩ := s.whole_row vx vy labels ok sub face fired live len
  refine ⟨x,z,qs,whole,last,?_⟩
  have sign := Polarity.aligned (a := s.a) s.left.crosses live
  have ends := sender_ends (active xs ys past) dir whole.walk
  rw [s.oa] at sign
  rcases read with rfl|rfl
  · have yes := sign.2
    rw [ends.2] at yes
    rw [yes,if_pos rfl]
  · have no := sign.1
    rw [(Input.turns _ _).1,ends.2] at no
    rw [no,if_neg (by decide)]

end Schedule.Sequence
end BurntLimit.Rate
