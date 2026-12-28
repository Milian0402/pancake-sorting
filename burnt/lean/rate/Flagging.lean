import rate.Domains

/-!
Physical domain of the clock. Keeping a link consumes its two ends.
Every other end of the active input cuts has exactly one clock entry.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Assembly Phases Wiring Timing FinalSteps
namespace Domains

variable {xs ys : Word} {h i W : Nat} {ps : List Piece} {keep : List Nat} {past : List Phase}
    {d : Display} {p : Pool xs.length h} {right dir : Nat → Bool} {us : List Interval}
    {r : Wiring.Local (Dependencies.input xs ys past d) p ps right}
    {part : Partition (Dependencies.input xs ys past d) (available p) us} {q : Parameters h}

private theorem portPairs (blue : Edges) (d : Display) (ls : List Link) :
    (ls.flatMap (namePair blue d)).Perm ((ls.map Link.blue).flatMap (endsAt blue)) := by
  induction ls with
  | nil => exact .nil
  | cons l ls ih =>
    rw [List.flatMap_cons,List.map_cons,List.flatMap_cons]
    refine List.Perm.append ?_ ih
    cases t : d.reversed l.blue
    · simp [namePair,tailSlot,headSlot,t,endsAt,ports,endpoint]
      exact .swap _ _ _
    · simp [namePair,tailSlot,headSlot,t,endsAt,ports,endpoint]

private theorem view (part : Partition (Dependencies.input xs ys past d) (available p) us)
    (f : Instructions) (R : Nat) (keep : List Nat) (dir : Nat → Bool) :
    let b := Dependencies.input xs ys past d
    let a := Incidences.active xs ys past
    let c := residual ys xs
    let ss := (us.map (f.segment b)).map (localize b R)
    (ss.flatMap (flags a c d dir keep)).Perm
      (us.flatMap (intervalEnds a dir) ++ (((us.flatMap Interval.steps).map Link.blue).filter
        (fun j => j ∉ keep)).flatMap (endsAt c)) := by
  intro b a c
  suffices ∀ vs : List Interval, vs ⊆ us →
      (((vs.map (f.segment b)).map (localize b R)).flatMap (flags a c d dir keep)).Perm
        (vs.flatMap (intervalEnds a dir) ++ (((vs.flatMap Interval.steps).map Link.blue).filter
          (fun j => j ∉ keep)).flatMap (endsAt c)) from this _ (fun _ m => m)
  intro vs sub
  induction vs with
  | nil => exact .nil
  | cons u vs ih =>
    have first := (part.paths u (sub (.head _))).walk.first
    have same : flags a c d dir keep (localize b R (f.segment b u)) =
        inlet a dir u.start :: ((u.steps.filter (Segment.openAt keep)).flatMap (namePair c d)
          ++ [outlet a dir u.finish]) := by
      rw [flags,Segment.boundaries_eq]
      have e : (localize b R (f.segment b u)).links = u.steps := f.links b u
      rw [e]
      change inlet a dir (front u.steps u.finish) :: _ = _
      rw [first]
      rfl
    have ports := portPairs c d (u.steps.filter (Segment.openAt keep))
    have step := ih (fun _ m => sub (.tail _ m))
    rw [List.map_cons,List.map_cons,List.flatMap_cons,same,List.flatMap_cons,List.flatMap_cons,
      List.map_append,List.filter_append,List.flatMap_append,List.filter_map]
    apply List.perm_iff_count.mpr
    intro z
    have old := List.perm_iff_count.mp step z
    have new := List.perm_iff_count.mp ports z
    unfold Segment.openAt at new ⊢
    simp only [List.count_append,List.count_cons,List.count_nil,intervalEnds,Function.comp_def] at old new ⊢
    omega

theorem partitioned (w : Work r part q W) (mem : i ∈ p.trials w.trials)
    (face : Facing xs ys past d (available p) dir) :
    let a := Incidences.active xs ys past
    (domain w a (residual ys xs) d dir i ++
      (picked xs ys (p.kept w.trials i)).flatMap ports).Perm (a.flatMap ports) := by
  intro a
  let c := residual ys xs
  let k := p.kept w.trials i
  have nd : (available p).Nodup := List.filter_sublist.nodup r.distinct
  have sub : k.Sublist (available p) := by
    unfold k
    rw [← Thinning.selected w mem]
    exact selected_sub _ _
  have split := remove_reserved nd (sub.nodup nd) sub.subset
  have ls := IdealRows.labels part r.ok nd r.present
  have old := boundaries face part r.toStatic nd rfl
  have sides := (ls.filter (fun j => decide (j ∉ k))).flatMap_right (endsAt c)
  have visible := view part w.f q.R k dir
  have flags_only := visible.trans (sides.append_left _)
  have by_slot := split.flatMap_right (endsAt c)
  rw [List.flatMap_append] at by_slot
  have openEnds := (by_slot.trans List.perm_append_comm).symm
  rw [picked,List.flatMap_map]
  refine ((flags_only.append_right (k.flatMap (endsAt c))).trans
    (List.Perm.of_eq (List.append_assoc ..))).trans ?_
  exact (openEnds.append_left _).trans old.symm

end Domains
end BurntLimit.Rate
