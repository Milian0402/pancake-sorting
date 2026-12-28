import rate.PhaseTime
import rate.OpenIndex
import rate.OneSide

/-!
Realize the target phase test on every faithful timed roster, after any
withdrawal. The preceding requests in the current phase are exactly
those with earlier refined times. Withdrawn contacts may contribute
extra edges to this comparison inventory, which is harmless for the
one-sided reachability test.
-/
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

theorem phase_test (s : Sequence xs ys past keep display h ws es i marks)
    (vx : Valid xs) (vy : Valid ys)
    (ok : Admissible xs ys (readout xs ys) h past bad ps keep)
    (sub : keep ⊆ retained xs ys past)
    (faith : s.Faithful (readout xs ys)) (fired : List Nat) :
    ByPhase xs ys (common xs ys ++ Tally.both (s.x fired).saved)
      (s.y fired).live s.right.time := by
  intro τ ord a b mem
  obtain ⟨u,hu,eq⟩ := recover vy ok faith mem
  obtain ⟨newer,p,older,split,here⟩ := PhaseIndex.locate hu.1
  subst past
  have hist := ok.trace
  obtain ⟨tr,sel⟩ := split_trace hist
  have nd := (hist.fresh (on_live xs ys)).1
  obtain ⟨idx,vis⟩ := PhaseIndex.index (readout xs ys) nd here
  let f := row (readout xs ys) (newer ++ p :: older)
  let rs := p.pairs.filter (fun v => decide (τ (f v) < τ [a,b]))
  have incl : rs ⊆ p.pairs := List.filter_sublist.subset
  obtain ⟨rest,perm⟩ := PhaseIndex.before (τ := τ) here _ eq
  refine ⟨_,_,older,p,rs,u,rest,tr,sel,perm,eq.trans vis,?_⟩
  intro e hit
  rcases hit with fixed | ⟨w,mw,timing⟩
  · rcases List.mem_append.mp fixed with shared | saved
    · exact prefix_static vy tr sel incl (.inl shared)
    obtain ⟨j,mj,side⟩ := s.saved_opening vx vy ok fired saved
    obtain ⟨init,free⟩ := List.mem_filter.mp (sub mj)
    exact unspent vy hist incl init (of_decide_eq_true free) side
  have len := s.short_target vy ok fired w mw
  match w with
  | [] =>
    rcases timing with ⟨_,m⟩ | ⟨_,m⟩ <;> contradiction
  | [z] =>
    rcases timing with ⟨_,m⟩ | ⟨_,m⟩
    · contradiction
    obtain ⟨init,side⟩ := s.live_opening vy ok fired mw m
    exact unspent vy hist incl init (s.solo_free vy ok fired mw) side
  | [x,y] =>
    obtain ⟨v,hv,eq'⟩ := recover vy ok faith mw
    rw [eq',eq] at timing
    rcases timing with ⟨lt,m⟩ | ⟨lt,m⟩
    · refine made_before vy hist incl hv.1 ?_ ?_ m
      · rw [← idx]
        exact Nat.le_of_not_gt (fun l => Nat.lt_asymm lt (hu.earlier hv ord l))
      · intro pair
        apply List.mem_filter.mpr
        refine ⟨pair,decide_eq_true ?_⟩
        rw [eq]
        exact lt
    · refine not_opened vy hist incl hv.1 ?_ ?_ m
      · rw [← idx]
        exact Nat.le_of_not_gt (fun l => Nat.lt_asymm lt (hv.earlier hu ord l))
      · intro err
        have before : τ (f v) < τ [a,b] := of_decide_eq_true (List.mem_filter.mp err).2
        rw [eq] at before
        exact Nat.lt_asymm lt before
  | _::_::_::_ => simp at len

end Schedule.Sequence

theorem Schedule.blue : Schedule.Blue := by
  intro xs ys h vx vy labels ne hh hn sys plan i good t hf
  exact t.rows.phase_test vx vy good.contacts
    (Tally.selected vx vy labels sys.pre good.mem) hf _

end BurntLimit.Rate
