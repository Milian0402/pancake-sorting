import rate.WindowOrder
import rate.PhaseStock

/-! Compare each additional edge of a timed execution with the inventory
just before a selected pair, for an arbitrary refinement of the clocks. -/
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

variable {newer older : List Phase} {p : Phase} {rs : List Request} {e : Int × Int}

private theorem earlier_cut (sub : rs ⊆ p.pairs) {j : Nat}
    (m : j ∈ spent older ∨ j ∈ rs.flatMap Phases.cuts) :
    ∃ v ∈ chosen (newer ++ p :: older), j ∈ Phases.cuts v ∧ (v ∈ chosen older ∨ v ∈ rs) := by
  rw [← Rate.spent_eq] at m
  rcases m with m|m
  · obtain ⟨v,mv,hit⟩ := List.mem_flatMap.mp m
    refine ⟨v,?_,hit,.inl mv⟩
    simp only [chosen,List.flatMap_append,List.flatMap_cons,List.mem_append]
    exact .inr (.inr mv)
  · obtain ⟨v,mv,hit⟩ := List.mem_flatMap.mp m
    exact ⟨v,List.mem_flatMap.mpr ⟨p,by simp,sub mv⟩,hit,.inr mv⟩

theorem unspent {j : Nat} (vy : Valid ys)
    (hist : Trace (readout xs ys) (requests xs ys) i h (newer ++ p :: older))
    (sub : rs ⊆ p.pairs) (init : j ∈ Incidences.initial xs ys)
    (free : j ∉ spent (newer ++ p :: older)) (hit : e ∈ PhaseRows.both (atCut (residual ys xs) j)) :
    PrefixEdges (residual ys xs) (Reassembly.target xs ys older) rs e := by
  obtain ⟨trace,sel⟩ := split_trace hist
  have clear : ¬ (j ∈ spent older ∨ j ∈ rs.flatMap Phases.cuts) := by
    intro m
    obtain ⟨_,hv,cut,_⟩ := earlier_cut (newer := newer) sub m
    rw [← Rate.spent_eq] at free
    exact free (List.mem_flatMap.mpr ⟨_,hv,cut⟩)
  exact prefix_live vy trace sel sub init (fun a => clear (.inl a)) (fun b => clear (.inr b)) hit

theorem made_before (vy : Valid ys)
    (hist : Trace (readout xs ys) (requests xs ys) i h (newer ++ p :: older))
    (sub : rs ⊆ p.pairs) (mv : v ∈ chosen (newer ++ p :: older))
    (le : win (readout xs ys) (newer ++ p :: older) v ≤ older.length)
    (take : v ∈ p.pairs → v ∈ rs)
    (hit : e ∈ internal (PhaseRows.out (residual ys xs))
      (row (readout xs ys) (newer ++ p :: older) v)) :
    PrefixEdges (residual ys xs) (Reassembly.target xs ys older) rs e := by
  obtain ⟨trace,sel⟩ := split_trace hist
  have nd := (hist.fresh (on_live xs ys)).1
  have made := (effects (readout xs ys) (residual ys xs) nd mv).1.subset hit
  apply prefix_static vy trace sel sub
  right
  rcases PhaseIndex.order (readout xs ys) nd mv with old|now|later
  · exact .inl (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem old.1,made⟩)
  · exact .inr (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem (take now.1),made⟩)
  · exact False.elim ((Nat.not_lt_of_le le) later)

theorem not_opened (vy : Valid ys)
    (hist : Trace (readout xs ys) (requests xs ys) i h (newer ++ p :: older))
    (sub : rs ⊆ p.pairs) (mv : v ∈ chosen (newer ++ p :: older))
    (le : older.length ≤ win (readout xs ys) (newer ++ p :: older) v)
    (skip : v ∉ rs)
    (hit : e ∈ openings (PhaseRows.out (residual ys xs))
      (row (readout xs ys) (newer ++ p :: older) v)) :
    PrefixEdges (residual ys xs) (Reassembly.target xs ys older) rs e := by
  obtain ⟨trace,sel⟩ := split_trace hist
  obtain ⟨nd,init⟩ := hist.fresh (on_live xs ys)
  obtain ⟨j,mj,side⟩ := List.mem_flatMap.mp
    ((effects (readout xs ys) (residual ys xs) nd mv).2.subset hit)
  have used := nd
  rw [← Rate.spent_eq] at used init
  have clear : ¬ (j ∈ spent older ∨ j ∈ rs.flatMap Phases.cuts) := by
    intro m
    obtain ⟨a,ma,cut,earlier⟩ := earlier_cut (newer := newer) sub m
    have eq := Mounting.unique_part used ma mv cut mj
    subst a
    exact Nat.not_lt_of_le le (old_lt _ nd (earlier.resolve_right skip))
  exact prefix_live vy trace sel sub (init (List.mem_flatMap.mpr ⟨_,mv,mj⟩))
    (fun a => clear (.inl a)) (fun b => clear (.inr b)) side

end Schedule.Sequence
end BurntLimit.Rate
