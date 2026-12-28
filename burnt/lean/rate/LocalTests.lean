import rate.StaticTests
import rate.LocalPolicy

/-!
A sufficient route through the timed row tests. Use a single ranked
policy on the input and containment in the corresponding phase on the
target. The final proof via sampled rosters is in rate/SharpDiameter.lean.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Mounting
open Assembly Phases Wiring Timing FinalSteps Readings Clocks
namespace Schedule
variable {xs ys : Word} {h i W : Nat} {ps : List Piece} {keep fired : List Nat}
    {past : List Phase} {disp : List Phase → Display} {bad : Nat → Bool}
    {p : Pool xs.length h} {right : Nat → Bool} {us : List Interval}
    {r : Wiring.Local (Dependencies.input xs ys past (disp past)) p ps right}
    {part : Partition (Dependencies.input xs ys past (disp past)) (available p) us}
    {w : Work r part (clocks h) W}

def Draft.Matches (t : Draft w i) (M : ComponentOrder.Model) : Prop :=
  let fired := w.fired i
  let seq := t.rows
  let board := Dependencies.input xs ys past (disp past)
  let fixed := common xs ys ++ both (seq.y fired).saved
  let us := (seq.x fired).live
  (∀ τ, Refined seq.a.out us seq.left.time τ → ∀ u ∈ us, 2 ≤ u.length →
    ∃ k, M.Realizes (ComponentOrder.view board p (p.kept w.trials i) k)
      u (LinkedAt fixed seq.a.out us τ (τ u))) ∧
  ByPhase xs ys (common xs ys ++ both (seq.x fired).saved) (seq.y fired).live seq.right.time

theorem Draft.presented_of_matches (t : Draft w i) (M : ComponentOrder.Model)
    (vy : Valid ys) (ne : ys ≠ [])
    (ok : Admissible xs ys disp h past bad ps (p.kept w.trials i))
    (nx : xs.map Int.natAbs ⊆ List.range' 1 xs.length)
    (ny : ys.map Int.natAbs ⊆ List.range' 1 ys.length)
    (laid : t.LaidOut) (matchup : t.Matches M) : t.Presented := by
  obtain ⟨_,l,_⟩ := laid
  apply t.presented_of_rosters vy ok nx ny _ (matchup.2.target vy ne l t.rows.ob)
  intro τ ord u m
  by_cases len : 2 ≤ u.length
  · obtain ⟨k,read⟩ := matchup.1 τ ord u m len
    exact M.accepted _ read
  refine ⟨0,0,?_⟩
  intro i j mi mj diff _
  cases u with
  | nil => contradiction
  | cons x u =>
    have : u = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at len;omega)
    subst u
    exact False.elim (diff ((List.mem_singleton.mp mi).trans (List.mem_singleton.mp mj).symm))

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)

def Matches : Prop :=
  ∀ s : System xs ys h, ∃ M : ComponentOrder.Model,
    let plan := s.policy vx vy hh M.test
    let w := s.work vx vy labels ne hh hn plan
    ∀ i, ∀ good : s.Good vx vy labels ne hh hn plan i, s.Small w.trials i →
      (layouts vx vy labels ne hh hn s plan good).choose.Matches M

theorem matches_present (nx : xs.map Int.natAbs ⊆ List.range' 1 xs.length)
    (checks : Matches vx vy labels ne hh hn) : Presentations vx vy labels ne hh hn := by
  have eq : xs.length = ys.length := by simpa using labels.length_eq
  have ny : ys.map Int.natAbs ⊆ List.range' 1 ys.length := by
    rw [← eq]
    exact labels.symm.subset.trans nx
  intro sys
  obtain ⟨M,work⟩ := checks sys
  refine ⟨M.test,?_⟩
  intro plan wk i good small
  exact Draft.presented_of_matches _ M vy ne good.contacts nx ny
    (layouts vx vy labels ne hh hn sys plan good).choose_spec (work i good small)

end Schedule

def LocalTests : Prop :=
    ∀ h : Nat, ∀ hh : 4 ≤ h, ∀ n : Nat, ∀ xs : List Int,
      ∀ perm : (xs.map Int.natAbs).Perm (List.range' 1 n),
      let N := n - commonCount xs (sorted n)
      n ≤ 4*N → 20000*h^3*(h.log2+1) ≤ N.log2.log2 →
        ∀ le : h ≤ xs.length, ∀ vy : Valid (sorted n),
        ∀ labels : (xs.map Int.natAbs).Perm ((sorted n).map Int.natAbs),
        ∀ ne : sorted n ≠ [], Schedule.Matches (valid_of_labels perm) vy labels ne hh le

theorem presentations_of_local_tests (tests : LocalTests) : StaticPresentations := by
  intro h hh n xs perm N cap bound le vy labels ne
  have eq : xs.length = n := by simpa using perm.length_eq
  apply Schedule.matches_present _ _ _ _ _ _ _ (tests h hh n xs perm cap bound le vy labels ne)
  rw [eq]
  exact perm.subset

end BurntLimit.Rate
