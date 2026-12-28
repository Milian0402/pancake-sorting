import rate.BlockIndex

/-!
Project an input link to the numbered blocks of the original stack.
Later visits use their own cut, earlier adjacencies use their contact,
and no fixed bond contributes a step between distinct blocks.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks
open scoped Classical

namespace Input
open Mounting

variable {xs ys : Word} {k : Nat} {past : List Phase}
    {i j a b : Int} {pos : Nat → Nat} {u : Word}

def sideIndex (z : Int) := visitIndex z + (decide (z < 0)).toNat

def Passage (ws : Chain) (τ : Word → Nat) (t : Nat) (i j : Int) : Prop :=
  ∀ P : Nat → Prop,
    (∀ w ∈ ws, t < τ w → ∀ z ∈ w, P (visitIndex z) ↔ P (visitIndex z + 1)) →
    (∀ w ∈ ws, τ w < t → ∀ a b, (a,b) ∈ directed w →
      (P (sideIndex a) ↔ P (sideIndex (-b)))) →
    P (sideIndex (-i)) → P (sideIndex j)

theorem Numbered.eval (num : Numbered xs ys past pos) (nz : i ≠ 0)
    (id : visitIndex i ∈ ids (active xs ys past)) :
    pos (PhaseRows.out (active xs ys past) i).natAbs = sideIndex i := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => contradiction
    | succ n =>
      have e := num.ends n id false
      simp [sideIndex,visitIndex,endpoint,PhaseRows.out] at e ⊢
      exact e
  | negSucc n =>
    have e := num.ends n id true
    simp [sideIndex,visitIndex,endpoint,PhaseRows.out] at e ⊢
    exact e

private theorem swap {P : Nat → Prop} {x y : Int}
    (hit : (a,b) ∈ bond x y) (tr : P (pos x.natAbs) ↔ P (pos y.natAbs)) :
    P (pos a.natAbs) ↔ P (pos b.natAbs) := by
  simp [bond] at hit
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact tr
  · simpa using tr.symm

def Real (es : Edges) (u : Word) := ∀ z ∈ u, z ≠ 0 ∧ visitIndex z ∈ ids es

theorem Numbered.open_step (num : Numbered xs ys past pos)
    (ok : Real (active xs ys past) u) {P : Nat → Prop}
    (step : ∀ z ∈ u, P (visitIndex z) ↔ P (visitIndex z+1))
    (edge : (a,b) ∈ openings (PhaseRows.out (active xs ys past)) u) :
    P (pos a.natAbs) ↔ P (pos b.natAbs) := by
  obtain ⟨z,mz,hit⟩ := List.mem_flatMap.mp edge
  obtain ⟨ne,id⟩ := ok z mz
  apply swap hit
  rw [Int.natAbs_neg,num.eval ne id,num.eval (by omega) (by simpa [visitIndex] using id)]
  have cross := step z mz
  by_cases h : z < 0
  · simpa [sideIndex,visitIndex,h,show ¬ 0 < z by omega] using cross.symm
  · simpa [sideIndex,visitIndex,h,show 0 < z by omega] using cross

theorem Numbered.join_step (num : Numbered xs ys past pos)
    (ok : Real (active xs ys past) u) {P : Nat → Prop}
    (step : ∀ x y, (x,y) ∈ directed u → (P (sideIndex x) ↔ P (sideIndex (-y))))
    (edge : (a,b) ∈ internal (PhaseRows.out (active xs ys past)) u) :
    P (pos a.natAbs) ↔ P (pos b.natAbs) := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    cases u with
    | nil => contradiction
    | cons y u =>
      rw [internal,Batching.joins,Int.neg_neg] at edge
      rcases List.mem_append.mp edge with hit | rest
      · obtain ⟨ne,id⟩ := ok x (.head _)
        obtain ⟨ney,idy⟩ := ok y (.tail _ (.head _))
        apply swap hit
        rw [Int.natAbs_neg,num.eval ne id,num.eval (by omega) (by simpa [visitIndex] using idy)]
        exact step x y (.head _)
      exact ih (fun z m => ok z (.tail _ m)) (fun x y m => step _ _ (.tail _ m)) rest

end Input

namespace Schedule.Sequence
open Input Mounting
variable {xs ys : Word} {h i : Nat} {ps : List Piece} {keep : List Nat}
    {past : List Phase} {ws : List Wheel} {es : List End} {marks : Word}
    {disp : List Phase → Display} {bad : Nat → Bool} {τ : Word → Nat} {u : Word}

theorem input_sites (s : Sequence xs ys past keep (disp past) h ws es i marks)
    (vx : Valid xs) (vy : Valid ys) (ok : Admissible xs ys disp h past bad ps keep)
    (fired : List Nat) (m : u ∈ (s.x fired).live) (z : Int) (mz : z ∈ u) :
    z ≠ 0 ∧ visitIndex z ∈ ids (active xs ys past) ∧
      visitIndex z ∉ IdealRows.changes xs ys past (disp past) h := by
  have a := (s.x fired).single_use (active_ports vx vy ok)
  have f : z ∈ (s.x fired).live.flatten := List.mem_flatten.mpr ⟨u,m,mz⟩
  have indices := input_indices vx vy ok s.a s.ea s.oa
  have live := (s.x fired).indices.subset (List.mem_append_left _ (List.mem_map_of_mem f))
  have once := List.nodup_append.mp (indices.symm.nodup List.nodup_range)
  exact ⟨fun h => a.2 (List.mem_append_left _ (h ▸ f)),
    indices.subset (List.mem_append_right _ live),fun early => once.2.2 _ early _ live rfl⟩

theorem passage (s : Sequence xs ys past keep (disp past) h ws es i marks)
    (vx : Valid xs) (vy : Valid ys) (ok : Admissible xs ys disp h past bad ps keep)
    (fired : List Nat) (m : u ∈ (s.x fired).live) {a b : Int}
    (ma : a.natAbs ∈ u.map Int.natAbs) (mb : b.natAbs ∈ u.map Int.natAbs)
    (link : LinkedAt (common xs ys ++ Tally.both (s.y fired).saved) s.a.out
      (s.x fired).live τ (τ u) a b) :
    Passage (s.x fired).live τ (τ u) a b := by
  obtain ⟨pos,num⟩ := numbered vx vy ok.trace
  have real : ∀ w ∈ (s.x fired).live, Input.Real (active xs ys past) w := by
    intro w mw z mz
    obtain ⟨ne,id,_⟩ := s.input_sites vx vy ok fired mw z mz
    exact ⟨ne,id⟩
  let out := PhaseRows.out (active xs ys past)
  have read (z : Int) (mem : z.natAbs ∈ u.map Int.natAbs) :
      pos (out z).natAbs = sideIndex z := by
    obtain ⟨c,hc,e⟩ := List.mem_map.mp mem
    obtain ⟨ne,id⟩ := real _ m c hc
    apply num.eval (by omega)
    simpa [visitIndex,e] using id
  intro P later before seed
  rw [s.oa] at link
  have start := read (-a) (by simpa using ma)
  rw [← start] at seed
  rw [← read b mb]
  refine link (fun n => P (pos n)) ?_ seed
  intro x y edge
  rcases edge with fixed | ⟨w,mw,⟨old,hit⟩|⟨new,hit⟩⟩
  · apply iff_of_eq
    apply congrArg P
    apply num.fixed
    rcases List.mem_append.mp fixed with c|c
    · exact List.mem_append_left _ c
    exact List.mem_append_right _ ((s.y fired).stock.subset (List.mem_append_left _ c))
  · exact num.join_step (real _ mw) (before w mw old) hit
  · exact num.open_step (real _ mw) (later w mw new) hit

end Schedule.Sequence
end BurntLimit.Rate
