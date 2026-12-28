import rate.NumberPass
import rate.EarlyRoles

/-! The mountain condition holds on intervals of surviving cuts from
the current row and later ones, for every refinement of their times. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks
open scoped Classical

namespace Input
open Dependencies Mounting

variable {xs ys : Word} {h i x y z lo hi : Nat} {u a : Word} {τ : Word → Nat} {fired : List Nat}
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "R" => Dependencies.direction xs ys sys.past D

def Remaining (live : Chain) (τ : Word → Nat) (t x : Nat) :=
  ∃ w ∈ live, t ≤ τ w ∧ x ∈ w.map visitIndex

theorem trial_interval (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      Refined s.a.out (s.x fired).live s.left.time τ →
      u ∈ (s.x fired).live → 2 ≤ u.length → lo ≤ hi →
      (∀ k, lo ≤ k → k ≤ hi → Remaining (s.x fired).live τ (τ u) k) →
      Centers.Interval (board A R kept) lo hi := by
  intro plan w kept good s ref mu len le pending
  let v := Windows.strip w.wheels (w.stateAt i)
  have read : arrows sys.pool v = kept := Thinning.selected w good.mem
  have real (k : Nat) (l : lo ≤ k) (r : k ≤ hi) :
      k ∈ ids (active xs ys sys.past) ∧ k ∉ IdealRows.changes xs ys sys.past D h := by
    obtain ⟨z,m,_,hit⟩ := pending k l r
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hit
    exact (s.input_sites vx vy good.contacts fired m a ma).2
  rw [← read]
  apply physical_interval vx vy labels sys.pre sys.wire sys.part good.contacts w.f v
  · simpa [Dependencies.input,sites,ids] using (real hi le (Nat.le_refl _)).1
  · exact fun k l r => (real k l r).2
  · intro k l r early
    obtain ⟨z,m,after,hit⟩ := pending k l r
    exact Nat.not_lt_of_le after
      (early_before_all vx vy labels ne hh hn sys test i good.mem s ref m hit early mu len)

end Input
end BurntLimit.Rate
