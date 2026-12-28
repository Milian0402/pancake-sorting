import rate.Straight
import rate.SharedMountain

/-!
A stretch of original cuts at or after a nontrivial row has no
initial or early splits. Two such stretches from different trials
can be compared when they meet at the same observed terminal.
-/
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

open ComponentOrder
variable {d : View}

def Stretch (d : View) (z lo hi : Nat) : Prop :=
  ∃ (f : Instructions) (v : State),
    d = view A sys.pool (arrows sys.pool v) z ∧ hi < (A).vs.length ∧
    ∀ k, lo ≤ k → k ≤ hi → k ∉ IdealRows.changes xs ys sys.past D h ∧
      ¬ Early A sys.pool sys.intervals f v k

theorem stretch (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      Refined s.a.out (s.x fired).live s.left.time τ →
      u ∈ (s.x fired).live → 2 ≤ u.length → lo ≤ hi →
      (∀ k, lo ≤ k → k ≤ hi → Remaining (s.x fired).live τ (τ u) k) →
      Stretch sys (view A sys.pool kept z) z lo hi := by
  intro plan w kept good s ref mu len le pending
  let v := Windows.strip w.wheels (w.stateAt i)
  have read : arrows sys.pool v = kept := Thinning.selected w good.mem
  refine ⟨w.f,v,by rw [read],?_,?_⟩
  · obtain ⟨row,m,_,hit⟩ := pending hi le (Nat.le_refl _)
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hit
    simpa [Dependencies.input,sites,ids] using
      (s.input_sites vx vy good.contacts fired m a ma).2.1
  intro k l r
  obtain ⟨row,m,after,hit⟩ := pending k l r
  refine ⟨?_,fun early => Nat.not_lt_of_le after
    (early_before_all vx vy labels ne hh hn sys test i good.mem s ref m hit early mu len)⟩
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp hit
  exact (s.input_sites vx vy good.contacts fired m a ma).2.2

variable {keep : List Nat} {low high : Nat}

include vx vy labels hh in
theorem Stretch.join
    (ok : Admissible xs ys (Reassembly.readout xs ys) h sys.past sys.bad sys.pieces keep)
    (l : Stretch sys d z lo hi) (r : Stretch sys d z low high)
    (left : lo ≤ z) (left' : z ≤ hi) (right : low ≤ z) (right' : z ≤ high) :
    ∃ seen, Centers.Interval (board A R seen) lo high := by
  obtain ⟨f,v,fv,_,a⟩ := l
  obtain ⟨g,w,gw,lt,b⟩ := r
  refine ⟨_,shared_mountain vx vy labels hh sys ok f g v w (fv.symm.trans gw)
    left right' lt ?_ (fun k m n => (a _ m (by omega)).2) (fun k m n => (b _ (by omega) n).2)⟩
  intro k m n
  rcases Nat.le_total k z with after|before
  · exact (a k m (by omega)).1
  · exact (b k (by omega) n).1

end Input
end BurntLimit.Rate
