import rate.Follow
import rate.Arms
import rate.JumpView

/-! A record of the contacts traversed by a link from a terminal.
At the initial terminal either side is allowed. Each later terminal
has a fixed arrival side determined by the preceding contact. -/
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
variable {ws : Chain} {t : Nat} {b : Dependencies.Board} {dir : Nat → Bool} {keep : List Nat}
    {d : View} {p q : Int} {rows : List Nat}

variable {v : Word} {a₁ a₂ b₁ b₂ : Nat}
local notation "F" => Classical.choose (facing sys.wire.ok)

local notation "U" => forwardWord sys d z
variable {c e j k m n : Nat} {r : Int}
open Trimming

structure Leg (d : View) (z c m x : Nat) : Prop where
  arm : Arm sys d c x
  current : c = z → CurrentArm sys d c x
  gap : ∀ y ∈ (forwardWord sys d z).map visitIndex, min x c < y → y < max x c → False
  inward : x ∉ (forwardWord sys d z).map visitIndex →
    (R x = true ∧ x < c) ∨ (R x = false ∧ c < x)
  start : m = if x < c then c else c+1

theorem Leg.forced (a : Leg sys d z c m x) (b : Leg sys d z c n y) :
    InwardIf R x y c :=
  fun lo hi => a.inward (fun mem => b.gap x mem lo hi)

include vx vy labels in
theorem Leg.same (a : Leg sys d z c m x) (b : Leg sys d z c n y) (side : c = z ∨ m = n) :
    x = y ∧ m = n := by
  have eq : x = y := by
    rcases side with h|h
    · exact CurrentArm.unique vx vy labels sys (a.current h) (b.current h)
        (a.forced sys b) (b.forced sys a)
    · have l := a.start
      have r := b.start
      apply Arm.same_side vx vy labels sys a.arm b.arm _ (a.forced sys b) (b.forced sys a)
      split at l <;> split at r <;> omega
  exact ⟨eq,by rw [a.start,b.start,eq]⟩

include vx vy labels in
theorem Leg.forward (a : Leg sys d z c m x) (left : Edge A d.selected x i y)
    (right : Edge A d.selected x j k) : y = k := by
  obtain ⟨keep,ok,rfl⟩ := a.arm.valid
  have sound := sound_input vx vy labels ok (Reassembly.positioned vy _ _)
  exact (Dependencies.forward sound
    (i := i) (j := j) ⟨selected_sub _ _ _ _ left.1,left.2⟩
      ⟨selected_sub _ _ _ _ right.1,right.2⟩).2

inductive Trail (d : View) (z : Nat) : Nat → Nat → Int → Prop
  | finish {c m : Nat} {q : Int} (arm : Leg sys d z c m (visitIndex q))
      (mem : visitIndex q ∈ (forwardWord sys d z).map visitIndex)
      (nz : q ≠ 0) (sgn : q < 0 ↔ visitIndex q < c) :
      Trail d z c m q
  | move {c m x y i : Nat} {q : Int} (arm : Leg sys d z c m x)
      (past : x ∉ (forwardWord sys d z).map visitIndex)
      (edge : Edge A d.selected x i y)
      (tail : Trail d z y (y + (!F y).toNat) q) :
      Trail d z c m q

private theorem signed_eq (p q : Int) (same : visitIndex p = visitIndex q) (np : p ≠ 0)
    (nq : q ≠ 0) (sign : p < 0 ↔ q < 0) : p = q := by
  have e : p.natAbs = q.natAbs := by
    clear sign
    unfold visitIndex at same
    omega
  by_cases h : p < 0
  · have l := sign.mp h
    clear sign
    omega
  · have l : ¬ q < 0 := fun v => h (sign.mpr v)
    clear sign
    omega

include vx vy labels in
theorem Trail.determined (first : Trail sys d z c m q) (second : Trail sys d z c n r)
    (side : c = z ∨ m = n) : m = n ∧ q = r := by
  induction first generalizing n r with
  | @finish c m q a mem nz sgn =>
    cases second with
    | finish b _ nz' sgn' =>
      obtain ⟨same,eq⟩ := Leg.same vx vy labels sys a b side
      have sign : q < 0 ↔ r < 0 := sgn.trans (by rw [same];exact sgn'.symm)
      exact ⟨eq,signed_eq q r same nz nz' sign⟩
    | move b past _ _ =>
      apply False.elim
      apply past
      rw [← (Leg.same vx vy labels sys a b side).1]
      exact mem
  | @move c m x y i q a past edge _ ih =>
    cases second with
    | finish b mem _ _ =>
      apply False.elim
      apply past
      rw [(Leg.same vx vy labels sys a b side).1]
      exact mem
    | move b _ next tail =>
      obtain ⟨same,eq⟩ := Leg.same vx vy labels sys a b side
      rw [← same] at next
      have e := Leg.forward vx vy labels sys a edge next
      rw [← e] at tail
      exact ⟨eq,(ih tail (.inr rfl)).2⟩

end Input
end BurntLimit.Rate
