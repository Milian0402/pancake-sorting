import rate.LegPath

/-! Read the sides of the two end cuts of a segment. -/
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

theorem Along.sides (seg : Along ws τ t m n) (l : c ≤ m) (r : m ≤ c+1)
    (a : x ≤ n) (b : n ≤ x+1) (first : ¬Later ws τ t c) (last : ¬Later ws τ t x) (ne : x ≠ c) :
    (m = if x < c then c else c+1) ∧ (n = if x < c then x+1 else x) := by
  by_cases lt : x < c
  · rw [if_pos lt,if_pos lt]
    have h : ¬ c < m := fun k => first (seg.symm.barrier (by omega) k)
    have h' : ¬ n ≤ x := fun k => last (seg.symm.barrier k (by omega))
    omega
  · rw [if_neg lt,if_neg lt]
    have h : ¬ m ≤ c := fun k => first (seg.barrier k (by omega))
    have h' : ¬ x < n := fun k => last (seg.barrier (by omega) k)
    omega

theorem Along.cannot (path : Along ws τ t (x + (!dir x).toNat) (x + (dir x).toNat))
    (no : ¬Later ws τ t x) : False := by
  cases e : dir x
  · simp [e] at path
    exact no (path.symm.barrier (Nat.le_refl _) (by omega))
  · simp [e] at path
    exact no (path.barrier (Nat.le_refl _) (by omega))

theorem Along.end_sign
    (e : sideIndex q = if visitIndex q < c then visitIndex q + 1 else visitIndex q) :
    q < 0 ↔ visitIndex q < c := by
  unfold sideIndex at e
  by_cases neg : q < 0 <;> simp [neg] at e ⊢ <;> omega

theorem sender_direction
    (sub : keep ⊆ available sys.pool) (edge : Edge A keep x i y) :
    R x = F x := by
  have seen := (facing sys.wire.ok).choose_spec.out x i y ⟨sub edge.1,edge.2⟩
  apply (tail_direction _ seen (by simp [tailSlot,onRight])).2
  obtain ⟨site,hit,mem⟩ := edge.2.1
  rw [siteAt,hit]
  exact sys.wire.ok.normal site (List.mem_of_getElem? hit) _ mem (sub edge.1)

theorem points_to
    (sub : keep ⊆ available sys.pool) (edge : Edge A keep x i y) (diff : x ≠ c)
    (e : x + (F x).toNat = if x < c then x + 1 else x) :
    (R x = true ∧ x < c) ∨ (R x = false ∧ c < x) := by
  rw [sender_direction sys sub edge]
  cases dir : F x <;> simp [dir] at e ⊢ <;> omega

theorem stop_at_goal (i : Nat) (order : AdmissibleOrder sys test) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
    visitIndex q ∈ u.map visitIndex → sends A kept (visitIndex q) →
    Past live τ (τ u) y →
    Chase live τ (τ u) (Contact A F kept live τ (τ u)) (sideIndex q) (y + (!F y).toNat) →
    Terminal A kept y := by
  intro plan w kept good s live ref mu len mq send past walk
  have valid := s.a.single_use (active_ports vx vy good.contacts)
  have nd : (live.flatten.map visitIndex).Nodup := (List.nodup_append.mp
    ((s.x (w.fired i)).indices.symm.nodup (index_once valid))).1
  rintro ⟨dest,j,edge⟩
  have old : Used live τ (τ u) y := by
    obtain ⟨v,mv,n,lt,my⟩ := past
    exact ⟨v,mv,n,Nat.le_of_lt lt,my⟩
  cases walk with
  | stop along =>
    have eq := separated_senders vx vy labels ne hh hn sys test order i good s ref old
      ⟨j,edge.1,edge.2.1⟩ ⟨u,mu,len,Nat.le_refl _,mq⟩ send
      (near _ _).1 (near _ _).2 (near _ _).1 (near _ _).2 along
    subst y
    exact past_disjoint nd past ⟨u,mu,Nat.le_refl _,mq⟩
  | step along contact _ =>
    obtain ⟨x,k,_,e,⟨v,mv,n,lt,mx,_⟩,rfl,_⟩ := contact
    have eq := separated_senders vx vy labels ne hh hn sys test order i good s ref old
      ⟨j,edge.1,edge.2.1⟩ ⟨v,mv,n,Nat.le_of_lt lt,mx⟩ ⟨k,e.1,e.2.1⟩
      (near _ _).1 (near _ _).2 (near _ _).1 (near _ _).2 along
    subst x
    exact Along.cannot (dir := F) along (old.no_later nd)

end Input
end BurntLimit.Rate
