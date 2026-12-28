import rate.CycleSafety
import rate.Chase
import rate.FreePrefix

/-! A segment of unopened cuts is incident to at most one sender
already used or being processed now. -/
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
theorem edge_center (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      Refined s.a.out (s.x fired).live s.left.time τ →
      u ∈ (s.x fired).live → 2 ≤ u.length → x ∈ u.map visitIndex →
      sends A kept x →
      lo ≤ x → x ≤ hi →
      (∀ k, lo ≤ k → k ≤ hi → FacesNext R x k → Remaining (s.x fired).live τ (τ u) k) →
      Centers.Center (board A R kept) lo hi x := by
  intro plan w kept good s ref mu long mx send left right span
  have tail : Has A x := by
    obtain ⟨j,_,site⟩ := send
    exact ⟨j,site⟩
  have away {y : Nat} (l : lo ≤ y) (r : y ≤ hi)
      (face : (R x = true ∧ y = x+1) ∨ (R x = false ∧ x = y+1)) :
      ¬ Has A y := by
    obtain ⟨v,mv,le,my⟩ := span y l r face
    obtain ⟨_,_,_,_,_,_,_,_,_,none,_⟩ :=
      live_order vx vy labels ne hh hn sys test order i good s ref mu long mx mv my send face le
    exact none
  refine ⟨by omega,by omega,marked.mpr (by simpa using send),?_⟩
  cases dir : R x
  · right
    refine ⟨to_left.mpr (by simpa using And.intro tail dir),?_⟩
    by_cases start : x = lo
    · exact .inl (by omega)
    have no := away (y := x-1) (by omega) (by omega) (.inr ⟨dir,by omega⟩)
    exact .inr (by simp [board,show ((x : Int)-1).toNat = x-1 by omega,no])
  · left
    refine ⟨to_right.mpr (by simpa using And.intro tail dir),?_⟩
    by_cases fin : x = hi
    · exact .inl (by omega)
    have no := away (y := x+1) (by omega) (by omega) (.inl ⟨dir,rfl⟩)
    exact .inr (by simp [board,show ((x : Int)+1).toNat = x+1 by omega,no])

theorem Along.barrier (seg : Along ws τ t x y) (l : x ≤ z) (r : z < y) :
    Later ws τ t z := by
  apply Classical.byContradiction
  intro stop
  apply Nat.not_le_of_gt r
  apply seg (fun k => k ≤ z) _ l
  intro w m lt a ma
  have ne : visitIndex a ≠ z :=
    fun eq => stop ⟨_,m,lt,eq ▸ List.mem_map_of_mem ma⟩
  omega

theorem Along.interior (seg : Along ws τ t a₁ a₂)
    (l : x ≤ a₁) (r : a₁ ≤ x+1) (l' : y ≤ a₂) (r' : a₂ ≤ y+1)
    (lt : min x y < z) (gt : z < max x y) : Later ws τ t z := by
  rcases Nat.le_total x y with e|e
  · exact seg.barrier (by omega) (by omega)
  · exact seg.symm.barrier (by omega) (by omega)

def Used (ws : Chain) (τ : Word → Nat) (t x : Nat) :=
  ∃ w ∈ ws, 2 ≤ w.length ∧ τ w ≤ t ∧ x ∈ w.map visitIndex

theorem separated_senders (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ →
    Used live τ t x → sends A kept x → Used live τ t y → sends A kept y →
    x ≤ a₁ → a₁ ≤ x+1 → y ≤ a₂ → a₂ ≤ y+1 → Along live τ t a₁ a₂ → x = y := by
  intro plan w kept good s live ref ux sx uy sy l r l' r' seg
  have inside := fun k => seg.interior (z := k) l r l' r'
  obtain ⟨u,mu,len,le,mx⟩ := ux
  obtain ⟨v,mv,n,le',my⟩ := uy
  have sec : y ≠ x+1 := fun eq => sender_gap vx vy labels sys.pre good.contacts sx (eq ▸ sy)
  have fst : x ≠ y+1 := fun eq => sender_gap vx vy labels sys.pre good.contacts sy (eq ▸ sx)
  have later (k t₀ : Nat) (a : t₀ ≤ t) (b : min x y < k) (c : k < max x y) :
      Remaining live τ t₀ k := by
    obtain ⟨v,hv,d,hk⟩ := inside k b c
    exact ⟨_,hv,by omega,hk⟩
  have iv := extend_sender vx vy labels ne hh hn sys test i good s ref mu len
    (min x y) (max x y) (by
      intro k a b
      by_cases e : k = x
      · exact .inr (e ▸ sx)
      by_cases f : k = y
      · exact .inr (f ▸ sy)
      exact .inl (later _ _ le (by omega) (by omega)))
  have left := edge_center (lo := min x y) (hi := max x y)
    vx vy labels ne hh hn sys test order i good s ref mu len mx sx (by omega) (by omega)
    (by
      intro k a b face
      rcases face with ⟨_,d⟩|⟨_,d⟩ <;> exact later k _ le (by omega) (by omega))
  have right := edge_center (lo := min x y) (hi := max x y)
    vx vy labels ne hh hn sys test order i good s ref mv n my sy (by omega) (by omega)
    (by
      intro k a b face
      rcases face with ⟨_,d⟩|⟨_,d⟩ <;> exact later k _ le' (by omega) (by omega))
  exact Int.ofNat_inj.mp (Centers.uniqueCenter iv left right)

end Input
end BurntLimit.Rate
