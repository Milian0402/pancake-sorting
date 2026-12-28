import rate.LiveOrder
import rate.FreePrefix

/-! A noncanonical input link requires an outstanding exceptional pair.
The outstanding blocker may belong to an earlier row. -/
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

def OpenCycle (test : ComponentOrder.Test) (keep : List Nat) (ws : Chain)
    (τ : Word → Nat) (t : Nat) : Prop :=
  ∃ w ∈ ws, 2 ≤ w.length ∧ τ w ≤ t ∧ ∃ x ∈ w.map visitIndex, ∃ y, Remaining ws τ t y ∧
    let z := last A keep x
    let rows := (choose test (view A sys.pool keep z)).rows
    ∃ j rest, Dependencies.Blocks A sys.pieces R keep y x j ∧
        sys.pool.graph keep y = some ⟨z,j⟩ ∧
        rows.drop (rows.idxOf z) = z::rest ∧ y ∈ z::rest ∧
        (¬∃ a ∈ z::rest, Free (sys.pool.graph keep) (z::rest) a) ∧
        rank A y ≤ rank A z ∧ ¬Head A x ∧ ¬Has A y ∧
        Dependencies.side xs ys sys.past y (!(R x)) = none ∧
        ∃ k ∈ keep, At A y (headSlot D k) ∧
          Dependencies.side xs ys sys.past y (R x) = some (headSlot D k)

theorem cycle_of_blocked (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ →
    Blocked A (facing sys.wire.ok).choose kept live τ t → OpenCycle sys test kept live τ t := by
  intro plan w kept good s live ref block
  obtain ⟨u,mu,len,le,x,mx,send,y,pend,face⟩ := block
  refine ⟨u,mu,len,le,x,mx,y,pend,?_⟩
  obtain ⟨v,mv,lt,my⟩ := pend
  apply live_order vx vy labels ne hh hn sys test order i good s ref mu len mx mv my send _
    (Nat.le_trans le lt)
  have sub : kept ⊆ available sys.pool := by
    unfold kept
    rw [← Thinning.selected w good.mem]
    exact (Wiring.selected_sub _ _).subset
  obtain ⟨j,mj,loc⟩ := send
  obtain ⟨a,edge⟩ := sender_edge vx vy labels good.contacts mj loc
  have seen := (facing sys.wire.ok).choose_spec.out x j a ⟨sub edge.1,edge.2⟩
  have eq : R x = (facing sys.wire.ok).choose x := by
    apply (tail_direction _ seen (by simp [tailSlot,onRight])).2
    obtain ⟨site,hit,mem⟩ := loc
    rw [siteAt,hit]
    exact sys.wire.ok.normal site (List.mem_of_getElem? hit) _ mem (sub mj)
  rw [eq]
  exact face

theorem free_outputs {qs : List Timing.Link}
    (sub : keep ⊆ available sys.pool) (whole : Whole A keep ⟨x,z,qs⟩)
    (seen : d = view A sys.pool keep z) (mu : u ∈ ws) (len : 2 ≤ u.length)
    (read : u = (if (choose test d).sign z then forwardWord sys d z else turn (forwardWord sys d z)))
    (clear : ¬Blocked A (facing sys.wire.ok).choose keep ws τ (τ u)) :
    FreeOutputs (facing sys.wire.ok).choose ws τ u z := by
  intro k mk diff y pend face
  apply clear
  refine ⟨u,mu,len,Nat.le_refl _,k,mk,?_,y,pend,face⟩
  have m : k ∈ (forwardWord sys d z).map visitIndex := by
    rw [read] at mk
    split at mk
    · exact mk
    · have neg (j : Int) : visitIndex (-j) = visitIndex j := by simp [visitIndex]
      simpa [turn,List.map_reverse,Function.comp_def,neg] using mk
  rw [seen,forwardWord,canonical_eq sys.wire.pos (sys.wire.ok.sub sub) _
    (Nat.lt_of_lt_of_le whole.inside sys.wire.inside) _ whole] at m
  simp only [List.map_map,Function.comp_def,sender_index] at m
  rw [show (fun i : Nat => i) = id from rfl,List.map_id] at m
  obtain ⟨_,_,walk⟩ := whole.walk.visits m
  cases walk with
  | done => contradiction
  | step edge _ => exact ⟨_,edge.1,edge.2.1⟩

end Input
end BurntLimit.Rate
