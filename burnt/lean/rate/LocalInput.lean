import rate.TrialInterval
import rate.ViewRow
import rate.Ordinary
import rate.InputGoal

/-!
Collect the projected links possible for a fixed local view and order.
Quantifying over policies lets the sign be chosen before the trial.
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

noncomputable def forwardWord (d : View) (z : Nat) :=
  canonical A (facing sys.wire.ok).choose d z

def AdmissibleOrder : Prop :=
  ∀ d : View, ComponentOrder.Ranked d.arcs (rank A) (choose test d).rows

/-- The view determines the row as well as its orientation. -/
theorem actual (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
      u ∈ (s.x fired).live → 2 ≤ u.length →
      ∃ x z qs, let d := view A sys.pool kept z
                Whole A kept ⟨x,z,qs⟩ ∧ (∃ y, Next A kept y z) ∧
                z ∈ (choose test d).rows ∧
                u = if (choose test d).sign z then forwardWord sys d z
                    else turn (forwardWord sys d z) := by
  intro plan w kept good s live len
  let dir := (facing sys.wire.ok).choose
  have sub : kept ⊆ available sys.pool := by
    unfold kept
    rw [← Thinning.selected w good.mem]
    exact (Wiring.selected_sub _ _).subset
  have face : Facing xs ys sys.past D kept dir := by
    have ok := (facing sys.wire.ok).choose_spec
    exact ⟨fun x j y e => ok.out x j y ⟨sub e.1,e.2⟩,
      fun x j y e => ok.incoming x j y ⟨sub e.1,e.2⟩⟩
  obtain ⟨x,z,qs,whole,prev,eq⟩ := s.oriented_whole vx vy labels good.contacts
    (Tally.selected vx vy labels sys.pre good.mem) face fired live len
  have lt := Nat.lt_of_lt_of_le whole.inside sys.wire.inside
  let d := view A sys.pool kept z
  have mem : z ∈ (choose test d).rows :=
    (choose test d).perm.symm.subset (ComponentOrder.mem.mpr ⟨lt,.refl _⟩)
  have act := system_sender vx vy labels ne hh hn sys test i good.mem s whole.sink prev
  have word : forwardWord sys d z = (Wiring.red qs z).map (senderName dir) :=
    canonical_eq (by omega) (sys.wire.ok.sub sub) sys.pool lt dir whole
  refine ⟨x,z,qs,whole,prev,mem,?_⟩
  rw [word,eq]
  change (if s.left.sign (outlet _ _ _) then _ else _) = _
  rw [act.1]
  rfl

/-- Only actual refinements on the same observed component and order
are compared. Coordinates refer to the original contracted blocks. -/
def Possible (d : View) (rows : List Nat) (z : Nat) (a b : Int) : Prop :=
  ∃ test : ComponentOrder.Test, AdmissibleOrder sys test ∧ ∃ i,
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i ∧ sys.Small w.trials i ∧
    d = view A sys.pool kept z ∧ rows = (choose test d).rows ∧
    (∃ x qs, Whole A kept ⟨x,z,qs⟩) ∧ (∃ y, Next A kept y z) ∧
    ∃ s : Schedule.Rows w i, ∃ τ u,
      let live := (s.x (w.fired i)).live
      Refined s.a.out live s.left.time τ ∧ u ∈ live ∧ 2 ≤ u.length ∧
      u = (if (choose test d).sign z then forwardWord sys d z else turn (forwardWord sys d z)) ∧
      a.natAbs ∈ u.map Int.natAbs ∧ b.natAbs ∈ u.map Int.natAbs ∧ a.natAbs ≠ b.natAbs ∧
      Passage live τ (τ u) a b

theorem inside {d : View} {rows : List Nat} {a b : Int}
    (m : Possible vx vy labels ne hh hn sys d rows z a b) :
    let u := forwardWord sys d z
    a.natAbs ∈ u.map Int.natAbs ∧ b.natAbs ∈ u.map Int.natAbs ∧ a.natAbs ≠ b.natAbs := by
  obtain ⟨t,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,ma,mb,diff,_⟩ := m
  cases h : (choose t d).sign z <;> simpa [turn,List.map_reverse,Function.comp_def,h] using And.intro ma (And.intro mb diff)

noncomputable def model : Model where
  rank _ := Input.rank A
  visits d _ z := turn (forwardWord sys d z)
  link := Possible vx vy labels ne hh hn sys

theorem ordered : AdmissibleOrder sys (model vx vy labels ne hh hn sys).test :=
  (model vx vy labels ne hh hn sys).ranked_order

theorem accept (check : ∀ d : View, ∀ rows z,
      SingleLink (turn (forwardWord sys d z)) (Possible vx vy labels ne hh hn sys d rows z))
    (i : Nat) :
    let M := model vx vy labels ne hh hn sys
    let plan := sys.policy vx vy hh M.test
    let w := sys.work vx vy labels ne hh hn plan
    sys.Good vx vy labels ne hh hn plan i → sys.Small w.trials i →
    ∀ t : Schedule.Draft w i, t.Red := by
  intro M plan w good small t τ ref u live
  by_cases len : 2 ≤ u.length
  · obtain ⟨x,z,qs,whole,prev,mem,read⟩ :=
      actual vx vy labels ne hh hn sys M.test i good t.rows live len
    let kept := sys.pool.kept w.trials i
    let d := view A sys.pool kept z
    apply M.accepted d
    refine ⟨z,mem,?_,check d _ z,?_⟩
    · change u = if (choose M.test d).sign z then turn (turn (forwardWord sys d z))
        else turn (forwardWord sys d z)
      rw [turn_turn]
      exact read
    · intro a b ma mb diff link
      exact ⟨M.test,ordered vx vy labels ne hh hn sys,i,good,small,rfl,rfl,
        ⟨x,qs,whole⟩,prev,t.rows,τ,u,ref,live,len,read,ma,mb,diff,
        t.rows.passage vx vy good.contacts _ live ma mb link⟩
  refine ⟨0,0,?_⟩
  intro a b ma mb diff _
  match u with
  | [] => contradiction
  | [v] => simp at ma mb; exact False.elim (diff (ma.trans mb.symm))
  | _::_::_ => simp at len

end Input
end BurntLimit.Rate
