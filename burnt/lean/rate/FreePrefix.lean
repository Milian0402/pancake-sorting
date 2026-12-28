import rate.FreeTrial
import rate.LinkPolicy
import rate.EraseJoins
import rate.Jump

/-! A prefix without a sender facing a pending cut admits erasure of earlier contacts. -/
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

def Past (ws : Chain) (τ : Word → Nat) (t x : Nat) :=
  ∃ w ∈ ws, 2 ≤ w.length ∧ τ w < t ∧ x ∈ w.map visitIndex

theorem past_disjoint (nd : (ws.flatten.map visitIndex).Nodup)
    (l : Past ws τ t x) (r : Remaining ws τ t x) : False := by
  obtain ⟨a,ma,_,lt,xa⟩ := l
  obtain ⟨b,mb,le,xb⟩ := r
  rw [← List.flatMap_id,List.map_flatMap] at nd
  have e := Mounting.unique_part (f := fun w => w.map visitIndex) nd ma mb xa xb
  subst b
  omega

def FacesNext (dir : Nat → Bool) (x y : Nat) :=
  (dir x = true ∧ y = x+1) ∨ (dir x = false ∧ x = y+1)

def Blocked (b : Dependencies.Board) (dir : Nat → Bool) (keep : List Nat)
    (ws : Chain) (τ : Word → Nat) (t : Nat) :=
  ∃ w ∈ ws, 2 ≤ w.length ∧ τ w ≤ t ∧ ∃ x ∈ w.map visitIndex, sends b keep x ∧
    ∃ y, Remaining ws τ t y ∧ FacesNext dir x y

theorem forward_end (dir : Nat → Bool) (x : Nat) :
    sideIndex (senderName dir x) = x + (dir x).toNat ∧
    sideIndex (-senderName dir x) = x + (!dir x).toNat := by
  have nonneg : ¬ ((x:Int)+1 < 0) := by omega
  cases e : dir x <;> simp [sideIndex,visitIndex,senderName,PhaseRows.name,e,nonneg] <;> omega

private theorem step_data {i j : Int} (e : (i,j) ∈ directed u) :
    i ∈ u ∧ j ∈ u ∧ 2 ≤ u.length := by
  induction u with
  | nil => contradiction
  | cons z w ih =>
    cases w with
    | nil => contradiction
    | cons x w =>
      rcases List.mem_cons.mp e with e|e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        simp
      · obtain ⟨l,r,_⟩ := ih e
        exact ⟨.tail _ l,.tail _ r,by simp⟩

theorem erase_before (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    let dir := (facing sys.wire.ok).choose
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    let live := (s.x (w.fired i)).live
    u ∈ live → ¬ Blocked A dir kept live τ (τ u) →
    visitIndex p ∈ u.map visitIndex → visitIndex q ∈ u.map visitIndex →
    Passage live τ (τ u) p q → Straight live τ (τ u) p q := by
  intro plan w kept dir good s live m clear l r pass
  have sub : kept ⊆ available sys.pool := by
    unfold kept
    rw [← Thinning.selected w good.mem]
    exact (Wiring.selected_sub _ _).subset
  have face : Facing xs ys sys.past D kept dir := by
    have ok := (facing sys.wire.ok).choose_spec
    exact ⟨fun x j y e => ok.out x j y ⟨sub e.1,e.2⟩,
      fun x j y e => ok.incoming x j y ⟨sub e.1,e.2⟩⟩
  have valid := s.a.single_use (active_ports vx vy good.contacts)
  have nd : (live.flatten.map visitIndex).Nodup := (List.nodup_append.mp
    ((s.x (w.fired i)).indices.symm.nodup (index_once valid))).1
  refine erase_joins (G := Jump A dir kept (Past live τ (τ u)))
    (jump_functional vx vy labels sys.pre good.contacts) ?_ ?_ m l r pass
  · intro v mv lt a b e
    obtain ⟨ma,mb,len⟩ := step_data e
    obtain ⟨x,j,y,edge,ord⟩ := s.sender_step vx vy labels good.contacts
      (Tally.selected vx vy labels sys.pre good.mem) face (w.fired i) mv e
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨x,j,y,edge,⟨v,mv,len,lt, List.mem_map.mpr ⟨_,ma,sender_index dir x⟩⟩,
        (forward_end dir x).1,(forward_end dir y).2⟩
    · simp only [Int.neg_neg]
      exact .inr ⟨x,j,y,edge,⟨v,mv,len,lt, List.mem_map.mpr ⟨_,mb,by
          simpa [visitIndex] using sender_index dir x⟩⟩,
        (forward_end dir x).1,(forward_end dir y).2⟩
  · intro v mv le j mj x y jump
    refine jump_outside (remaining := Remaining live τ (τ u)) (fun _ a => past_disjoint nd a)
      ?_ ⟨v,mv,le,mj⟩ jump
    intro k old send n pend towards
    obtain ⟨w,mw,len,lt,mx⟩ := old
    exact clear ⟨w,mw,len,Nat.le_of_lt lt,k,mx,send,n,pend,towards⟩

end Input
end BurntLimit.Rate
