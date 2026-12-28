import rate.EdgeCenter
import rate.OpenCycle

/-! Orient links from the current terminal to a sender. Each traversed
join records both visits of one earlier row. -/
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

def Contact (b : Dependencies.Board) (dir : Nat → Bool) (keep : List Nat)
    (ws : Chain) (τ : Word → Nat) (t m n : Nat) :=
  ∃ x i y, Dependencies.Edge b keep x i y ∧
    (∃ v ∈ ws, 2 ≤ v.length ∧ τ v < t ∧ x ∈ v.map visitIndex ∧ y ∈ v.map visitIndex) ∧
    m = x + (dir x).toNat ∧ n = y + (!dir y).toNat

theorem Used.no_later (m : Used ws τ t x)
    (nd : (ws.flatten.map visitIndex).Nodup) : ¬ Later ws τ t x := by
  obtain ⟨u,mu,_,le,mx⟩ := m
  rintro ⟨v,mv,lt,my⟩
  exact Input.no_later (τ := τ) nd mu mx ⟨_,mv,by omega,my⟩

theorem Contact.old (j : Contact b dir keep ws τ t a₁ b₁) :
    Jump b dir keep (Past ws τ t) a₁ b₁ := by
  obtain ⟨x,i,y,e,⟨v,mv,len,lt,mx,_⟩,l,r⟩ := j
  exact ⟨x,i,y,e,⟨v,mv,len,lt,mx⟩,l,r⟩

theorem near (x : Nat) (d : Bool) : x ≤ x + d.toNat ∧ x + d.toNat ≤ x+1 := by
  cases d <;> simp

theorem contact_unique (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    let live := (s.x (w.fired i)).live
    let G := Contact A F kept live τ t
    Refined s.a.out live s.left.time τ →
    ∀ a b c d, G a b → G c d → Along live τ t a c → b = d := by
  intro plan w kept good s live G ref a b c d e f seg
  have first := Contact.old e
  have second := Contact.old f
  obtain ⟨x,j,y,edge,⟨v,mv,len,le,mx,_⟩,rfl,_⟩ := e
  obtain ⟨x',j',y',edge',⟨v',mv',len',le',mx',_⟩,rfl,_⟩ := f
  have eq := separated_senders vx vy labels ne hh hn sys test order i good s ref
    ⟨v,mv,len,Nat.le_of_lt le,mx⟩ ⟨j,edge.1,edge.2.1⟩
    ⟨v',mv',len',Nat.le_of_lt le',mx'⟩ ⟨j',edge'.1,edge'.2.1⟩
    (near _ _).1 (near _ _).2 (near _ _).1 (near _ _).2 seg
  subst x'
  exact jump_functional vx vy labels sys.pre good.contacts _ _ _ first second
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

theorem follows (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    let dir := (facing sys.wire.ok).choose
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
    visitIndex q ∈ u.map visitIndex → sends A kept (visitIndex q) →
    Passage live τ (τ u) p q →
    Chase live τ (τ u) (Contact A dir kept live τ (τ u)) (sideIndex q) (sideIndex (-p)) := by
  intro plan w kept dir good s live ref mu len mq send pass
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
  refine chase (contact_unique vx vy labels ne hh hn sys test order i good s ref) ?_ pass ?_
  · intro v mv lt a b e
    obtain ⟨ma,mb,len⟩ := step_data e
    obtain ⟨x,j,y,edge,ord⟩ := s.sender_step vx vy labels good.contacts
      (Tally.selected vx vy labels sys.pre good.mem) face (w.fired i) mv e
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨x,j,y,edge,⟨v,mv,len,lt, List.mem_map.mpr ⟨_,ma,sender_index dir x⟩,
        List.mem_map.mpr ⟨_,mb,sender_index dir y⟩⟩,
        (forward_end dir x).1,(forward_end dir y).2⟩
    · simp only [Int.neg_neg]
      exact .inr ⟨x,j,y,edge,⟨v,mv,len,lt, List.mem_map.mpr ⟨_,mb,by
          simpa [visitIndex] using sender_index dir x⟩,
        List.mem_map.mpr ⟨_,ma,by simpa [visitIndex] using sender_index dir y⟩⟩,
        (forward_end dir x).1,(forward_end dir y).2⟩
  · intro a b seg e
    obtain ⟨x,j,y,edge,⟨v,mv,n,lt,mx,_⟩,rfl,_⟩ := e
    have eq := separated_senders vx vy labels ne hh hn sys test order i good s ref
      ⟨u,mu,len,Nat.le_refl _,mq⟩ send
      ⟨v,mv,n,Nat.le_of_lt lt,mx⟩ ⟨j,edge.1,edge.2.1⟩
      (near _ _).1 (near _ _).2 (near _ _).1 (near _ _).2 seg
    subst x
    exact past_disjoint nd ⟨v,mv,n,lt,mx⟩ ⟨u,mu,Nat.le_refl _,mq⟩

end Input
end BurntLimit.Rate
