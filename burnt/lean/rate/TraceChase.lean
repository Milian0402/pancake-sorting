import rate.Arrival

/-! Read off the same terminal-to-sender record for any two trials. -/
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

theorem trace_chase (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
    d = view A sys.pool kept z → z ∈ u.map visitIndex → Terminal A kept z →
    (∀ k, k ∈ u.map visitIndex ↔ k ∈ (U).map visitIndex) →
    q ≠ 0 → visitIndex q ∈ u.map visitIndex → sends A kept (visitIndex q) →
    Chase live τ (τ u) (Contact A F kept live τ (τ u)) (sideIndex q) m →
    ∀ c, Used live τ (τ u) c → Terminal A kept c → Connected (sys.pool.graph kept) c z →
      c ≤ m → m ≤ c+1 → Trail sys d z c m q := by
  intro plan w kept good s live ref mu len seen mz term members nz mq send walk
  have sub : kept ⊆ available sys.pool := by
    unfold kept
    rw [← Thinning.selected w good.mem]
    exact (Wiring.selected_sub _ _).subset
  have sound := sys.wire.ok.sub sub
  have valid := s.a.single_use (active_ports vx vy good.contacts)
  have nd : (live.flatten.map visitIndex).Nodup := (List.nodup_append.mp
    ((s.x (w.fired i)).indices.symm.nodup (index_once valid))).1
  have distinct (x c) (sx : sends A kept x) (tc : Terminal A kept c) : x ≠ c := by
    rintro rfl
    obtain ⟨j,mj,atX⟩ := sx
    obtain ⟨_,edge⟩ := sender_edge vx vy labels good.contacts mj atX
    exact tc ⟨_,_,edge⟩
  have make {c m x : Nat} (used : Used live τ (τ u) c) (tc : Terminal A kept c)
      (con : Connected (sys.pool.graph kept) c z)
      (ux : Used live τ (τ u) x) (sx : sends A kept x)
      (span : ∀ k, min x c < k → k < max x c → Later live τ (τ u) k)
      (start : m = if x < c then c else c+1)
      (front : x ∉ (U).map visitIndex → (R x = true ∧ x < c) ∨ (R x = false ∧ c < x)) :
      Leg sys d z c m x := by
    have where' : d = view A sys.pool kept c := seen.trans (same_view A con).symm
    have diff := distinct _ _ sx tc
    refine ⟨arm vx vy labels ne hh hn sys test order i good s ref where' used ux sx diff span,
      ?_,?_,front,start⟩
    · rintro rfl
      exact current_arm vx vy labels ne hh hn sys test order i good s ref seen mu len mz
        ux sx diff span
    · exact fun k hit a b => no_later nd mu ((members k).mpr hit) (span k a b)
  induction walk with
  | @stop m seg =>
    intro c used tc con l r
    have uq : Used live τ (τ u) (visitIndex q) := ⟨u,mu,len,Nat.le_refl _,mq⟩
    have h : visitIndex q ≤ sideIndex q ∧ sideIndex q ≤ visitIndex q+1 := near _ _
    obtain ⟨start,stop⟩ := seg.sides l r h.1 h.2 (used.no_later nd) (uq.no_later nd)
      (distinct _ _ send tc)
    have present := (members _).mp mq
    exact .finish (make used tc con uq send
      (fun k => seg.symm.interior h.1 h.2 l r) start (fun no => (no present).elim))
      present nz (Along.end_sign stop)
  | @step m a b seg jump rest ih =>
    intro c used tc con l r
    obtain ⟨x,j,y,edge,⟨v,mv,n,lt,mx,my⟩,rfl,rfl⟩ := jump
    have ux : Used live τ (τ u) x := ⟨v,mv,n,Nat.le_of_lt lt,mx⟩
    have sx : sends A kept x := ⟨j,edge.1,edge.2.1⟩
    have diff := distinct _ _ sx tc
    have h := near x (F x)
    obtain ⟨start,stop⟩ := seg.sides l r h.1 h.2 (used.no_later nd) (ux.no_later nd) diff
    have toward := points_to sys sub edge diff stop
    have span (k) : min x c < k → k < max x c → Later live τ (τ u) k :=
      seg.symm.interior h.1 h.2 l r
    have old : x ∉ (U).map visitIndex := fun h =>
      past_disjoint nd ⟨v,mv,n,lt,mx⟩ ⟨u,mu,Nat.le_refl _,(members _).mpr h⟩
    have leg := make used tc con ux sx span start (fun _ => toward)
    obtain ⟨a,ma,_,_,mc⟩ := used
    obtain ⟨comp,_,visible⟩ := jump_component vx vy labels ne hh hn sys test i good s ref
      mu len mz term ma mc tc con mv n mx lt sx toward span
    have hit : Edge A d.selected x j y := by
      rw [seen]
      exact ⟨(visible _ edge.2.1).mpr edge.1,edge.2⟩
    have ty := stop_at_goal vx vy labels ne hh hn sys test i order good s ref mu len mq send
      ⟨v,mv,n,lt,my⟩ rest
    have same := (row_terminal vx vy labels ne hh hn sys test i good s mv n mx).2.2.2 y my
    rw [← same.2,last_eq sys.wire.pos sound ty] at comp
    exact .move leg old hit (ih y ⟨v,mv,n,Nat.le_of_lt lt,my⟩ ty comp (near _ _).1 (near _ _).2)

end Input
end BurntLimit.Rate
