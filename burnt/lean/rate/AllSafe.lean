import rate.Follow
import rate.JumpSafety
import rate.JumpView

/-!
For a link incident to the current terminal, an earlier contact
can be reached only on the side opposite the row contact. The
first segment of the chase already suffices to rule out overlap.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Ledger Payment Incidences
open Assembly Wiring Timing Clocks Phases Dependencies FinalSteps Mounting
open scoped Classical

variable {xs ys : Word} {h z x t : Nat} {u : Word} {τ : Word → Nat}
    {d : ComponentOrder.View} {p q : Int} {ws : Splices.Chain}

theorem Along.toward {b c : Bool}
    (walk : Along ws τ t (x + b.toNat) (z + (!c).toNat)) (diff : x ≠ z)
    (left : ¬ Later ws τ t x) (right : ¬ Later ws τ t z) :
    ((b = true ∧ x < z) ∨ (b = false ∧ z < x)) ∧ b = c := by
  have bnd := near x b
  have cnd := near z (!c)
  rcases Nat.lt_or_gt_of_ne diff with l|r
  · have hb : b = true := by
      cases b
      · exact (left (walk.barrier (by simp) (by omega))).elim
      rfl
    have hc : c = true := by
      cases c
      · exact (right (walk.barrier (by omega) (by simp))).elim
      rfl
    exact ⟨.inl ⟨hb,l⟩,hb.trans hc.symm⟩
  have hb : b = false := by
    cases b
    · rfl
    exact (left (walk.symm.barrier (by omega) (by simp))).elim
  have hc : c = false := by
    cases c
    · rfl
    exact (right (walk.symm.barrier (by simp) (by omega))).elim
  exact ⟨.inr ⟨hb,r⟩,hb.trans hc.symm⟩

variable (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "R" => Dependencies.direction xs ys sys.past D
local notation "U" => forwardWord sys d z
local notation "F" => Classical.choose (facing sys.wire.ok)

theorem all_safe (order : AdmissibleOrder sys test) (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    d = ComponentOrder.view A sys.pool kept z → (∃ x qs, Whole A kept ⟨x,z,qs⟩) →
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
    u = (if (ComponentOrder.choose test d).sign z then U else turn U) →
    p.natAbs ∈ u.map Int.natAbs → q.natAbs ∈ u.map Int.natAbs →
    p.natAbs ≠ q.natAbs → visitIndex p = z → sends A kept (visitIndex q) →
    Chase live τ (τ u) (Contact A F kept live τ (τ u)) (sideIndex q) (sideIndex (-p)) →
    (-p,-q) ∉ directed U ∧ (q,p) ∉ directed U := by
  intro plan w kept good s seen run live ref mu len eq mp mq diff terminal _ walk
  have info (a : Int) (m : a.natAbs ∈ u.map Int.natAbs) :
      a ≠ 0 ∧ visitIndex a ∈ u.map visitIndex := by
    obtain ⟨b,mb,e⟩ := List.mem_map.mp m
    have nz := (s.input_sites vx vy good.contacts _ mu b mb).1
    exact ⟨by omega,List.mem_map.mpr ⟨b,mb,by simp [visitIndex,e]⟩⟩
  obtain ⟨np,mz⟩ := info p mp
  rw [terminal] at mz
  have nq := (info q mq).1
  cases walk with
  | stop pass =>
    have straight : Straight live τ (τ u) p q := pass
    rcases Nat.lt_or_gt_of_ne diff with l|r
    · exact safe_straight vx vy labels ne hh hn sys test order i good s seen run
        ref mu len eq mp mq (by unfold visitIndex; omega) straight
    have back := safe_straight (p := -q) (q := -p)
      vx vy labels ne hh hn sys test order i good s seen run
      ref mu len eq (by simpa using mq) (by simpa using mp)
      (by unfold visitIndex; omega) straight.reverse
    exact ⟨back.2,by simpa using back.1⟩
  | step path jump _ =>
    obtain ⟨a,qs,whole⟩ := run
    have sub : kept ⊆ available sys.pool := by
      unfold kept
      rw [← Thinning.selected w good.mem]
      exact (Wiring.selected_sub _ _).subset
    have eqU : U = (Wiring.red qs z).map (senderName F) := by
      rw [seen,forwardWord]
      exact canonical_eq sys.wire.pos (sys.wire.ok.sub sub) _
        (Nat.lt_of_lt_of_le whole.inside sys.wire.inside) _ whole
    rw [eqU]
    constructor
    · intro adj
      obtain ⟨j,e,_⟩ := next_contact whole.walk adj
      rw [show visitIndex (-p) = z by simpa [visitIndex] using terminal] at e
      exact whole.sink ⟨_,j,e⟩
    intro adj
    obtain ⟨j,e,_,dir⟩ := next_contact whole.walk adj
    rw [terminal] at e dir
    have receive := (facing sys.wire.ok).choose_spec.incoming _ _ _
      (show Edge A (available sys.pool) (visitIndex q) j z from ⟨sub e.1,e.2⟩)
    obtain ⟨x,j',y,edge,⟨v,mv,long,old,mx,_⟩,start,_⟩ := jump
    have sel : Edge A (available sys.pool) x j' y := ⟨sub edge.1,edge.2⟩
    have send : sends A kept x := ⟨j',edge.1,edge.2.1⟩
    have norm : normal D (siteAt A x) := by
      obtain ⟨site,hit,m⟩ := sel.2.1
      rw [siteAt,hit]
      exact sys.wire.ok.normal site (List.mem_of_getElem? hit) _ m sel.1
    have dir' : R x = F x := (tail_direction norm
      ((facing sys.wire.ok).choose_spec.out _ _ _ sel) (by simp [tailSlot,onRight])).2
    have side : sideIndex (-p) = z + (!(F z)).toNat := by
      have neg : decide (-p < 0) = !decide (p < 0) := by
        by_cases neg : p < 0
        · rw [decide_eq_true neg,decide_eq_false (by omega)]; rfl
        rw [decide_eq_false neg,decide_eq_true (by omega)]; rfl
      rw [dir,sideIndex,neg,show visitIndex (-p) = z by simpa [visitIndex] using terminal]
    rw [side,start,← dir'] at path
    have valid := s.a.single_use (active_ports vx vy good.contacts)
    have nd : (live.flatten.map visitIndex).Nodup := (List.nodup_append.mp
      ((s.x (w.fired i)).indices.symm.nodup (index_once valid))).1
    have past : Past live τ (τ u) x := ⟨v,mv,long,old,mx⟩
    have ne' : x ≠ z := fun h =>
      past_disjoint nd past ⟨u,mu,Nat.le_refl _,by rwa [h]⟩
    obtain ⟨toward,same⟩ := path.symm.toward ne'
      (Used.no_later ⟨v,mv,long,Nat.le_of_lt old,mx⟩ nd) (no_later nd mu mz)
    have span := fun k => path.symm.interior (z := k)
      (near _ _).1 (near _ _).2 (near _ _).1 (near _ _).2
    have conn := (jump_view vx vy labels ne hh hn sys test i good s ref mu len mz
      whole.sink mv long mx old send toward span).1
    exact jump_safety vx vy labels ne hh hn sys test order i good s ref mu len mz
      whole.sink past send toward span conn e.1 e.2.2 (by rw [same]; exact receive)

end BurntLimit.Rate.Input
