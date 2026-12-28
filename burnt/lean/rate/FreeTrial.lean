import rate.Stretch
import rate.FreeEnds
import rate.RowDirections

/-! Links that follow unopened cuts and only meet the backs of senders.
The uniqueness statement compares two possibly different trials. -/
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
variable {d : View} {p q a' b' : Int}

local notation "U" => forwardWord sys d z

def Bare (d : View) (z : Nat) (p q : Int) : Prop :=
  Direct (forwardWord sys d z) (facing sys.wire.ok).choose z p q ∧
  Stretch sys d z (visitIndex p) (visitIndex q) ∧
  visitIndex p ≤ z ∧ z ≤ visitIndex q ∧
  ∃ keep x qs, keep ⊆ available sys.pool ∧
    Admissible xs ys (Reassembly.readout xs ys) h sys.past sys.bad sys.pieces keep ∧
    Whole A keep ⟨x,z,qs⟩ ∧ d = view A sys.pool keep z

theorem safe (m : Bare sys d z p q) :
    (-p,-q) ∉ directed U ∧ (q,p) ∉ directed U := by
  obtain ⟨link,_,_,_,keep,x,qs,sub,_,whole,rfl⟩ := m
  have lt := Nat.lt_of_lt_of_le whole.inside sys.wire.inside
  rw [forwardWord,canonical_eq sys.wire.pos (sys.wire.ok.sub sub) _ lt _ whole] at link ⊢
  exact link.safe_whole whole

private theorem no_trough {seen : List Nat}
    (marks : ∀ k ∈ (U).map visitIndex, k ≠ z → Has A k ∧ R k = (facing sys.wire.ok).choose k)
    (iv : Centers.Interval (board A R seen) lo hi) :
    ∀ x ∈ (U).map visitIndex, ∀ y ∈ (U).map visitIndex,
      lo ≤ x → x < y → y ≤ hi → x ≠ z → y ≠ z → (facing sys.wire.ok).choose x = false → (facing sys.wire.ok).choose y = true → False := by
  intro x mx y my l t r nx ny left right
  obtain ⟨a,hx⟩ := marks x mx nx
  obtain ⟨b,hy⟩ := marks y my ny
  apply Centers.mountain (i := x) (j := y) iv (by omega) (by omega) (by omega)
  · exact to_left.mpr ⟨a,hx.trans left⟩
  · exact to_right.mpr ⟨b,hy.trans right⟩

include vx vy labels hh in
theorem unique_bare (m : Bare sys d z p q) (n : Bare sys d z a' b') :
    p = a' ∧ q = b' := by
  obtain ⟨first,s,l,r,_,_,_,sub,ok,whole,eq⟩ := m
  obtain ⟨second,t,m,n,_⟩ := n
  obtain ⟨now,marks⟩ := directions sys sub whole eq
  have pair (x y i j : Nat)
      (u : Stretch sys d z x y) (v : Stretch sys d z i j)
      (a : x ≤ z) (b : z ≤ y) (c : i ≤ z) (e : z ≤ j) :
      ∃ seen, Centers.Interval (board A R seen) x j :=
    Stretch.join vx vy labels hh sys ok u v a b c e
  apply Direct.unique now first second
  have cross : ∃ seen, Centers.Interval (board A R seen)
      (min (visitIndex p) (visitIndex a') : Nat) (max (visitIndex q) (visitIndex b') : Nat) := by
    rcases Nat.le_total (visitIndex p) (visitIndex a') with h|h
    · rw [Nat.min_eq_left h]
      rcases Nat.le_total (visitIndex q) (visitIndex b') with k|k
      · rw [Nat.max_eq_right k]
        exact pair _ _ _ _ s t l r m n
      · rw [Nat.max_eq_left k]
        exact pair _ _ _ _ s s l r l r
    · rw [Nat.min_eq_right h]
      rcases Nat.le_total (visitIndex q) (visitIndex b') with k|k
      · rw [Nat.max_eq_right k]
        exact pair _ _ _ _ t t m n m n
      · rw [Nat.max_eq_left k]
        exact pair _ _ _ _ t s m n l r
  obtain ⟨_,iv⟩ := cross
  exact no_trough sys marks iv

/-- No sender has a pending neighbor on its output side. -/
def FreeOutputs (dir : Nat → Bool) (ws : Chain) (τ : Word → Nat) (u : Word) (z : Nat) :=
  ∀ x ∈ u.map visitIndex, x ≠ z → ∀ y, Remaining ws τ (τ u) y →
    ¬ ((dir x = true ∧ y = x+1) ∨ (dir x = false ∧ x = y+1))

theorem from_straight (i : Nat) :
    let plan := sys.policy vx vy hh test
    let w := sys.work vx vy labels ne hh hn plan
    let kept := sys.pool.kept w.trials i
    sys.Good vx vy labels ne hh hn plan i → ∀ s : Schedule.Rows w i,
    d = view A sys.pool kept z → (∃ x qs, Whole A kept ⟨x,z,qs⟩) →
    let live := (s.x (w.fired i)).live
    Refined s.a.out live s.left.time τ → u ∈ live → 2 ≤ u.length →
    u = (if (choose test d).sign z then U else turn U) →
    FreeOutputs (facing sys.wire.ok).choose live τ u z →
    p.natAbs ∈ u.map Int.natAbs → q.natAbs ∈ u.map Int.natAbs →
    visitIndex p < visitIndex q → Straight live τ (τ u) p q → Bare sys d z p q := by
  intro plan w kept good s seen run live ref mu len eq free mp mq lt pass
  obtain ⟨x,qs,whole⟩ := run
  have valid := s.a.single_use (active_ports vx vy good.contacts)
  have nd : (live.flatten.map visitIndex).Nodup := (List.nodup_append.mp
    ((s.x (w.fired i)).indices.symm.nodup (index_once valid))).1
  have info (j : Int) (m : j.natAbs ∈ u.map Int.natAbs) :
      j ≠ 0 ∧ visitIndex j ∈ u.map visitIndex ∧ j.natAbs ∈ (U).map Int.natAbs := by
    obtain ⟨a,ma,e⟩ := List.mem_map.mp m
    have nz := (s.input_sites vx vy good.contacts _ mu a ma).1
    refine ⟨by omega,List.mem_map.mpr ⟨a,ma,by simp [visitIndex,e]⟩,?_⟩
    have hit := List.mem_map_of_mem (f := Int.natAbs) ma
    rw [eq] at hit
    rw [← e]
    split at hit
    · exact hit
    · simpa [turn,List.map_reverse,Function.comp_def] using hit
  obtain ⟨_,ip,lp⟩ := info p mp
  obtain ⟨nq,iq,lq⟩ := info q mq
  obtain ⟨pos,order,gap,span⟩ := pass.ordered nd mu mp mq nq lt
  have sub : kept ⊆ available sys.pool := by
    unfold kept
    rw [← Thinning.selected w good.mem]
    exact (Wiring.selected_sub _ _).subset
  have link : Direct U (facing sys.wire.ok).choose z p q := by
    refine ⟨pos,order,lp,lq,?_,?_,?_⟩
    · intro k mk
      apply gap
      rw [eq]
      split
      · exact mk
      · have neg (j : Int) : visitIndex (-j) = visitIndex j := by simp [visitIndex]
        simpa [turn,List.map_reverse,Function.comp_def,neg] using mk
    · intro notZ
      exact Bool.eq_false_iff.mpr (fun e => free _ ip notZ (visitIndex p+1)
        (span _ (by omega) (by omega)) (.inl ⟨e,rfl⟩))
    · intro notZ
      cases e : (facing sys.wire.ok).choose (visitIndex q)
      · exact (free _ iq notZ (visitIndex q-1)
          (span _ (by omega) (by omega)) (.inr ⟨e,by omega⟩)).elim
      · rfl
  have line := stretch (z := z) vx vy labels ne hh hn sys test i good s ref mu len
    (Nat.le_of_lt lt) span
  have iv := trial_interval vx vy labels ne hh hn sys test i good s ref mu len
    (Nat.le_of_lt lt) span
  have pin := link.pinned (no_trough sys (directions sys sub whole seen).2 iv)
  exact ⟨link,seen.symm ▸ line,by omega,by omega,kept,x,qs,sub,good.contacts,whole,seen⟩

end Input
end BurntLimit.Rate
