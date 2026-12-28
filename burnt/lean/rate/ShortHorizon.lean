import SlotGraphs

/-!
For a block of at most R visits, every simple outside continuation
uses each owner at most R times. Mark independently with probability
1/(2h). Each group of 2h distinct owners halves the chance of no mark.
Only logarithmically many such groups are needed to handle all tests.
-/
namespace BurntLimit.Rate
open Blocks Blocks.Scene Pairing

variable {h R m C n d : Nat} {β : Type}

def horizon (h R : Nat) := (2*h)*((8*h*R).log2+1)*R

theorem horizon_pos (hp : 0 < h) (rp : 0 < R) : 0 < horizon h R :=
  Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) rp

private theorem half (pd : 0 < d) : 2*(d-1)^d ≤ d^d := by
  have bound (k : Nat) : (d+k)*(d-1)^k ≤ d*d^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have le : (d+k+1)*(d-1) ≤ (d+k)*d := by
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
        have := Nat.le_mul_of_pos_right (d+k) pd
        omega
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.add_assoc,Nat.mul_comm ((d-1)^k),
        ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ le)
        (by simpa only [Nat.mul_assoc,Nat.mul_left_comm d,Nat.mul_comm d] using
          Nat.mul_le_mul_right d ih)
  apply Nat.le_of_mul_le_mul_left _ pd
  rw [← Nat.mul_assoc,Nat.mul_two]
  exact bound d

/-- All probabilities are represented by inequalities of counts. -/
theorem geometric (k : Nat) (pd : 0 < d) :
    k*(d-1)^(d*(k.log2+1)) ≤ d^(d*(k.log2+1)) := by
  have step := Nat.pow_le_pow_left (half pd) (k.log2+1)
  rw [Nat.mul_pow] at step
  rw [Nat.pow_mul,Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self)) step

theorem discard_short (hp : 0 < h) (rp : 0 < R)
    (bs : List (List (List β))) (g : Network bs.length R) (s : Scene g)
    (color : Nat → Nat) (total : bs.flatten.flatten.length ≤ n) :
    ∃ drop : Nat → Bool, (dropped bs drop).flatten.flatten.length ≤ n/h ∧
      s.Clear color (horizon h R) drop := by
  have pd : 0 < 2*h := by omega
  have pk : 0 < 8*h*R := Nat.mul_pos (by omega) rp
  obtain ⟨drop,cost,cuts⟩ :=
    discard_with hp rp pd pk (geometric _ pd) (Nat.le_of_eq (by grind))
      bs (s.tests color (horizon h R)) (fun _ hi => s.test_budget color hi)
      (fun _ _ _ e => Nat.le_of_eq (from_test e).1.symm)
      (fun _ _ _ e => (from_test e).2.1)
      (fun _ _ _ e => (from_test e).2.2) total
  exact ⟨drop,cost,⟨cuts⟩⟩

/-- Refine the class clock before drawing the marks. An outside
connection between two surviving blocks of the same refined color
would cross either the forbidden radius or a deleted edge. -/
theorem separate (hp : 0 < h) (rp : 0 < R)
    (bs : List (List (List β))) (total : bs.flatten.flatten.length ≤ n)
    (g : Network bs.length R) (base : Nat → Nat) (bound : ∀ i < bs.length, base i < C)
    (outsideGraph : (Nat → Nat) → Scene g) :
    ∃ (color : Nat → Nat) (drop : Nat → Bool),
      let s := outsideGraph color
      Refines base color bs.length ∧
      (∀ i < bs.length, color i < C * palette (horizon h R) R) ∧
      (dropped bs drop).flatten.flatten.length ≤ n/h ∧
      s.Clear color (horizon h R) drop ∧
      ∀ i < bs.length, ∀ j < bs.length, color i = color j → drop i = false →
        ∀ x ∈ g.support i, ∀ y ∈ g.support j, ∀ ds, Walk s (color i) x y ds →
          s.Survives drop ds → i = j := by
  obtain ⟨clock,order,small,sep⟩ := refine_colors g (horizon h R) C base bound
  obtain ⟨reject,cost,clear⟩ := discard_short hp rp bs g (outsideGraph clock) clock total
  exact ⟨clock,reject,order,small,cost,clear,fun _ hi _ hj same keep _ hx _ hy _ p live =>
    clear.disjoint (horizon_pos hp rp) sep hi hj same keep hx hy p live⟩

theorem horizon_le (hp : 0 < h) :
    horizon h (2*h) ≤ 24*h^2*(h.log2 + 1) := by
  let a := 8*h*(2*h)
  have ap : 0 < a := Nat.mul_pos (by omega) (by omega)
  have lt : a < 2^(4 + (h.log2+1)*2) := by
    rw [Nat.pow_add,Nat.pow_mul,show a = 2^4*h^2 by unfold a; grind]
    exact Nat.mul_lt_mul_of_pos_left
      ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).2 Nat.lt_log2_self) (by decide)
  have hi := (Nat.log2_lt (Nat.ne_of_gt ap)).2 lt
  have sm : a.log2+1 ≤ 6*(h.log2+1) := by omega
  calc
    _ ≤ 2*h*(6*(h.log2+1))*(2*h) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sm)
    _ = _ := by grind

theorem palette_le (hp : 0 < h) :
    palette (horizon h (2*h)) (2*h) ≤ 2^(80*h^2*(h.log2+1)) := by
  let L := horizon h (2*h)
  have hL : L ≤ 24*h^2*(h.log2+1) := horizon_le hp
  have h2 : h ≤ h^2*(h.log2 + 1) := Nat.le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) h)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos h.log2))
  have ok : 5+h+3*L ≤ 80*h^2*(h.log2+1) := by
    rw [Nat.mul_assoc 24] at hL
    rw [Nat.mul_assoc 80]
    omega
  have p : 0 < 16*h*5^L := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  calc
    palette L (2*h) = 16*h*5^L + 1 := by unfold palette; grind
    _ ≤ 32*h*5^L := by rw [show 32*h*5^L = 2*(16*h*5^L) by grind]; omega
    _ ≤ 2^5*2^h*(2^3)^L := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_two_pow_self)))
        (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(5+h+3*L) := by rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ok

/-- With the shorter radius the same slot construction controls both
between-block paths and returns to a single support. -/
theorem select {G : Nat} {frame : Frame} {hs : History}
    (hp : 0 < h) (rp : 0 < R)
    (bs : List (List (List β))) (total : bs.flatten.flatten.length ≤ n)
    (f : Slots bs.length R) (base : Nat → Nat) (bound : ∀ i < bs.length, base i < C)
    (p : f.Placement frame hs) (safe : Sparse frame G hs)
    (room : horizon h R + 2*R ≤ G) :
    ∃ (color : Nat → Nat) (drop : Nat → Bool),
      let s := f.scene color
      Scene.Refines base color bs.length ∧
      (∀ i < bs.length, color i < C * palette (horizon h R) R) ∧
      (dropped bs drop).flatten.flatten.length ≤ n/h ∧
      ∀ i < bs.length, ∀ j < bs.length, color i = color j → drop i = false →
        ∀ x ∈ f.used i, ∀ y ∈ f.used j, ∀ ds, s.Walk (color i) (f.item x) (f.item y) ds →
          s.Survives drop ds →
          i = j ∧ ∀ k js, Route frame (f.item x) (f.item y) k js → k ≤ 2*R →
            (∀ e ∈ js, f.owner (p.name e) = i) → js.Nodup → js ⊆ hs →
            js = [] ∧ ∃ es : List Nat, es.Sublist ds ∧
              s.Walk (color i) (f.item x) (f.item y) es ∧ es.length < horizon h R ∧
              (p.tags color).joins es = [] ∧ Route frame (f.item x) (f.item y) es.length [] := by
  obtain ⟨color,drop,order,size,cost,clear,apart⟩ :=
    separate hp rp bs total f.graph base bound f.scene
  refine ⟨color,drop,order,size,cost,?_⟩
  intro i hi j hj same keep x mx y my ds walk live
  have first := apart _ hi _ hj same keep _ (Slots.uses_vertex mx) _ (Slots.uses_vertex my)
    ds walk live
  refine ⟨first,?_⟩
  intro k js path cap belongs nd sub
  exact (p.tags color).projection_at safe room (horizon_pos hp rp) clear hi keep
    (Slots.uses_vertex mx) path cap belongs nd sub walk live

end BurntLimit.Rate
