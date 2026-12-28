import mean.MeanSteps
import mean.MeanMass

/-!
# A weighted bound on short sorting paths

Pad a path by allowing a stay in each round. This counts a stack once per
history, so it suffices to bound total weight with multiplicity. A drop
of one contact is the only expensive kind of edge. From a stack with c
contacts there are at most c such edges, cancelling the factorial ratio.
-/

namespace BurntMean

open BurntLimit

private def ball (x : List Int) : Nat → List (List Int)
  | 0 => [x]
  | N+1 => (ball x N).flatMap (fun y => y :: children y)

private theorem ball_length {x y : List Int} {N : Nat}
    (hy : y ∈ ball x N) : y.length = x.length := by
  induction N generalizing y with
  | zero =>
    simp [ball] at hy
    rw [hy]
  | succ N ih =>
    rw [ball, List.mem_flatMap] at hy
    obtain ⟨z,hz,h⟩ := hy
    rcases List.mem_cons.mp h with rfl | h
    · exact ih hz
    · exact (child_length h).trans (ih hz)

private theorem ball_self (x : List Int) (N : Nat) : x ∈ ball x N := by
  induction N with
  | zero => simp [ball]
  | succ N ih =>
    rw [ball]
    exact List.mem_flatMap.mpr ⟨x, ih, .head _⟩

private theorem mem_ball {x y : List Int} {m N : Nat} (path : Path y x m) (h : m ≤ N) :
    y ∈ ball x N := by
  induction path generalizing N with
  | done => exact ball_self _ _
  | step p s used _ ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [ball]
      refine List.mem_flatMap.mpr ⟨_, ih (N := N) (by omega), List.mem_cons.mpr (.inr ?_)⟩
      have ne : BurntLimit.flip p ≠ [] := by simp [BurntLimit.flip,used]
      have eq : BurntLimit.flip (BurntLimit.flip p) = p := by
        simp [BurntLimit.flip,List.map_reverse,Function.comp_def]
      simpa only [eq] using cut_child _ s ne

private theorem two_costs {α : Type} {xs : List α} {f : α → Nat} {p : α → Bool}
    {a b : Nat} (special : ∀ x ∈ xs, p x = true → f x ≤ a)
    (normal : ∀ x ∈ xs, p x = false → f x ≤ b) :
    mass xs f ≤ (xs.filter p).length * a + xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => special y (.tail _ hy)) (fun y hy => normal y (.tail _ hy))
    rw [mass_cons,List.filter_cons,List.length_cons,Nat.succ_mul]
    cases hx : p x with
    | false =>
      have := normal x (.head _) hx
      simp only [Bool.false_eq_true, if_false]
      omega
    | true =>
      have := special x (.head _) hx
      rw [if_pos rfl,List.length_cons,Nat.succ_mul]
      omega

private theorem costs {x : List Int} {n A : Nat} (len : x.length = n) (ha : n ≤ A) :
    mass (x :: children x) (fun y => weight A (n-1) (contacts y)) ≤
      (A+n+1) * weight A (n-1) (contacts x) := by
  have cx : contacts x ≤ n-1 := by simpa [len] using contacts_bound x
  have bound : mass (children x) (fun y => weight A (n-1) (contacts y)) ≤
      ((children x).filter (fun y => decide (contacts y < contacts x))).length *
        weight A (n-1) (contacts x-1) + (children x).length * weight A (n-1) (contacts x) := by
    apply two_costs
    · intro y hy drop
      have one := drop_at_most_one hy
      have lt := of_decide_eq_true drop
      exact Nat.le_of_eq (congrArg _ (show contacts y = contacts x - 1 by omega))
    · intro y hy keep
      have le := of_decide_eq_false keep
      have cy := contacts_bound y
      rw [child_length hy, len] at cy
      exact weight_decreases (by omega) (by omega) cy
  rw [children_length, len] at bound
  have d : contacts x * weight A (n-1) (contacts x-1) ≤ A * weight A (n-1) (contacts x) := by
    cases hc : contacts x with
    | zero => simp
    | succ c =>
      rw [Nat.succ_sub_one, weight_step (by omega)]
      exact Nat.le_refl _
  have upper := Nat.le_trans (Nat.mul_le_mul_right _ (few_drops x)) d
  rw [mass_cons, Nat.succ_mul, Nat.add_mul]
  omega

private theorem ball_mass {n A : Nat} (hn : 0 < n) (ha : n ≤ A) (N : Nat) :
    mass (ball (sorted n) N) (fun y => weight A (n-1) (contacts y)) ≤
      (A+n+1)^N * fac n := by
  induction N with
  | zero =>
    simp [ball,sorted_contacts,weight]
    cases n with
    | zero => contradiction
    | succ k =>
      rw [Nat.succ_sub_one, fac]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  | succ N ih =>
    rw [ball,mass_flat,Nat.pow_succ',Nat.mul_assoc]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ ih)
    rw [← mass_mul]
    apply mass_le
    intro x hx
    exact costs ((ball_length hx).trans (by simp [sorted])) ha

/-- Bound the number of distinct stacks sortable in at most N flips
with at most t existing target contacts. -/
theorem ball_bound {n k t N : Nat} {S : List (List Int)} (hn : 0 < n) (hk : 0 < k)
    (nd : S.Nodup)
    (ok : ∀ x ∈ S, contacts x ≤ t ∧ ∃ m, m ≤ N ∧ Path x (sorted n) m) :
    S.length * (n*k)^(n-1-t) ≤ (n*k + n + 1)^N * fac n := by
  have sub : S ⊆ ball (sorted n) N := by
    intro x hx
    obtain ⟨m,le,path⟩ := (ok x hx).2
    exact mem_ball path le
  refine Nat.le_trans ?_ (ball_mass hn (Nat.le_mul_of_pos_right n hk) N)
  refine Nat.le_trans ?_ (mass_subset nd sub _)
  exact mass_lower fun x hx => weight_floor (Nat.mul_pos hn hk) (ok x hx).1

end BurntMean
