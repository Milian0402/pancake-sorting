import mean.MeanFair
import mean.MeanGaps

/-!
# Orientation mixing controlled by short gaps

Keep a partition of the equally likely histories into cells, each of
which can contribute at most one passing trial. A paired triple saves
one cell. If no fixed mark is eligible for pairing, the exponential
moment of the ineligible count pays for the lost saving.
-/
namespace BurntMean.Coins
open Gaps

variable {t d b i k a : Nat} {c : Cell}

def blocked (t d : Nat) (u : Row) := 2 ^ ineligible t d (u.map Prod.fst)

private theorem length_sub {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  have m := mass_subset nd sub (fun _ => 1)
  simpa only [mass_const,Nat.mul_one] using m

private theorem find_mark (h : Fair c k) (size : ∀ u ∈ c, u.length = a)
    (bounds : ∀ u ∈ c, ∀ x ∈ u, x.1 ≤ t) (small : 20*b ≤ d)
    (low : mass c (blocked t d) < 2^a) :
    ∃ i, i+2*b ≤ t ∧ (∃ s, ∀ u ∈ c, (i,s) ∈ u) ∧
      ∀ u ∈ c, ∀ x ∈ u, x.1 = i ∨ Apart i d x.1 := by
  obtain ⟨z,nd,fix⟩ := h.fixed
  have found : ∃ u ∈ c, ∃ i ∈ z.map Prod.fst, ¬ Bad t d (u.map Prod.fst) i := by
    apply Classical.byContradiction
    intro none
    apply Nat.not_le_of_lt low
    have big : c.length * 2^z.length ≤ mass c (blocked t d) := by
      apply mass_lower
      intro u hu
      apply Nat.pow_le_pow_right (show 0 < 2 by decide)
      rw [← List.length_map (f := Prod.fst) (as := z)]
      refine length_sub nd ?_
      intro i hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      refine List.mem_filter.mpr ⟨List.mem_map_of_mem ((fix u hu).1 hx),decide_eq_true ?_⟩
      exact Classical.byContradiction (fun no => none ⟨u,hu,_,hi,no⟩)
    have pos : 0 < c.length := h.size ▸ Nat.pow_pos (by decide : 0 < 2)
    obtain ⟨u,hu⟩ := List.exists_mem_of_length_pos pos
    apply Nat.le_trans _ big
    rw [h.size,← Nat.pow_add]
    have len := (fix u hu).2
    have eq := size u hu
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨u,hu,i,hi,out⟩ := found
  obtain ⟨⟨j,s⟩,m,rfl⟩ := List.mem_map.mp hi
  have cap := bounds u hu _ ((fix u hu).1 m)
  refine ⟨j,?_,⟨s,fun w hw => (fix w hw).1 m⟩,?_⟩
  · apply Classical.byContradiction
    intro tooFar
    exact out (.inl (by unfold Near; dsimp at *;omega))
  · intro w hw x hx
    have hit : x.1 ∈ u.map Prod.fst := by rw [h.same _ hu _ hw]; exact List.mem_map_of_mem hx
    by_cases e : x.1 = j
    · exact .inl e
    have sep : ¬ Near d j x.1 := fun p => out (.inr ⟨_,hit,e,p⟩)
    exact .inr (by unfold Near at sep; unfold Apart; omega)


def arity (t : Nat) := t*(t+1)*(t+2)

def Partition (us : Cell) (parts : List Cell) : Prop :=
  us.Perm parts.flatten ∧ ∀ c ∈ parts, ∃ k, Fair c k

theorem Partition.passing_le {us : Cell} {parts : List Cell} (p : Partition us parts) :
    passing us ≤ parts.length := by
  have eq : passing us = passing parts.flatten := (p.1.filter _).length_eq
  rw [eq]
  exact passing_le_cells p.2

private theorem gain {P w N U : Nat} (len : w + b^3 = N)
    (price : N ≤ P*b^3) :
    U*P*w ≤ N*((P-1)*U) := by
  have diff : P*w ≤ N*(P-1) := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm N P]
    have eq := congrArg (P*·) len
    simp only [Nat.mul_add] at eq
    omega
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ diff) (Nat.le_of_eq (by ac_rfl))

private theorem cell_step {P : Nat} (price : arity t ≤ P*b^3)
    (dt : d ≤ t) (small : 20*b ≤ d)
    (h : Fair c k) (size : ∀ u ∈ c, u.length = a)
    (bounds : ∀ u ∈ c, ∀ x ∈ u, x.1 ≤ t) :
    ∃ parts : List Cell, Partition (Coins.draws t c) parts ∧
      2^a*P*parts.length ≤ arity t * ((P-1)*2^a + mass c (blocked t d)) := by
  by_cases eligible : mass c (blocked t d) < 2^a
  · obtain ⟨j,low,stable,space⟩ := find_mark h size bounds small eligible
    obtain ⟨win,rest,pm,w,r,a1,a2⟩ := split_draws h dt small low stable space
    refine ⟨win ++ rest,⟨by rwa [List.flatten_append],?_⟩,?_⟩
    · intro c m
      exact (List.mem_append.mp m).elim (fun h => ⟨_,a1 c h⟩) (fun h => ⟨_,a2 c h⟩)
    · have len : (win ++ rest).length + b^3 = arity t := by
        rw [List.length_append,w,arity]; omega
      apply Nat.le_trans (gain len price)
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  · let rest := (box t (t+1) (t+2)).map (fun q => carry (run q) c)
    refine ⟨rest,⟨.refl _,?_⟩,?_⟩
    · intro c m
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
      exact ⟨_,h.carry (run_motion q)⟩
    · have len : rest.length = arity t := by rw [List.length_map,box_length,arity]
      rw [len,Nat.mul_comm _ (arity t),Nat.mul_comm (2^a),Nat.sub_mul,Nat.one_mul]
      apply Nat.mul_le_mul_left
      omega


private theorem distribute (t : Nat) (x y : Cell) :
    (Coins.draws t (x ++ y)).Perm (Coins.draws t x ++ Coins.draws t y) := by
  unfold Coins.draws carry
  simp only [List.map_append]
  have h {α β : Type} (xs : List α) (f g : α → List β) :
      (xs.flatMap (fun x => f x ++ g x)).Perm (xs.flatMap f ++ xs.flatMap g) := by
    induction xs with
    | nil => exact .refl _
    | cons a xs ih =>
      simp only [List.flatMap_cons,List.append_assoc]
      apply List.Perm.append_left
      refine (ih.append_left _).trans ?_
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _
  exact h _ _ _

private theorem step_parts {P : Nat} (price : arity t ≤ P*b^3)
    (dt : d ≤ t) (small : 20*b ≤ d) (parts : List Cell)
    (fair : ∀ c ∈ parts, ∃ k, Fair c k) (size : ∀ u ∈ parts.flatten, u.length = a)
    (bounds : ∀ u ∈ parts.flatten, ∀ x ∈ u, x.1 ≤ t) :
    ∃ ys : List Cell, Partition (Coins.draws t parts.flatten) ys ∧
      2^a*P*ys.length ≤ arity t * ((P-1)*2^a*parts.length + mass parts.flatten (blocked t d)) := by
  induction parts with
  | nil =>
    have z : Coins.draws t [] = [] := by simp [Coins.draws,carry]
    exact ⟨[],⟨by rw [List.flatten_nil,z],by simp⟩,by simp⟩
  | cons c cs ih =>
    have first (u) (m : u ∈ c) : u ∈ (c::cs).flatten := by
      rw [List.flatten_cons]; exact List.mem_append.mpr (.inl m)
    have tail (u) (m : u ∈ cs.flatten) : u ∈ (c::cs).flatten := by
      rw [List.flatten_cons]; exact List.mem_append.mpr (.inr m)
    obtain ⟨k,h⟩ := fair c (.head _)
    obtain ⟨L,⟨pm,hL⟩,le⟩ := cell_step price dt small h (fun u m => size _ (first u m))
      (fun u m => bounds _ (first u m))
    obtain ⟨R,⟨pn,hR⟩,re⟩ := ih (fun _ h => fair _ (.tail _ h))
      (fun u m => size _ (tail u m)) (fun u m => bounds _ (tail u m))
    refine ⟨L ++ R,⟨?_,?_⟩,?_⟩
    · rw [List.flatten_cons,List.flatten_append]
      exact (distribute _ _ _).trans (pm.append pn)
    · intro y m
      exact (List.mem_append.mp m).elim (hL y) (hR y)
    · rw [List.flatten_cons,mass_append,List.length_append,List.length_cons,Nat.mul_add _ L.length,
        Nat.mul_succ _ cs.length]
      apply Nat.le_trans (Nat.add_le_add le re)
      rw [← Nat.mul_add]
      exact Nat.le_of_eq (by ac_rfl)

/-- A triple contracts the scaled cell count by at least 1/P toward
the mass of 2^(number of ineligible marks). The cell partition can
depend on all earlier operations. -/
theorem mix {P : Nat} {parts : List Cell} (price : arity t ≤ P*b^3)
    (dt : d ≤ t) (small : 20*b ≤ d) (h : Partition c parts)
    (size : ∀ u ∈ c, u.length = a) (bounds : ∀ u ∈ c, ∀ x ∈ u, x.1 ≤ t) :
    ∃ ys : List Cell, Partition (Coins.draws t c) ys ∧
      2^a*P*ys.length ≤ arity t * ((P-1)*2^a*parts.length + mass c (blocked t d)) := by
  obtain ⟨ys,⟨pm,ok⟩,le⟩ := step_parts price dt small parts h.2
    (fun _ m => size _ (h.1.symm.subset m)) (fun _ m => bounds _ (h.1.symm.subset m))
  have eq : (Coins.draws t c).Perm (Coins.draws t parts.flatten) := by
    have e (f : Mark → Mark) : (carry f c).Perm (carry f parts.flatten) := h.1.map _
    unfold Coins.draws
    generalize box t (t+1) (t+2) = L
    induction L with
    | nil => exact .nil
    | cons x xs ih => exact (e (run x)).append ih
  exact ⟨ys,⟨eq.trans pm,ok⟩,by rw [mass_perm h.1]; exact le⟩


/-- Rank zero is reserved. All physical marks have positive ranks. -/
def setup (j : Nat) (x : Mark) := if x.1 = 0 then x else setupMark j x

theorem setup_motion (j : Nat) : Motion (setup j) := by
  constructor
  · intro x y
    unfold setup setupMark
    repeat' split
    all_goals first | omega | (dsimp; omega)
  · have twice (x : Mark) : setup j (setup j x) = x := by
      by_cases z : x.1 = 0
      · simp [setup,z]
      have pos : 0 < (setupMark j x).1 := by
        unfold setupMark
        split <;> first | omega | (dsimp; omega)
      simp only [setup,if_neg z,if_neg (Nat.ne_of_gt pos),setup_twice j (show 1 ≤ x.1 by omega)]
    intro x y e
    have eq := congrArg (setup j) e
    rwa [twice,twice] at eq

theorem Partition.carry {parts : List Cell} {f : Mark → Mark} (h : Partition c parts)
    (m : Motion f) : Partition (Coins.carry f c) (parts.map (Coins.carry f)) := by
  constructor
  · have pm := h.1.map (List.map f)
    rw [List.map_flatten] at pm
    exact pm
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨k,hk⟩ := h.2 x hx
    exact ⟨k,hk.carry m⟩

theorem Partition.append {parts ps : List Cell} {z : Cell} (h : Partition c parts)
    (g : Partition z ps) : Partition (c ++ z) (parts ++ ps) := by
  refine ⟨by rw [List.flatten_append]; exact h.1.append g.1,?_⟩
  intro y m
  exact (List.mem_append.mp m).elim (h.2 y) (g.2 y)

/-- Ordinary insertions and setup choices preserve the normalized
cell count between the triples used for pairing. -/
theorem transport {parts : List Cell} (h : Partition c parts) (fs : List (Mark → Mark))
    (motion : ∀ f ∈ fs, Motion f) :
    ∃ ys, Partition (fs.flatMap (fun f => carry f c)) ys ∧ ys.length = fs.length*parts.length := by
  induction fs with
  | nil => exact ⟨[],⟨.nil,by simp⟩,by simp⟩
  | cons f fs ih =>
    obtain ⟨ys,g,len⟩ := ih (fun _ m => motion _ (.tail _ m))
    exact ⟨_,(h.carry (motion f (.head _))).append g,
      by simp [len,Nat.add_mul,Nat.add_comm]⟩

theorem initial (fresh : ∀ u ∈ c, (u.map Prod.fst).Nodup) :
    Partition c (c.map fun u => [u]) := by
  constructor
  · suffices eq : (c.map fun u => [u]).flatten = c by rw [eq]
    clear fresh
    induction c <;> simp_all
  · intro z m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    exact ⟨0,singleton u (fresh _ hu)⟩

end BurntMean.Coins
