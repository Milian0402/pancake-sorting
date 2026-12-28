import mean.MeanMass

/-!
# Candidate lists independent of rank and orientation

A name is assigned once, at insertion. A setup at a name x can join
a recent prefix to a path beginning at x, or expose a tail of such a
path. We retain both directions and allow duplicates. The lists depend
only on the sequence of pivot names. Even though their worst sizes
can grow fast, their means grow at most polynomially in the ratio of
the final size to the seed size.
-/
namespace BurntMean.Families

abbrev Path := List Nat
abbrev Family := Nat → List Path

structure Board where
  ordinary : Family
  top : Family

def both (ps : List Path) := ps ++ ps.map List.reverse

def empty : Board where
  ordinary _ := []
  top
    | 0 => [[]]
    | _+1 => []

/-- At size t the next name is t itself. -/
def insert (t : Nat) (F : Board) : Board where
  ordinary
    | 0 => []
    | k+1 => F.ordinary (k+1) ++ both ((F.top k).map (List.cons t))
  top
    | 0 => [[]]
    | k+1 => (F.top k).map (List.cons t)

def grow (s : Nat) : Nat → Board → Board
  | 0, F => F
  | j+1, F => insert (s+j) (grow s j F)

def seed (s : Nat) := grow 1 (s-1) empty

def starts (x : Nat) (ps : List Path) :=
  ps.filter (fun p => p.head? == some x)

def join (F : Board) (k b x : Nat) :=
  (F.top b).flatMap fun p =>
    (starts x (F.ordinary (k-b+1))).map fun q => p.reverse ++ q

def additions (F : Board) (k x : Nat) :=
  both ((List.range (k+1)).flatMap fun b => join F k b x)

def setup (x : Nat) (F : Board) : Board where
  ordinary
    | 0 => []
    | k+1 => F.ordinary (k+1) ++ additions F k x
  top
    | 0 => [[]]
    | k+1 => (starts x (F.ordinary (k+2))).map List.tail

/-- Restrict the setups in a block to names present before it began. -/
def pivots (s : Nat) := List.range' 1 (s-1)

def next (s l : Nat) (F : Board) :=
  (pivots s).map fun x => setup x (grow s l F)

def histories (s l : Nat) : Nat → List Board
  | 0 => [seed s]
  | j+1 => (histories s l j).flatMap (next (s+j*l) l)

def ordinary (H : List Board) (k : Nat) :=
  mass H (fun F => (F.ordinary k).length)

def top (H : List Board) (k : Nat) :=
  mass H (fun F => (F.top k).length)

variable {s l j k b M C : Nat} {H : List Board}

theorem both_size (ps : List Path) : (both ps).length = 2 * ps.length := by
  simp [both,Nat.two_mul]

theorem insert_size (t : Nat) (F : Board) (k : Nat) :
    ((insert t F).ordinary (k+1)).length =
      (F.ordinary (k+1)).length + 2 * (F.top k).length := by
  simp only [insert,List.length_append,both_size,List.length_map]

theorem grow_top (s j : Nat) (F : Board) (k : Nat) :
    ((grow s j F).top k).length =
      if j ≤ k then (F.top (k-j)).length else 1 := by
  induction j generalizing k with
  | zero => simp [grow]
  | succ j ih =>
    cases k with
    | zero => simp [grow,insert]
    | succ k =>
      change (((grow s j F).top k).map _).length = _
      simp only [List.length_map,ih,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]

def Standard (F : Board) := F.top 0 = [[]]

theorem fresh_top {F : Board} (h : Standard F) (s : Nat) (le : k ≤ l) :
    ((grow s l F).top k).length = 1 := by
  rw [grow_top]
  split
  · rw [show k-l = 0 by omega,h]; rfl
  · rfl

theorem grow_standard {F : Board} (h : Standard F) (s l : Nat) : Standard (grow s l F) := by
  cases l with
  | zero => exact h
  | succ => rfl

theorem histories_standard (s l j : Nat) : ∀ F ∈ histories s l j, Standard F := by
  intro F h
  cases j with
  | zero =>
    rw [histories,List.mem_singleton] at h
    subst F
    exact grow_standard (F := empty) rfl _ _
  | succ j =>
    rw [histories,List.mem_flatMap] at h
    obtain ⟨G,_,m⟩ := h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    rfl

theorem histories_length (s l j : Nat) :
    (histories s l (j+1)).length = (histories s l j).length * (s+j*l-1) := by
  rw [histories]
  generalize histories s l j = H
  induction H with
  | nil => simp
  | cons F H ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    simp [next,pivots]

private theorem add_mass {α : Type} (H : List α) (f g : α → Nat) :
    mass H (fun a => f a + g a) = mass H f + mass H g := by
  induction H <;> simp_all only [mass_nil,mass_cons] <;> omega

private theorem map_mass {α β : Type} (H : List α) (u : α → β) (g : β → Nat) :
    mass (H.map u) g = mass H (fun a => g (u a)) := by
  simp only [mass,List.map_map,Function.comp_def]

private theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    mass xs (fun x => mass ys (f x)) = mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [mass_const]
  | cons x xs ih =>
    rw [mass_cons,ih]
    simp only [mass_cons,add_mass]

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = mass xs (fun a => (f a).length) := by
  induction xs <;> simp_all


/-- Each oriented word can start at at most one pivot. -/
theorem starts_total (s : Nat) (ps : List Path) :
    mass (pivots s) (fun x => (starts x ps).length) ≤ ps.length := by
  have once (p : Path) :
      mass (pivots s) (fun x => if p.head? == some x then 1 else 0) ≤ 1 := by
    cases p with
    | nil => simp [mass_const]
    | cons y ys =>
      have eq (l : List Nat) :
          mass l (fun x => if (y :: ys).head? == some x then 1 else 0) = l.count y := by
        induction l with
        | nil => simp
        | cons x l ih =>
          rw [mass_cons,ih,List.count_cons]
          by_cases e : x = y <;> simp [e,Ne.symm,Nat.add_comm]
      rw [eq, (show (pivots s).Nodup from List.nodup_range' _).count]
      split <;> decide
  induction ps with
  | nil => simp [starts,mass_const]
  | cons p ps ih =>
    have step (x : Nat) : (starts x (p::ps)).length =
        (if p.head? == some x then 1 else 0) + (starts x ps).length := by
      unfold starts
      rw [List.filter_cons]
      split <;> simp [Nat.add_comm]
    simp only [step,add_mass,List.length_cons]
    have := once p
    omega

theorem join_size (F : Board) (k b x : Nat) :
    (join F k b x).length = (F.top b).length * (starts x (F.ordinary (k-b+1))).length := by
  simp only [join,flat_length,List.length_map,mass_const]

theorem join_total {F : Board} (small : (F.top b).length = 1) (s k : Nat) :
    mass (pivots s) (fun x => (join F k b x).length) ≤ (F.ordinary (k-b+1)).length := by
  simp only [join_size,small,Nat.one_mul]
  exact starts_total s _

theorem setup_total (s k : Nat) (F : Board) (fresh : ∀ b ≤ k, (F.top b).length = 1) :
    mass (pivots s) (fun x => ((setup x F).ordinary (k+1)).length) ≤
      (s-1) * (F.ordinary (k+1)).length +
        2 * mass (List.range (k+1)) (fun b => (F.ordinary (k-b+1)).length) := by
  simp only [setup,List.length_append,additions,both_size,flat_length,add_mass,mass_const,
    mass_mul]
  rw [show (pivots s).length = s-1 by simp [pivots]]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [exchange _ _ (fun x b => (join F k b x).length)]
  exact mass_le fun b h => join_total (fresh b (Nat.le_of_lt_succ (List.mem_range.mp h))) s k

theorem setup_top (s k : Nat) (F : Board) :
    mass (pivots s) (fun x => ((setup x F).top (k+1)).length) ≤ (F.ordinary (k+2)).length := by
  simp only [setup,List.length_map]
  exact starts_total s _

/-- The common factor M clears denominators in these two mean estimates.
C already includes the number of incoming histories. -/
structure Bound (s l M C : Nat) (H : List Board) : Prop where
  standard : ∀ F ∈ H, Standard F
  ordinary : ∀ k ≤ l, M * Families.ordinary H (k+1) ≤ s * C
  top : ∀ k ≤ l, M * Families.top H k ≤ C

theorem Bound.count (h : Bound s l M C H) : M * H.length ≤ C := by
  have eq : Families.top H 0 = H.length := by
    have same : Families.top H 0 = mass H (fun _ => 1) := by
      unfold Families.top mass
      congr 1
      exact List.map_congr_left (fun F m => by rw [h.standard F m]; rfl)
    rw [same,mass_const,Nat.mul_one]
  rw [← eq]
  exact h.top _ (Nat.zero_le _)

theorem Bound.grow_top (h : Bound s l M C H) (lk : k ≤ l) (j : Nat) :
    M * mass H (fun F => ((grow s j F).top k).length) ≤ C := by
  simp only [Families.grow_top]
  by_cases e : j ≤ k
  · simp only [e,ite_true]
    exact h.top _ (by omega)
  · simp only [e,ite_false,mass_const,Nat.mul_one]
    exact h.count

theorem Bound.grow_ordinary (h : Bound s l M C H) (lk : k ≤ l) (j : Nat) :
    M * mass H (fun F => ((grow s j F).ordinary (k+1)).length) ≤ (s+2*j) * C := by
  induction j with
  | zero => simpa [grow,Families.ordinary] using h.ordinary k lk
  | succ j ih =>
    simp only [grow,insert_size,add_mass,mass_mul]
    rw [Nat.mul_add,Nat.mul_left_comm M 2]
    apply Nat.le_trans (Nat.add_le_add ih (Nat.mul_le_mul_left _ (h.grow_top lk j)))
    exact Nat.le_of_eq (by rw [← Nat.add_mul,Nat.mul_succ,Nat.add_assoc])


/-- Summing over the pivot cancels the degree at the starting name.
One extra term per possible prefix length remains. -/
theorem Bound.next_ordinary (h : Bound s l M C H) (lk : k ≤ l) :
    M * Families.ordinary (H.flatMap (next s l)) (k+1) ≤
      (s-1 + 2*(k+1)) * ((s + 2*l)*C) := by
  unfold Families.ordinary
  rw [mass_flat]
  simp only [next,map_mass]
  let Y (u : Nat) (F : Board) := ((grow s l F).ordinary (u+1)).length
  have each (F) (m : F ∈ H) := setup_total s k (grow s l F)
    (fun _ b => fresh_top (h.standard F m) _ (Nat.le_trans b lk))
  apply Nat.le_trans (Nat.mul_le_mul_left M (mass_le each))
  rw [add_mass,mass_mul,mass_mul,
    exchange _ _ (fun F b => Y (k-b) F),Nat.mul_add,
    Nat.mul_left_comm M (s-1),Nat.mul_left_comm M 2,Nat.add_mul]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (h.grow_ordinary lk l))
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mass_mul]
  have bound := mass_upper (xs := List.range (k+1)) (f := fun b => M * mass H (Y (k-b)))
    (fun b _ => h.grow_ordinary (Nat.le_trans (Nat.sub_le k b) lk) l)
  rw [List.length_range] at bound
  exact bound

theorem Bound.next_top (h : Bound s l M C H) (lk : k ≤ l) :
    M * Families.top (H.flatMap (next s l)) k ≤ (s+2*l)*C := by
  unfold Families.top
  rw [mass_flat]
  simp only [next,map_mass]
  cases k with
  | zero =>
    simp only [setup,List.length_cons,List.length_nil,mass_const,Nat.zero_add,Nat.mul_one]
    rw [show (pivots s).length = s-1 by simp [pivots],← Nat.mul_assoc,Nat.mul_comm _ (s-1)]
    exact Nat.mul_le_mul (by omega) h.count
  | succ k =>
    have each (F) (_ : F ∈ H) := setup_top s k (grow s l F)
    exact Nat.le_trans (Nat.mul_le_mul_left M (mass_le each)) (h.grow_ordinary lk l)

/-- A single factor absorbs all repeated additions. -/
private theorem factor (hs : 2 ≤ s) (hl : 1 ≤ l) :
    (s-1 + 2*(l+1)) * s^8 ≤ (s-1) * (s+l)^8 := by
  have binom (i : Nat) : s^i + i*l*s^(i-1) ≤ (s+l)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : (s^i + i*l*s^(i-1))*s + s^i*l ≤ (s+l)^(i+1) := by
        rw [Nat.pow_succ,Nat.mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      rw [Nat.succ_sub_one]
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.succ_sub_one, Nat.add_mul] at step
        rw [Nat.pow_succ s (i+1),Nat.pow_succ s i] at *
        apply Nat.le_trans _ step
        exact Nat.le_of_eq (by grind)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (binom 8))
  rw [Nat.add_mul,Nat.mul_add (s-1)]
  apply Nat.add_le_add_left
  have inc : 2*(l+1)*s ≤ (s-1)*(8*l) := by
    calc
      _ ≤ 4*l*(2*(s-1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by grind
  rw [← Nat.mul_assoc (s-1),show s^8 = s*s^7 by rw [Nat.pow_succ,Nat.mul_comm],
      ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ inc


private theorem ordinary_budget (hs : 2 ≤ s) (hl : 1 ≤ l) (le : k ≤ l) (T : Nat) :
    (s-1 + 2*(k+1)) * ((s + 2*l)*(2*s^9*T)) ≤
      (s+l) * (2*(s+l)^9*(T*(s-1))) := by
  have left := Nat.le_trans
    (Nat.mul_le_mul_right (s^8) (show s-1 + 2*(k+1) ≤ s-1 + 2*(l+1) by omega))
    (factor hs hl)
  have right : (s+2*l)*s ≤ (s+l)*(s+l) := by grind
  calc
    _ = ((s-1 + 2*(k+1)) * s^8) * ((s+2*l)*s) * (2*T) := by rw [Nat.pow_succ s 8]; ac_rfl
    _ ≤ ((s-1) * (s+l)^8) * ((s+l)*(s+l)) * (2*T) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul left right)
    _ = _ := by rw [Nat.pow_succ (s+l) 8]; ac_rfl

private theorem top_budget (hs : 2 ≤ s) (hl : 1 ≤ l) (T : Nat) :
    (s+2*l)*(2*s^9*T) ≤ 2*(s+l)^9*(T*(s-1)) := by
  have left := Nat.le_trans
    (Nat.mul_le_mul_right (s^8) (show s+2*l ≤ s-1 + 2*(l+1) by omega))
    (factor hs hl)
  calc
    _ = ((s+2*l)*s^8)*s*(2*T) := by rw [Nat.pow_succ s 8]; ac_rfl
    _ ≤ ((s-1)*(s+l)^8)*(s+l)*(2*T) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul left (Nat.le_add_right _ _))
    _ = _ := by rw [Nat.pow_succ (s+l) 8]; ac_rfl

private theorem seed_top (s k : Nat) : ((seed s).top k).length ≤ 1 := by
  rw [seed,grow_top]
  split
  · cases k-(s-1) <;> simp [empty]
  · exact Nat.le_refl _

private theorem seed_ordinary (s k : Nat) :
    ((seed s).ordinary (k+1)).length ≤ 2*s := by
  have bound (j : Nat) : ((grow 1 j empty).ordinary (k+1)).length ≤ 2*j := by
    induction j with
    | zero => simp [grow,empty]
    | succ j ih =>
      rw [grow,insert_size,Nat.mul_succ]
      have prev := seed_top (j+1) k
      rw [seed,Nat.succ_sub_one] at prev
      omega
  exact Nat.le_trans (bound _) (Nat.mul_le_mul_left _ (Nat.sub_le ..))

/-- At size m = s + jl, the expected number of length k+1 ordinary
candidates is at most 2m(m/s)^9. The corresponding bound for paths
from the exposed end is 2(m/s)^9. -/
theorem growth (hs : 2 ≤ s) (hl : 1 ≤ l) (j : Nat) :
    Bound (s+j*l) l (s^9) (2*(s+j*l)^9*(histories s l j).length) (histories s l j) := by
  induction j with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,histories,List.length_cons,List.length_nil,
      Nat.zero_add,Nat.mul_one]
    refine ⟨by rintro F m; rw [List.mem_singleton.mp m]; exact grow_standard (F := empty) rfl _ _,
      ?_,?_⟩
    · intro k _
      simp only [ordinary,mass_cons,mass_nil,Nat.add_zero]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (seed_ordinary s k))
        (Nat.le_of_eq (by ac_rfl))
    · intro k _
      simp only [top,mass_cons,mass_nil,Nat.add_zero]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (seed_top s k))
      rw [Nat.mul_one]; omega
  | succ j ih =>
    have size : 2 ≤ s+j*l := by omega
    refine ⟨histories_standard s l (j+1),?_,?_⟩
    · intro k lk
      rw [histories_length,histories,Nat.succ_mul j,← Nat.add_assoc]
      exact Nat.le_trans (ih.next_ordinary lk) (ordinary_budget size hl lk _)
    · intro k lk
      rw [histories_length,histories,Nat.succ_mul j,← Nat.add_assoc]
      exact Nat.le_trans (ih.next_top lk) (top_budget size hl _)

theorem polylog {n : Nat} (hs : 2 ≤ s) (hl : 1 ≤ l) (le : k ≤ l)
    (size : s+j*l ≤ n) (seedSize : n ≤ s*n.log2^4) :
    ordinary (histories s l j) (k+1) ≤
      (s+j*l) * (2*n.log2^36*(histories s l j).length) := by
  have h := (growth hs hl j).ordinary k le
  have pow := Nat.pow_le_pow_left (Nat.le_trans size seedSize) 9
  rw [Nat.mul_pow,← Nat.pow_mul] at pow
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s^9 from Nat.pow_pos (by omega))
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 pow)))
  exact Nat.le_of_eq (by rw [show 4*9 = 36 by decide]; ac_rfl)


/-- The same estimate during the insertion part of a block, including
the instant before the next setup. -/
theorem within_block {n u : Nat} (hs : 2 ≤ s) (hl : 1 ≤ l) (le : k ≤ l)
    (size : s+j*l ≤ n) (seedSize : n ≤ s*n.log2^4) :
    mass (histories s l j) (fun F => ((grow (s+j*l) u F).ordinary (k+1)).length) ≤
      (s+j*l + 2*u) * (2*n.log2^36*(histories s l j).length) := by
  have h := (growth hs hl j).grow_ordinary le u
  have pow := Nat.pow_le_pow_left (Nat.le_trans size seedSize) 9
  rw [Nat.mul_pow,← Nat.pow_mul] at pow
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s^9 from Nat.pow_pos (by omega))
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 pow)))
  exact Nat.le_of_eq (by rw [show 4*9 = 36 by decide]; ac_rfl)

/-! Inclusion lemmas for tracing ordinary and rooted paths. -/
variable {p q : Path} {F : Board}

theorem both_mem {xs : List Path} (hp : p ∈ xs) (dir : q = p ∨ q = p.reverse) :
    q ∈ both xs := by
  rcases dir with rfl|rfl
  · exact List.mem_append.mpr (.inl hp)
  · exact List.mem_append.mpr (.inr (List.mem_map_of_mem hp))

theorem insert_old (t : Nat) (hp : p ∈ F.ordinary (k+1)) :
    p ∈ (insert t F).ordinary (k+1) :=
  List.mem_append.mpr (.inl hp)

theorem insert_new (t : Nat) (hp : p ∈ F.top k)
    (dir : q = t :: p ∨ q = (t :: p).reverse) :
    q ∈ (insert t F).ordinary (k+1) :=
  List.mem_append.mpr (.inr (both_mem (List.mem_map_of_mem hp) dir))

theorem insert_top (t : Nat) (hp : p ∈ F.top k) :
    t :: p ∈ (insert t F).top (k+1) :=
  List.mem_map_of_mem hp

theorem setup_old (x : Nat) (hp : p ∈ F.ordinary (k+1)) :
    p ∈ (setup x F).ordinary (k+1) :=
  List.mem_append.mpr (.inl hp)

theorem setup_join {r : Path} {x : Nat} (bk : b ≤ k) (hp : p ∈ F.top b)
    (hq : x :: q ∈ F.ordinary (k-b+1))
    (dir : r = p.reverse ++ x :: q ∨ r = (p.reverse ++ x :: q).reverse) :
    r ∈ (setup x F).ordinary (k+1) := by
  have m : x :: q ∈ starts x (F.ordinary (k-b+1)) := List.mem_filter.mpr ⟨hq,by simp⟩
  have z : p.reverse ++ x :: q ∈ join F k b x :=
    List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨_,m,rfl⟩⟩
  exact List.mem_append.mpr (.inr (both_mem
    (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),z⟩) dir))

theorem setup_tail {x : Nat} (h : x :: p ∈ F.ordinary (k+2)) :
    p ∈ (setup x F).top (k+1) :=
  List.mem_map.mpr ⟨x :: p,List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

end BurntMean.Families
