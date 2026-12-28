import mean.MeanMass

/-!
# Short gaps under uniform sampling without replacement

The ordered sample contains k distinct ranks from 1 to m. We count
a hit when a newly sampled rank lies at distance below 2d from m
or an earlier rank. Non-hits are separated by at least 2d, so a hit
can be within distance d of at most one non-hit. We bound the
exponential moment of the total number of hits during sampling.
-/
namespace BurntMean.Gaps

abbrev Near (d x y : Nat) : Prop := x < y+d ∧ y < x+d

abbrev Hit (m d : Nat) (xs : List Nat) (x : Nat) : Prop :=
  Near (2*d) x m ∨ ∃ y ∈ xs, Near (2*d) x y

abbrev Bad (m d : Nat) (xs : List Nat) (x : Nat) : Prop :=
  Near d x m ∨ ∃ y ∈ xs, y ≠ x ∧ Near d x y

def ineligible (m d : Nat) (xs : List Nat) :=
  (xs.filter (fun x => decide (Bad m d xs x))).length

private def score (m d : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => score m d xs + if Hit m d xs x then 1 else 0

def hits (m d : Nat) (xs : List Nat) := score m d xs.reverse

variable {m d k x y : Nat} {xs ys : List Nat}

theorem hits_append (m d : Nat) (xs : List Nat) (x : Nat) :
    hits m d (xs ++ [x]) = hits m d xs + if Hit m d xs x then 1 else 0 := by
  simp [hits,score,Hit]

private theorem separate (m d : Nat) (xs : List Nat) :
    ∃ cs ps : List Nat, (cs ++ ps).Perm xs ∧ ps.length = score m d xs ∧
      (∀ x ∈ cs, ¬ Near (2*d) x m) ∧ cs.Pairwise (fun x y => ¬ Near (2*d) x y) := by
  induction xs with
  | nil => exact ⟨[],[],.nil,rfl,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨cs,ps,perm,len,ends,sep⟩ := ih
    rw [score]
    split
    · exact ⟨cs,x::ps,List.perm_middle.trans (perm.cons _),by simp [len],ends,sep⟩
    · rename_i h
      refine ⟨x::cs,ps,perm.cons x,by simp [len],?_,List.pairwise_cons.mpr ⟨?_,sep⟩⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|inList
        · exact fun near => h (.inl near)
        exact ends y inList
      · intro y hy near
        exact h (.inr ⟨y,perm.subset (List.mem_append.mpr (.inl hy)),near⟩)

private theorem apart (sep : xs.Pairwise (fun x y => ¬ Near (2*d) x y))
    (hx : x ∈ xs) (hy : y ∈ xs) (ne : y ≠ x) : ¬ Near (2*d) x y := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp hx with rfl|tailx
    · exact before y ((List.mem_cons.mp hy).resolve_left ne)
    rcases List.mem_cons.mp hy with rfl|taily
    · exact fun h => before x tailx ⟨h.2,h.1⟩
    exact ih rest tailx taily

private theorem assigned (sep : xs.Pairwise (fun x y => ¬ Near (2*d) x y))
    (close : ∀ x ∈ xs, ∃ y ∈ ys, Near d x y) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨y,hy,near⟩ := close x (.head _)
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp sep
    have more : ∀ z ∈ xs, ∃ w ∈ ys.erase y, Near d z w := by
      intro z hz
      obtain ⟨w,hw,s⟩ := close z (.tail _ hz)
      have ne : w ≠ y := by
        rintro rfl
        apply before z hz
        unfold Near at *
        omega
      exact ⟨w,(List.mem_erase_of_ne ne).mpr hw,s⟩
    have rem := ih rest more
    rw [List.length_erase_of_mem hy] at rem
    have pos := List.length_pos_of_mem hy
    rw [List.length_cons]
    omega

/-- Every ineligible non-hit has its own distinct hit as a witness. -/
theorem ineligible_le (m d : Nat) (xs : List Nat) : ineligible m d xs ≤ 2*hits m d xs := by
  obtain ⟨cs,ps,perm,len,ends,sep⟩ := separate m d xs.reverse
  have split := perm.trans (List.reverse_perm _)
  let p := fun x => decide (Bad m d xs x)
  have count : (cs.filter p).length ≤ ps.length := by
    apply assigned (sep.filter p)
    intro x hx
    obtain ⟨mem,bad⟩ := List.mem_filter.mp hx
    have h : Bad m d xs x := of_decide_eq_true bad
    rcases h with near|⟨y,hy,ne,near⟩
    · apply False.elim
      apply ends x mem
      unfold Near at *
      omega
    have outside : y ∉ cs := by
      intro h
      apply apart sep mem h ne
      unfold Near at *
      omega
    exact ⟨y,(List.mem_append.mp (split.symm.subset hy)).resolve_left outside,near⟩
  unfold ineligible hits
  rw [← (split.filter p).length_eq,List.filter_append,List.length_append,← len]
  have h := List.length_filter_le p ps
  omega

theorem ineligible_weight (m d : Nat) (xs : List Nat) :
    2^(2*ineligible m d xs) ≤ 256^hits m d xs := by
  rw [show 256 = 2^8 by decide, ← Nat.pow_mul]
  have := ineligible_le m d xs
  exact Nat.pow_le_pow_right (by decide) (by omega)


def pool (m : Nat) (xs : List Nat) := (List.range' 1 m).filter fun x => decide (x ∉ xs)

theorem mem_pool : x ∈ pool m xs ↔ (1 ≤ x ∧ x ≤ m) ∧ x ∉ xs := by
  simp [pool,List.mem_range'_1,Nat.add_comm 1 m,Nat.lt_succ_iff]

theorem pool_nodup (m : Nat) (xs : List Nat) : (pool m xs).Nodup :=
  (List.nodup_range' 1).filter _

private theorem pool_size (nd : xs.Nodup) (inside : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ m) :
    (pool m xs).length = m-xs.length := by
  let p := fun x => decide (x ∉ xs)
  let rest := (List.range' 1 m).filter fun x => !(p x)
  have perm : rest.Perm xs := by
    have rnodup : rest.Nodup := (List.nodup_range' 1).filter _
    apply List.perm_iff_count.mpr
    intro i
    rw [nd.count,rnodup.count]
    have h : i ∈ rest ↔ i ∈ xs := by
      simp only [rest,p,List.mem_filter,List.mem_range'_1,Bool.not_eq_true',
        decide_eq_false_iff_not,Decidable.not_not]
      exact ⟨fun h => h.2, fun h => ⟨by have := inside i h; omega,h⟩⟩
    simp only [h]
  have lengths : ((pool m xs) ++ rest).length = (List.range' 1 m).length :=
    (List.filter_append_perm p _).length_eq
  rw [List.length_append,List.length_range',perm.length_eq] at lengths
  omega

/-- Enumerate the ordered samples, appending one previously unused rank each time. -/
def draws (m : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (draws m k).flatMap fun xs => (pool m xs).map fun x => xs ++ [x]

theorem mem_draws : xs ∈ draws m k ↔
    xs.length = k ∧ xs.Nodup ∧ ∀ x ∈ xs, 1 ≤ x ∧ x ≤ m := by
  induction k generalizing xs with
  | zero =>
    constructor
    · intro h
      have e : xs = [] := by simpa [draws] using h
      simp [e]
    · rintro ⟨l,_⟩
      simp [List.eq_nil_of_length_eq_zero l,draws]
  | succ k ih =>
    rw [draws,List.mem_flatMap]
    constructor
    · rintro ⟨ys,hy,hx⟩
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp hx
      obtain ⟨len,nd,bounds⟩ := ih.mp hy
      obtain ⟨range,fresh⟩ := mem_pool.mp mx
      refine ⟨by simp [len],List.nodup_append.mpr ⟨nd,by simp,?_⟩,?_⟩
      · rintro z mz y my e
        have : y = x := by simpa using my
        exact fresh (this ▸ e ▸ mz)
      · intro y h
        rcases List.mem_append.mp h with mem|mem
        · exact bounds y mem
        · rwa [show y = x by simpa using mem]
    · rintro ⟨l,nd,bounds⟩
      have split : ∃ ys x, xs = ys ++ [x] := by
        cases e : xs.reverse with
        | nil => simp [List.reverse_eq_nil_iff.mp e] at l
        | cons x ys => exact ⟨ys.reverse,x,by simpa using congrArg List.reverse e⟩
      obtain ⟨ys,x,rfl⟩ := split
      have parts := List.nodup_append.mp nd
      refine ⟨ys,ih.mpr ⟨by simpa using l,parts.1,?_⟩,
        List.mem_map.mpr ⟨x,mem_pool.mpr ⟨bounds x (by simp),?_⟩,rfl⟩⟩
      · exact fun y my => bounds y (List.mem_append.mpr (.inl my))
      · exact fun mem => parts.2.2 _ mem _ (by simp) rfl

theorem draws_nodup (m k : Nat) : (draws m k).Nodup := by
  induction k with
  | zero => simp [draws]
  | succ k ih =>
    rw [draws]
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro xs _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (pool_nodup m xs)
      intro x y ne e
      have := (List.append_inj' e rfl).2
      exact ne (List.cons.inj this).1
    · apply List.Pairwise.imp _ ih
      intro xs ys ne u hx v hy e
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
      exact ne (List.append_inj' e rfl).1


theorem draws_mass (m k : Nat) (f : List Nat → Nat) :
    mass (draws m (k+1)) f =
    mass (draws m k) (fun xs => mass (pool m xs) (fun x => f (xs++[x]))) := by
  rw [draws,mass_flat]
  simp only [mass,List.map_map,Function.comp_def]

theorem pool_length (h : xs ∈ draws m k) : (pool m xs).length = m-k := by
  obtain ⟨len,nd,bounds⟩ := mem_draws.mp h
  rw [pool_size nd bounds,len]

theorem draws_length (m k : Nat) :
    (draws m (k+1)).length = (draws m k).length * (m-k) := by
  have h := draws_mass m k (fun _ => 1)
  rw [mass_const,Nat.mul_one] at h
  rw [h,← mass_const]
  unfold mass
  congr 1
  apply List.map_congr_left
  intro xs hx
  change mass (pool m xs) (fun _ => 1) = m-k
  rw [mass_const,Nat.mul_one,pool_length hx]

private def zones (d : Nat) (centres : List Nat) :=
  centres.flatMap fun y => List.range' (y-2*d) (4*d)

private theorem zones_size (d : Nat) (centres : List Nat) :
    (zones d centres).length = 4*d*centres.length := by
  induction centres with
  | nil => simp [zones]
  | cons x xs ih =>
    unfold zones at *
    rw [List.flatMap_cons,List.length_append,List.length_range',ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

/-- For k earlier samples at most 4d(k+1) available ranks are hits.
Overlaps between the k+1 neighborhoods do not require correction. -/
theorem hits_available (m d : Nat) (xs : List Nat) :
    ((pool m xs).filter (fun i => decide (Hit m d xs i))).length ≤ 4*d*(xs.length+1) := by
  let bad := (pool m xs).filter (fun i => decide (Hit m d xs i))
  have sub : bad ⊆ zones d (m::xs) := by
    intro i hi
    have h : Hit m d xs i := of_decide_eq_true (List.mem_filter.mp hi).2
    have find : ∃ y ∈ m::xs, Near (2*d) i y := by
      rcases h with near|⟨y,hy,near⟩
      · exact ⟨m,.head _,near⟩
      · exact ⟨y,.tail _ hy,near⟩
    obtain ⟨y,hy,near⟩ := find
    apply List.mem_flatMap.mpr
    refine ⟨y,hy,List.mem_range'_1.mpr ?_⟩
    unfold Near at near
    omega
  have h := mass_subset ((pool_nodup m xs).filter _) sub (fun _ => 1)
  simpa only [mass_const, Nat.mul_one, zones_size, List.length_cons] using h

private theorem branch_exact (m d : Nat) (xs ys : List Nat) :
    mass ys (fun y => 256^hits m d (xs ++ [y])) =
      (ys.length + 255*(ys.filter (fun i => decide (Hit m d xs i))).length)*256^hits m d xs := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [mass_cons,hits_append,ih,List.length_cons,List.filter_cons]
    by_cases h : Hit m d xs y
    · simp only [h,decide_true,ite_true,List.length_cons,Nat.pow_succ]
      grind
    · simp only [h,decide_false,ite_false,Bool.false_eq_true,Nat.add_zero]
      grind

private theorem branch_bound (d : Nat) (h : xs ∈ draws m k) :
    mass (pool m xs) (fun y => 256^hits m d (xs ++ [y])) ≤
      (m-k + 1024*d*(k+1))*256^hits m d xs := by
  rw [branch_exact,pool_length h]
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_left
  have hi := hits_available m d xs
  rw [(mem_draws.mp h).1] at hi
  calc
    _ ≤ 256*(4*d*(k+1)) := Nat.mul_le_mul (by decide) hi
    _ = _ := by grind

theorem step (m d k : Nat) :
    mass (draws m (k+1)) (fun xs => 256^hits m d xs) ≤
      (m-k + 1024*d*(k+1))*mass (draws m k) (fun xs => 256^hits m d xs) := by
  rw [draws_mass,← mass_mul]
  exact mass_le (fun _ h => branch_bound d h)


private theorem step_factor (room : 4096*(k+1)^2*d ≤ m) :
    (m-k + 1024*d*(k+1))*(m + 4096*k^2*d) ≤ (m + 4096*(k+1)^2*d)*(m-k) := by
  by_cases zero : d = 0
  · simp [zero,Nat.mul_comm]
  let u := 1024*d*(k+1)
  have grow : 4096*k^2*d + 4*u ≤ 4096*(k+1)^2*d := by
    have le : k*k + (k+1) ≤ (k+1)*(k+1) := by rw [Nat.succ_mul, Nat.mul_succ k]; omega
    rw [Nat.pow_two k,Nat.pow_two (k+1)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right d (Nat.mul_le_mul_left 4096 le))
    unfold u
    exact Nat.le_of_eq (by grind)
  have enough : k+1 ≤ u := Nat.le_mul_of_pos_left _ (by omega : 0 < 1024*d)
  have cost : m + 4096*k^2*d ≤ 4*(m-k) := by omega
  calc
    _ = (m-k)*(m + 4096*k^2*d) + u*(m + 4096*k^2*d) := by rw [Nat.add_mul]
    _ ≤ (m-k)*(m + 4096*k^2*d) + u*(4*(m-k)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _
    _ = (m + (4096*k^2*d + 4*u))*(m-k) := by
      rw [← Nat.add_assoc, Nat.add_mul _ (4*u)]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left grow _)

/-- The mean of 256^hits over all ordered injections is at most
1 + 4096 k²d/m when 4096 k²d ≤ m. The statement clears denominators. -/
theorem moment (room : 4096*k^2*d ≤ m) :
    m * mass (draws m k) (fun xs => 256^hits m d xs) ≤
      (m + 4096*k^2*d)*(draws m k).length := by
  induction k with
  | zero => simp [draws,hits,score]
  | succ k ih =>
    have sub := Nat.le_trans (Nat.mul_le_mul_right d
      (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left (Nat.le_succ k) 2))) room
    apply Nat.le_trans (Nat.mul_le_mul_left m (step m d k))
    rw [Nat.mul_left_comm m,draws_length]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (ih sub))
    rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (step_factor room))
    exact Nat.le_of_eq (by ac_rfl)

/-- The same relative error works for the exponential of twice
the ineligible count. -/
theorem ineligible_moment (room : 4096*k^2*d ≤ m) :
    m * mass (draws m k) (fun xs => 2^(2*ineligible m d xs)) ≤
      (m + 4096*k^2*d)*(draws m k).length := by
  apply Nat.le_trans _ (moment room)
  exact Nat.mul_le_mul_left _ (mass_le (fun xs _ => ineligible_weight m d xs))

end BurntMean.Gaps

