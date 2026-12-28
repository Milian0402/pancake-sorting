import mean.MeanBase

/-!
The signed uniform law as an enumeration without repetitions. Choosing
the first signed entry leaves the uniform law on the remaining labels.
We use cyclic reindexing to count contacts at every position.
-/

namespace BurntMean

def signedPool (xs : List Nat) : List Int :=
  xs.map (fun i : Nat => (i:Int)) ++ xs.map (fun i : Nat => -(i:Int))

theorem mem_signedPool {a : Int} {xs : List Nat} :
    a ∈ signedPool xs ↔ a.natAbs ∈ xs := by
  simp only [signedPool,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨x,h,rfl⟩|⟨x,h,rfl⟩) <;> simpa using h
  · intro h
    by_cases pos : 0 ≤ a
    · exact .inl ⟨_,h,by omega⟩
    · exact .inr ⟨_,h,by omega⟩

theorem signedPool_length (xs : List Nat) :
    (signedPool xs).length = 2 * xs.length := by
  simp [signedPool,Nat.two_mul]

theorem signedPool_nodup {xs : List Nat} (d : xs.Nodup) (ok : 0 ∉ xs) :
    (signedPool xs).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ d
    intro x y ne
    omega
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ d
    intro x y ne
    omega
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have : x ≠ 0 := fun e => ok (e ▸ hx)
    omega

def world : Nat → List Nat → List (List Int)
  | 0, _ => [[]]
  | n+1, xs => (signedPool xs).flatMap fun a =>
      (world n (xs.erase a.natAbs)).map (List.cons a)

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (c : Nat)
    (e : ∀ i ∈ xs, (f i).length = c) : (xs.flatMap f).length = xs.length*c := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.flatMap_cons,List.length_append,e i (.head _),
      ih (fun j m => e j (.tail _ m)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem world_length {n : Nat} {xs : List Nat} (len : xs.length = n) :
    (world n xs).length = 2^n * fac n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [world,flat_length _ _ (2^n * fac n),signedPool_length,len,fac,Nat.pow_succ]
    · ac_rfl
    intro a ha
    rw [List.length_map]
    apply ih
    rw [List.length_erase_of_mem (mem_signedPool.mp ha),len,Nat.succ_sub_one]

theorem mem_world {n : Nat} {xs : List Nat} {w : List Int} (len : xs.length = n) :
    w ∈ world n xs ↔ (w.map Int.natAbs).Perm xs := by
  induction n generalizing xs w with
  | zero =>
    have := List.eq_nil_of_length_eq_zero len
    simp [world,this]
  | succ n ih =>
    rw [world,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,tail⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
      have e := mem_signedPool.mp ha
      have q := (ih (xs := xs.erase a.natAbs) (by rw [List.length_erase_of_mem e,len,Nat.succ_sub_one])).mp hv
      exact (q.cons a.natAbs).trans (List.perm_cons_erase e).symm
    · intro p
      cases w with
      | nil => have := p.length_eq; simp [len] at this
      | cons a w =>
        have ha : a.natAbs ∈ xs := p.mem_iff.mp (.head _)
        refine ⟨a,mem_signedPool.mpr ha,List.mem_map.mpr ⟨w,?_,rfl⟩⟩
        apply (ih (by rw [List.length_erase_of_mem ha,len,Nat.succ_sub_one])).mpr
        exact (p.trans (List.perm_cons_erase ha)).cons_inv

theorem world_nodup {n : Nat} {xs : List Nat} (d : xs.Nodup) (ok : 0 ∉ xs) :
    (world n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [world]
  | succ n ih =>
    rw [world]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (ih (d.erase a.natAbs) (fun h => ok (List.mem_of_mem_erase h)))
      intro u v ne e
      exact ne (List.cons.inj e).2
    · apply List.Pairwise.imp _ (signedPool_nodup d ok)
      intro x y ne u hu v hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact fun e => ne (List.cons.inj e).1

def sample (n : Nat) := world n (List.range' 1 n)

theorem sample_length (n : Nat) : (sample n).length = 2^n * fac n :=
  world_length (by simp)

theorem mem_sample {n : Nat} {xs : List Int} :
    xs ∈ sample n ↔ (xs.map Int.natAbs).Perm (List.range' 1 n) :=
  mem_world (by simp)

theorem sample_nodup (n : Nat) : (sample n).Nodup :=
  world_nodup (List.nodup_range' 1) (by simp [List.mem_range']; omega)

/-! Each pair of consecutive positions has the same contact sum as
the first pair, by cyclic symmetry of the uniform enumeration. -/
private def turn : List Int → List Int
  | [] => []
  | a::xs => xs ++ [a]

private theorem turn_perm (xs : List Int) : (turn xs).Perm xs := by
  cases xs with
  | nil => exact .refl _
  | cons a xs => exact List.perm_append_comm (l₁ := xs) (l₂ := [a])

private theorem turn_inv (xs : List Int) : turn (turn xs).reverse = xs.reverse := by
  cases xs <;> simp [turn]

private theorem turn_words (n : Nat) : ((sample n).map turn).Perm (sample n) := by
  have nd : ((sample n).map turn).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (sample_nodup n)
    intro u v ne e
    have h := turn_inv u
    rw [e, turn_inv] at h
    exact ne (by simpa using congrArg List.reverse h.symm)
  apply List.perm_iff_count.mpr
  intro u
  rw [nd.count, (sample_nodup n).count]
  have ok : u ∈ (sample n).map turn ↔ u ∈ sample n := by
    constructor
    · intro m
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
      exact mem_sample.mpr (((turn_perm v).map _).trans (mem_sample.mp mv))
    · intro m
      refine List.mem_map.mpr ⟨(turn u.reverse).reverse, mem_sample.mpr ?_, ?_⟩
      · exact ((List.reverse_perm _).map _).trans (((turn_perm _).map _).trans
          (((List.reverse_perm _).map _).trans (mem_sample.mp m)))
      · rw [turn_inv, List.reverse_reverse]
  simp only [ok]

private def first : List Int → Nat
  | a::b::_ => if b = a+1 then 1 else 0
  | _ => 0

private def scan : Nat → List Int → Nat
  | 0, _ => 0
  | n+1, w => first w + scan n (turn w)

private theorem scan_append (u v : List Int) (n : Nat) (len : u.length = n+1) :
    scan n (u++v) = contacts u := by
  induction n generalizing u v with
  | zero =>
    match u with
    | [] => contradiction
    | [_] => rfl
    | _::_::_ => simp at len
  | succ n ih =>
    match u with
    | [] => contradiction
    | [_] => simp at len
    | a::b::t =>
      have e : (b::t).length = n+1 := Nat.succ.inj len
      rw [scan, List.cons_append, turn, List.append_assoc, ih _ _ e, contacts]
      rfl

private theorem sum_pair {α : Type} (ls : List α) (f g : α → Nat) :
    (ls.map fun u => f u + g u).sum = (ls.map f).sum + (ls.map g).sum := by
  induction ls with
  | nil => rfl
  | cons _ ls ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem sum_scan (k : Nat) (n : Nat) :
    ((sample k).map (scan n)).sum = n * ((sample k).map first).sum := by
  induction n with
  | zero =>
    have zero (ls : List (List Int)) : (ls.map (scan 0)).sum = 0 := by
      induction ls <;> simp_all [scan]
    rw [zero,Nat.zero_mul]
  | succ n ih =>
    have step : scan (n+1) = fun w => first w + (scan n ∘ turn) w := by
      funext w
      rfl
    rw [step,sum_pair,← List.map_map, ((turn_words k).map _).sum_nat, ih,Nat.succ_mul,Nat.add_comm]


private theorem all_pairs (n : Nat) :
    ((sample n).map contacts).sum = (n-1) * ((sample n).map first).sum := by
  rw [← sum_scan n]
  congr 1
  apply List.map_congr_left
  intro u m
  have len : u.length = n := by simpa using (mem_sample.mp m).length_eq
  cases u with
  | nil => rw [← len]; rfl
  | cons i u =>
    have h := scan_append (i::u) [] u.length rfl
    rw [← len,List.length_cons,Nat.succ_sub_one]
    simpa using h.symm

private theorem sum_const {α : Type} (ls : List α) (c : Nat) :
    (ls.map fun _ => c).sum = c*ls.length := by
  induction ls with
  | nil => simp
  | cons _ ls ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem sum_blocks {α β : Type} (ls : List α) (f : α → List β) (g : β → Nat) :
    ((ls.flatMap f).map g).sum = (ls.map fun a => ((f a).map g).sum).sum := by
  induction ls with
  | nil => rfl
  | cons a ls ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih]; rfl


private theorem one_target (L : List Int) (f : Int → Nat) (x : Int) (c : Nat)
    (d : L.Nodup) (val : ∀ y ∈ L, f y = if y = x then c else 0) :
    (L.map f).sum ≤ c := by
  have eq : (L.map f).sum = L.count x * c := by
    clear d
    induction L with
    | nil => simp
    | cons y L ih =>
      rw [List.map_cons,List.sum_cons,val y (.head _),
        ih (fun a h => val a (.tail _ h)),List.count_cons]
      by_cases h : y = x <;> simp [h, Nat.succ_mul,Nat.add_comm]
  rw [eq,d.count]
  split <;> simp

private theorem sum_first {n : Nat} {xs : List Nat} (a : Int)
    (d : xs.Nodup) (ok : 0 ∉ xs) (len : xs.length = n+1) :
    (((world (n+1) xs).map (List.cons a)).map first).sum ≤ 2^n * fac n := by
  rw [world,List.map_map,sum_blocks]
  apply one_target _ _ (a+1) _ (signedPool_nodup d ok)
  intro b hb
  have size : (xs.erase b.natAbs).length = n := by
    rw [List.length_erase_of_mem (mem_signedPool.mp hb),len,Nat.succ_sub_one]
  rw [List.map_map]
  have eval : (first ∘ List.cons a) ∘ List.cons b =
      fun _ => if b = a+1 then 1 else 0 := rfl
  rw [eval,sum_const,world_length size]
  split <;> simp

private theorem sum_bound {α : Type} (ls : List α) (f g : α → Nat)
    (le : ∀ i ∈ ls, f i ≤ g i) : (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons i ls ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le _ (.head _)) (ih (fun _ m => le _ (.tail _ m)))

/-- Given the first signed letter there is at most one choice of
second signed letter creating a correct contact. Each of the n−1
positions has the same count. -/
theorem twice_sum_contacts (n : Nat) :
    2 * ((sample n).map contacts).sum ≤ (sample n).length := by
  rw [all_pairs]
  match n with
  | 0 => simp
  | 1 => simp
  | k+2 =>
    let pool := List.range' 1 (k+2)
    have h : ((sample (k+2)).map first).sum ≤ 2^k * fac k * (signedPool pool).length := by
      change ((world (k+2) pool).map first).sum ≤ _
      rw [world,sum_blocks,← sum_const]
      apply sum_bound
      intro a ha
      have ok : 0 ∉ pool := by simp [pool,List.mem_range']; omega
      exact sum_first a ((List.nodup_range' 1).erase _) (fun m => ok (List.mem_of_mem_erase m))
        (by rw [List.length_erase_of_mem (mem_signedPool.mp ha)]; simp [pool])
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h))
    rw [sample_length,fac,fac,Nat.pow_succ,Nat.pow_succ,signedPool_length,Nat.succ_sub_one]
    have e : pool.length = k+2 := by simp [pool]
    rw [e]
    exact Nat.le_of_eq (by ac_rfl)

theorem sum_contacts (n : Nat) : ((sample n).map contacts).sum ≤ (sample n).length := by
  have := twice_sum_contacts n
  omega

end BurntMean
