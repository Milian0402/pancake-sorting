import mean.MeanClose
import mean.MeanDistance
import mean.MeanTilts

/-!
The two branches starting with a and b have a bijection of continuations.
Keep every sign, replacing the one copy of |b| in the tail by |a|. For
the full signed stacks this changes at most two positions. The paired
exponential moment hence grows by a controlled factor per exposure.
-/
namespace BurntMean.Tilts

abbrev Word := List Int
variable {n k d : Nat} {xs : List Nat} {u : Word} {a b : Int}

private def retag (a b c : Int) :=
  if c.natAbs = b.natAbs then
    if c < 0 then -(a.natAbs : Int) else (a.natAbs : Int)
  else c

private def couple (a b : Int) (v : Word) := v.map (retag a b)

private def One (u v : Word) : Prop :=
  u = v ∨ ∃ (q t : Word) (c d : Int), u = q ++ c :: t ∧ v = q ++ d :: t

private theorem relabel_ok (nz : 0 < a.natAbs) (d : (a :: u).map Int.natAbs |>.Nodup)
    (hb : b.natAbs ∈ (a :: u).map Int.natAbs) :
    ((b :: couple a b u).map Int.natAbs).Perm ((a :: u).map Int.natAbs) ∧
      couple b a (couple a b u) = u ∧ One u (couple a b u) := by
  rw [List.map_cons,List.nodup_cons] at d
  rw [List.map_cons,List.mem_cons] at hb
  have fixed (x y : Int) (v : Word) (m : y.natAbs ∉ v.map Int.natAbs) :
      couple x y v = v := by
    unfold couple
    conv => rhs; rw [← List.map_id (l := v)]
    apply List.map_congr_left
    intro i hi
    have ne : i.natAbs ≠ y.natAbs := fun e => m (List.mem_map.mpr ⟨i,hi,e⟩)
    simp [retag,ne]
  by_cases same : b.natAbs = a.natAbs
  · rw [fixed a b _ (by rw [same]; exact d.1),fixed b a _ d.1]
    exact ⟨by rw [List.map_cons,List.map_cons,same],rfl,.inl rfl⟩
  obtain ⟨c,hc,e⟩ := List.mem_map.mp (hb.resolve_left same)
  obtain ⟨q,t,rfl⟩ := List.append_of_mem hc
  have away : c.natAbs ∉ (q ++ t).map Int.natAbs := by
    have h := (List.perm_middle.map Int.natAbs).nodup d.2
    exact (List.nodup_cons.mp h).1
  have edge (z : Int) (h : z.natAbs ∉ (q ++ t).map Int.natAbs) :
      ∀ (x w : Int), couple x z (q ++ w :: t) = q ++ retag x z w :: t := by
    rw [List.map_append,List.mem_append,not_or] at h
    intro x w
    have l := fixed x z q h.1
    have r := fixed x z t h.2
    unfold couple at *
    rw [List.map_append,List.map_cons,l,r]
  have changeAbs : (retag a b c).natAbs = a.natAbs := by
    simp only [retag,e,ite_true]
    split <;> omega
  have restore : retag b a (retag a b c) = c := by
    simp only [retag,e,ite_true]
    repeat' split
    all_goals omega
  rw [edge b (by rwa [← e])]
  have cut : a.natAbs ∉ (q ++ t).map Int.natAbs := by
    intro m
    exact d.1 (((List.perm_middle.map Int.natAbs).mem_iff).mpr (.tail _ m))
  refine ⟨?_,by rw [edge a cut,restore],.inr ⟨q,t,_,_,rfl,rfl⟩⟩
  have left := ((List.perm_middle (a := retag a b c) (l₁ := q) (l₂ := t)).cons b).map Int.natAbs
  have right := ((List.perm_middle (a := c) (l₁ := q) (l₂ := t)).cons a).map Int.natAbs
  apply left.trans
  apply List.Perm.trans _ right.symm
  simp only [List.map_cons,changeAbs,e]
  exact List.Perm.swap _ _ _


private def tails (n : Nat) (xs : List Nat) (a : Int) :=
  world n (xs.erase a.natAbs)

private theorem tail_spec (len : xs.length = n+1) (ha : a ∈ signedPool xs) :
    u ∈ tails n xs a ↔ ((a :: u).map Int.natAbs).Perm xs := by
  have h := mem_signedPool.mp ha
  rw [tails,mem_world (by rw [List.length_erase_of_mem h,len,Nat.succ_sub_one]),List.map_cons]
  exact ⟨fun p => (p.cons _).trans (List.perm_cons_erase h).symm,
    fun p => (p.trans (List.perm_cons_erase h)).cons_inv⟩

private theorem linked (len : xs.length = n+1) (nd : xs.Nodup) (ok : 0 ∉ xs)
    (ha : a ∈ signedPool xs) (hb : b ∈ signedPool xs) (hu : u ∈ tails n xs a) :
    couple a b u ∈ tails n xs b ∧ couple b a (couple a b u) = u ∧ One u (couple a b u) := by
  have p := (tail_spec len ha).mp hu
  have nz : 0 < a.natAbs :=
    Nat.pos_of_ne_zero (fun e => ok (e ▸ (mem_signedPool.mp ha)))
  obtain ⟨q,h⟩ := relabel_ok nz (p.symm.nodup nd) (p.mem_iff.mpr (mem_signedPool.mp hb))
  exact ⟨(tail_spec len hb).mpr (q.trans p),h⟩

private theorem tail_perm (len : xs.length = n+1) (nd : xs.Nodup) (ok : 0 ∉ xs)
    (ha : a ∈ signedPool xs) (hb : b ∈ signedPool xs) :
    ((tails n xs a).map (couple a b)).Perm (tails n xs b) := by
  have dn (x : Int) : (tails n xs x).Nodup :=
    world_nodup (nd.erase _) (fun h => ok (List.mem_of_mem_erase h))
  have mn : ((tails n xs a).map (couple a b)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (dn a)
    intro v w hv hw diff eq
    have v' := (linked len nd ok ha hb hv).2.1
    rw [eq,(linked len nd ok ha hb hw).2.1] at v'
    exact diff v'.symm
  apply List.perm_iff_count.mpr
  intro w
  rw [mn.count,(dn b).count]
  have iff : w ∈ (tails n xs a).map (couple a b) ↔ w ∈ tails n xs b := by
    constructor
    · intro m
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
      exact (linked len nd ok ha hb hv).1
    · intro m
      obtain ⟨h,e,_⟩ := linked len nd ok hb ha m
      exact List.mem_map.mpr ⟨_,h,e⟩
  simp only [iff]

def fee : Nat := (2^12)^2

def moment (k d : Nat) (ws : List Word) (f : Word → Nat) :=
  mass ws (fun u => weight k d (f u)) * mass ws (fun u => back k d (f u))


private theorem near {N : Nat} {p v : Word} (h : One u v)
    (x : p ++ a :: u ∈ sample N) (y : p ++ b :: v ∈ sample N) :
    distance (p ++ a :: u) ≤ distance (p ++ b :: v) + 12 ∧
    distance (p ++ b :: v) ≤ distance (p ++ a :: u) + 12 := by
  rcases h with rfl|⟨q,t,c,d,rfl,rfl⟩
  · exact ⟨single_distance x y,single_distance y x⟩
  · exact ⟨close_distance x y,close_distance y x⟩

private theorem bound {N : Nat} (m : u ∈ sample N) :
    distance u ≤ 3*N := by
  obtain ⟨j,le,p⟩ := BurntLimit.sufficient_three N u (mem_sample.mp m)
  exact Nat.le_trans ((distance_spec m).2 j p) le

private theorem tilt_bound {N : Nat} (p : Word) (g : Nat → Nat)
    (len : xs.length = n+1) (nd : xs.Nodup) (ok : 0 ∉ xs)
    (agree : ∀ x ∈ sample N, ∀ y ∈ sample N, distance x ≤ distance y + 12 →
      distance y ≤ distance x + 12 → k * g (distance x) ≤ (k + 2^12) * g (distance y))
    (finish : ∀ a ∈ signedPool xs, ∀ v ∈ tails n xs a, p ++ a :: v ∈ sample N)
    (ha : a ∈ signedPool xs) (hb : b ∈ signedPool xs) :
    k * mass (tails n xs a) (fun u => g (distance (p ++ a :: u))) ≤
      (k + 2^12) * mass (tails n xs b) (fun v => g (distance (p ++ b :: v))) := by
  have perm := tail_perm len nd ok ha hb
  rw [← mul,← mul]
  unfold mass
  rw [← (perm.map _).sum_nat,List.map_map]
  refine mono (xs := tails n xs a) ?_
  intro u hu
  obtain ⟨hv,_,h⟩ := linked len nd ok ha hb hu
  have x := finish a ha u hu
  have y := finish b hb _ hv
  obtain ⟨xy,yx⟩ := near h x y
  exact agree _ x _ y xy yx


private theorem world_moment {N : Nat} (p : Word) (hk : 0 < k)
    (len : xs.length = n) (nd : xs.Nodup) (ok : 0 ∉ xs)
    (finish : ∀ u ∈ world n xs, p ++ u ∈ sample N) :
    (k^2)^n * moment k (3*N) (world n xs) (fun u => distance (p ++ u)) ≤
      (unit k (3*N) * (k^2+fee)^n) * (world n xs).length^2 := by
  induction n generalizing xs p with
  | zero =>
    have b := bound (finish [] (by simp [world]))
    rw [List.append_nil] at b
    simp [moment,mass,world,product b]
  | succ n ih =>
    let F (a : Int) := mass (tails n xs a)
      (fun u => weight k (3*N) (distance (p ++ a :: u)))
    let G (a : Int) := mass (tails n xs a)
      (fun u => back k (3*N) (distance (p ++ a :: u)))
    have extend (a) (ha : a ∈ signedPool xs) (v) (hv : v ∈ tails n xs a) :
        p ++ a :: v ∈ sample N := by
      apply finish
      exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
    have strong (a) (ha : a ∈ signedPool xs) :
        (k^2)^n * (F a * G a) ≤
          (unit k (3*N) * (k^2+fee)^n) * (2^n * fac n)^2 := by
      have sub : (xs.erase a.natAbs).length = n := by
        rw [List.length_erase_of_mem (mem_signedPool.mp ha),len,Nat.succ_sub_one]
      have child := ih (p ++ [a]) sub (nd.erase _) (fun h => ok (List.mem_of_mem_erase h))
        (by intro v hv; simpa using extend a ha v hv)
      rw [world_length sub] at child
      simpa only [moment,F,G,tails,List.append_assoc,List.cons_append,List.nil_append] using child
    have f (a) (ha : a ∈ signedPool xs) (b) (hb : b ∈ signedPool xs) :
        k * F a ≤ (k + 2^12) * F b := by
      apply tilt_bound p (weight k (3*N)) len nd ok _ extend ha hb
      exact fun _ x _ y xy _ => compare hk (bound x) (bound y) xy
    have g (a) (ha : a ∈ signedPool xs) (b) (hb : b ∈ signedPool xs) :
        k * G a ≤ (k + 2^12) * G b := by
      apply tilt_bound p (back k (3*N)) len nd ok _ extend ha hb
      intro x _ y _ _ yx
      exact compare hk (Nat.sub_le ..) (Nat.sub_le ..) (by omega)
    have result := merge (r := 2^12) (k := k) (signedPool xs) F G f g strong
    have eq (g : Word → Nat) : mass (world (n+1) xs) g =
        mass (signedPool xs) (fun a => mass (tails n xs a) (fun u => g (a :: u))) := by
      rw [world,branches]
      simp only [mass,List.map_map,Function.comp_def,tails]
    have size : (world (n+1) xs).length = (signedPool xs).length*(2^n * fac n) := by
      rw [world_length len,signedPool_length,len,fac,Nat.pow_succ]
      ac_rfl
    rw [moment,eq,eq,size,Nat.pow_succ (k^2),Nat.pow_succ (k^2+fee),← Nat.mul_assoc (unit k (3*N))]
    exact result

/-- A two-sided exponential moment bound for the minimum number of
burnt prefix reversals on uniformly signed permutations. -/
theorem physical_moment (n : Nat) {k : Nat} (hk : 0 < k) :
    (k^2)^n * moment k (3*n) (sample n) distance ≤
      (unit k (3*n) * (k^2+fee)^n) * (sample n).length^2 := by
  exact world_moment (xs := List.range' 1 n) (N := n) [] hk (by simp)
    (List.nodup_range' 1) (by simp [List.mem_range']; omega) (fun _ h => h)

end BurntMean.Tilts
