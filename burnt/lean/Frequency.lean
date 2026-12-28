import DenseBatches
import Sparse
import Scarcity

/-!
Density versus scarcity for signed batches. Compare bad rank orders
directly with j! using integers. The result holds for arbitrary choices
of signs and compatible physical realizations, made separately at each
ordering. Fix the remaining rows and the pieces they use for this count.
-/
namespace BurntLimit.Boxes
open Completions Centers.Projection Batching Tiles

variable {j k u B κ τ c E n a : Nat} {pool : List Nat} {slot : Nat → Tuple}
  {bin : Nat → Nat} {bins : Bins} {states : List (List Nat)}

theorem scarce (hc : 0 < c) (he : 2 ≤ E) (large : κ^k ≤ n) (kn : 0 < κ)
    (room : n ≤ c*(j-u*k)) (enough : n ≤ c*u) (width : B*κ ≤ 2*n)
    (nd : states.Nodup) (orders : ∀ s ∈ states, s.Perm (List.range j))
    (distinct : pool.Nodup) (d : (ranks k slot pool).Nodup)
    (range : ranks k slot pool ⊆ List.range j)
    (fit : ∀ i < j, bin i < κ ∧ i ∈ bins (bin i))
    (cap : ∀ i < κ, (bins i).length ≤ B)
    (many : u + (2*κ)^k*τ ≤ pool.length) (total : pool.length ≤ n)
    (fail : ∀ s ∈ states, sparseD c E k * (active κ k τ pool slot bin s).length < κ^k) :
    states.length * E^n ≤ fac j := by
  let D := sparseD c E k
  let S := (κ^k-1)/D
  have pos := sparseD_pos hc he k
  have pk : 0 < κ^k := Nat.pow_pos kn
  have sparse : S*D < κ^k := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  have size (s) (m : s ∈ states) : (active κ k τ pool slot bin s).length ≤ S := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    have := fail s m
    omega
  have bound := sparse_count nd orders distinct d range fit cap many size
  have small := sparse_cost hc he (Nat.le_refl D) large sparse width room enough
  have length : u*k ≤ j := by
    have := Tiles.Branches.length_le d range
    rw [ranks_length,List.length_range] at this
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) this
  calc
    _ ≤ 2^n * (2^(κ^k) * ((S*B^k)^u * fac (j-u*k))) * E^n :=
      Nat.mul_le_mul_right _ (Nat.le_trans bound
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) total)))
    _ = ((2^n * 2^(κ^k)) * (S*B^k)^u * E^n) * fac (j-u*k) := by ac_rfl
    _ ≤ ((j-u*k)^k)^u * fac (j-u*k) := Nat.mul_le_mul_right _ small
    _ = (j-u*k)^(u*k) * fac (j-u*k) := by rw [← Nat.pow_mul,Nat.mul_comm k u]
    _ ≤ fac j := factorial_ratio length
/-- Every realization of this order admits many distinct choices of rows.
No restriction is placed on the intervening fragments or the orientations. -/
def Rich (n c E k a : Nat) (pool : List Nat) (rank : Nat → Tuple) : Prop :=
  ∀ (π : Word) (out : Int → Int) (w : Nat → Word) (d : Data)
    (pieces : List Word) (src : Word), Visible pieces src →
    ∀ face : Nat → Direction, (∀ x ∈ pool, Ready k π out w d pieces rank (face x) x) →
    let N := (k+1)*3^(2*k)
    ∃ bs : List (List Nat), bs.Nodup ∧ n^a ≤ E^(degreeBatches c k a)*bs.length ∧
      ∀ ys ∈ bs, ys.length = a ∧ ys.Nodup ∧ ys ⊆ pool ∧
      ∃ (dst : Word) (t : Nat) (damage extra : Ledger.Edges),
        Path src dst ((ys.map w).flatten.length + t) ∧ t ≤ 4*N ∧ damage.length ≤ 8*N ∧
        (bonds dst ++ (ys.map w).flatMap (openings out) ++ damage).Perm
          (bonds src ++ (ys.map w).flatMap (internal out) ++ extra)

def SuppliedRows (n c E k a : Nat) (pool : List Nat) (rank : Nat → Tuple) : Prop :=
  ∀ (π : Word) (out : Int → Int) (w : Nat → Word) (d : Data)
    (pieces : List Word) (src : Word), Visible pieces src →
    ∀ face : Nat → Direction, (∀ x ∈ pool, Ready k π out w d pieces rank (face x) x) →
    let N := (k+1)*3^(2*k)
    ∃ bs : List (List Nat), bs.Nodup ∧ n^a ≤ E^(degreeBatches c k a)*bs.length ∧
      ∀ ys ∈ bs, ys.length = a ∧ ys.Nodup ∧ ys ⊆ pool ∧
      ∃ q, q ≤ 2*N ∧ Packet k out w src ys q

theorem SuppliedRows.rich {rank : Nat → Tuple} (p : SuppliedRows n c E k a pool rank) :
    Rich n c E k a pool rank := by
  intro π out w d pieces src vis face ready
  obtain ⟨bs,distinct,num,ok⟩ := p π out w d pieces src vis face ready
  refine ⟨bs,distinct,num,?_⟩
  intro ys my
  obtain ⟨size,nd,sub,q,hp,packet⟩ := ok ys my
  obtain ⟨us,seen,program⟩ := packet.program
  obtain ⟨dst,t,damage,extra,path,cost,lost,balance⟩ := program.execute seen
  exact ⟨size,nd,sub,dst,t,damage,extra,path,by omega,by omega,balance⟩

theorem supply_of_many (hc : 0 < c) (he : 2 ≤ E) (hk : 0 < k) (ha : 0 < a)
    (big : sparseN c E k a ≤ n) (distinct : pool.Nodup) {s : List Nat}
    (many : let K := sparseK c E k a
            K^k ≤ sparseD c E k * (active K k (sparseT c K k n) pool slot (rankBin n K) s).length) :
    SuppliedRows n c E k a pool (readRank slot s) := by
  intro π out w d pieces src vis face ready
  let K := sparseK c E k a
  obtain ⟨pt,_,cost⟩ := sparseT_count hc he big
  obtain ⟨bs,nb,size,acts⟩ := choose_packets hk ha pt out w d pieces src vis (readRank slot s)
    face (rankBin n K) (bin_ordered n K) pool distinct ready (sparseD_pos hc he _)
    (sparseK_pos hc he _ _) (sparseK_threshold hc he _ _) many
  exact ⟨bs,nb,by rw [size]; exact cost,acts⟩

theorem rich_of_many (hc : 0 < c) (he : 2 ≤ E) (hk : 0 < k) (ha : 0 < a)
    (big : sparseN c E k a ≤ n) (distinct : pool.Nodup) {s : List Nat}
    (many : let K := sparseK c E k a
            K^k ≤ sparseD c E k * (active K k (sparseT c K k n) pool slot (rankBin n K) s).length) :
    Rich n c E k a pool (readRank slot s) :=
  (supply_of_many hc he hk ha big distinct many).rich

/-- For a fixed set of remaining rows, at most j!/E^n rank orders
fail the simultaneous conclusion for all orientations. -/
theorem supply_frequency (hc : 0 < c) (he : 2 ≤ E) (hk : 0 < k) (ha : 0 < a)
    (big : sparseN c E k a ≤ n) (size : j ≤ n)
    (distinct : pool.Nodup) (d : (ranks k slot pool).Nodup)
    (range : ranks k slot pool ⊆ List.range j)
    (many : 2*(n/c+1) ≤ pool.length)
    (nd : states.Nodup) (orders : ∀ s ∈ states, s.Perm (List.range j))
    (bad : ∀ s ∈ states, ¬SuppliedRows n c E k a pool (readRank slot s)) :
    states.length * E^n ≤ fac j := by
  let u := n/c+1
  let K := sparseK c E k a
  let T := sparseT c K k n
  have large : K^k ≤ n := (Nat.max_le.mp big).1
  have fits : K ≤ n := (Nat.max_le.mp (Nat.max_le.mp big).2).1
  have len := Tiles.Branches.length_le d range
  rw [ranks_length,List.length_range] at len
  have total := Nat.le_trans (Nat.le_mul_of_pos_right _ hk) (Nat.le_trans len size)
  have room : u ≤ j-u*k := by
    have length : (u+u)*k ≤ j :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by unfold u; omega)) len
    rw [Nat.add_mul] at length
    have := Nat.le_mul_of_pos_right u hk
    omega
  have enough : n ≤ c*u := Nat.le_of_lt (Nat.lt_mul_div_succ n hc)
  have pc := sparseK_pos hc he k a
  have h : (2*K)^k*T ≤ n/c := (sparseT_count hc he big).2.1
  apply scarce (τ := T) hc he large pc
    (Nat.le_trans enough (Nat.mul_le_mul_left c room)) enough (bin_width fits)
    nd orders distinct d range (bin_fit pc size) (fun i _ => bin_cap _ _ i)
    (by unfold u; omega) total
  intro s ms
  exact Nat.lt_of_not_ge (fun ge => bad s ms (supply_of_many hc he hk ha big distinct ge))

theorem frequency (hc : 0 < c) (he : 2 ≤ E) (hk : 0 < k) (ha : 0 < a)
    (big : sparseN c E k a ≤ n) (size : j ≤ n)
    (distinct : pool.Nodup) (d : (ranks k slot pool).Nodup)
    (range : ranks k slot pool ⊆ List.range j)
    (many : 2*(n/c+1) ≤ pool.length)
    (nd : states.Nodup) (orders : ∀ s ∈ states, s.Perm (List.range j))
    (bad : ∀ s ∈ states, ¬Rich n c E k a pool (readRank slot s)) :
    states.length * E^n ≤ fac j :=
  supply_frequency hc he hk ha big size distinct d range many nd orders fun s m h => bad s m h.rich

/-- The state consists of the completed subset, the negative pieces
and the ranks of the current pieces. Subsets are listed in index order. -/
structure Snapshot where
  done : List Nat
  neg : List Nat
  order : List Nat

structure Stage (n j k : Nat) where
  pool : List Nat → List Nat
  slot : List Nat → Nat → Tuple

def Stage.ValidAt (f : Stage n j k) (c : Nat) (s : Snapshot) :=
  s.done.Sublist (List.range n) ∧ s.neg.Sublist (List.range j) ∧
  s.order.Perm (List.range j) ∧
  (f.pool s.done).Nodup ∧ (ranks k (f.slot s.done) (f.pool s.done)).Nodup ∧
  ranks k (f.slot s.done) (f.pool s.done) ⊆ List.range j ∧
  2*(n/c+1) ≤ (f.pool s.done).length

def Stage.Productive (f : Stage n j k) (c E a : Nat) (s : Snapshot) :=
  Rich n c (2*E) k a (f.pool s.done) (readRank (f.slot s.done) s.order)

def Stage.Supplied (f : Stage n j k) (c E a : Nat) (s : Snapshot) :=
  SuppliedRows n c (2*E) k a (f.pool s.done) (readRank (f.slot s.done) s.order)

def ordersCount (j : Nat) := 2^j * fac j

open scoped Classical

/-- Absorb the choice of processed subset in the base of the
exponential. The estimate is relative to all signed orders, even
though the exceptional family can use many different subsets. -/
theorem signed_supply (f : Stage n j k) (hc : 0 < c) (he : 1 ≤ E) (hk : 0 < k)
    (ha : 0 < a) (big : sparseN c (2*E) k a ≤ n) (size : j ≤ n)
    (ss : List Snapshot) (nd : ss.Nodup) (valid : ∀ s ∈ ss, f.ValidAt c s)
    (bad : ∀ s ∈ ss, ¬f.Supplied c E a s) :
    ss.length * E^n ≤ ordersCount j := by
  let L := fac j / (2*E)^n
  have pos : 0 < (2*E)^n := Nat.pow_pos (by omega)
  have bound : ss.length ≤ (choices (List.range n)).length *
      ((choices (List.range j)).length * L) := by
    apply count_cases (fun done s => s.done = done)
      (fun s m => ⟨_,mem_choices.mpr (valid s m).1,rfl⟩)
    intro done _ ts sub same
    apply count_cases (fun neg s => s.neg = neg)
      (fun s m => ⟨_,mem_choices.mpr (valid s (sub.subset m)).2.1,rfl⟩)
    intro neg _ zs sub' signs
    by_cases empty : zs = []
    · simp [empty]
    obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ empty
    have all := sub'.trans sub
    have same' (s) (m : s ∈ zs) : s.done = x.done := (same _ (sub'.subset m)).trans
      (same _ (sub'.subset mx)).symm
    have distinct : (zs.map Snapshot.order).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (all.nodup nd)
      intro a b ma mb ne eq
      have h := (same' a ma).trans (same' b mb).symm
      have l := (signs a ma).trans (signs b mb).symm
      cases a; cases b
      exact ne (by simp_all only)
    have ord (p) (m : p ∈ zs.map Snapshot.order) : p.Perm (List.range j) := by
      obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
      exact (valid _ (all.subset ms)).2.2.1
    obtain ⟨_,_,_,d,slots,range,many⟩ := valid x (all.subset mx)
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [← List.length_map (f := Snapshot.order)]
    apply supply_frequency hc (by omega) hk ha big size d slots range many distinct ord
    intro p m
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
    rw [← same' s ms]
    exact bad _ (all.subset ms)
  rw [choices_length,choices_length,List.length_range,List.length_range] at bound
  calc
    _ ≤ 2^n * (2^j * L) * E^n := Nat.mul_le_mul_right _ bound
    _ = 2^j * (L * (2*E)^n) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ ordersCount j := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem signed_frequency (f : Stage n j k) (hc : 0 < c) (he : 1 ≤ E) (hk : 0 < k)
    (ha : 0 < a) (big : sparseN c (2*E) k a ≤ n) (size : j ≤ n)
    (ss : List Snapshot) (nd : ss.Nodup) (valid : ∀ s ∈ ss, f.ValidAt c s)
    (bad : ∀ s ∈ ss, ¬f.Productive c E a s) :
    ss.length * E^n ≤ ordersCount j :=
  signed_supply f hc he hk ha big size ss nd valid fun s m h => bad s m (SuppliedRows.rich h)

/-- In a family of density at least E^(-n), at least half the states
give the batch count, with reciprocal scale 4E. -/
theorem many_supplied (f : Stage n j k) (hc : 0 < c) (he : 1 ≤ E) (hk : 0 < k)
    (ha : 0 < a) (hn : 0 < n) (big : sparseN c (2*(2*E)) k a ≤ n) (size : j ≤ n)
    (ss : List Snapshot) (nd : ss.Nodup) (valid : ∀ s ∈ ss, f.ValidAt c s)
    (large : ordersCount j ≤ ss.length * E^n) :
    ∃ ys : List Snapshot, ys.Sublist ss ∧ ss.length ≤ 2*ys.length ∧
      ∀ s ∈ ys, f.Supplied c (2*E) a s := by
  let test := fun s => decide (f.Supplied c (2*E) a s)
  let rest := fun s => !test s
  have bad : (ss.filter rest).length * (2*E)^n ≤ ordersCount j := by
    refine signed_supply f hc (by omega) hk ha big size _ (nd.filter rest)
      (fun s m => valid s (List.mem_filter.mp m).1) ?_
    intro s m
    simpa [rest,test] using (List.mem_filter.mp m).2
  have t : 2 ≤ 2^n :=
    Nat.le_trans (Nat.le_of_eq (Nat.pow_one 2).symm)
      (Nat.pow_le_pow_right (by decide) hn)
  have small : (ss.filter rest).length * 2 ≤ ss.length := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < E^n from Nat.pow_pos he)
    rw [Nat.mul_assoc]
    rw [Nat.mul_pow] at bad
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t)) (Nat.le_trans bad large)
  have part (ts : List Snapshot) :
      (ts.filter test).length + (ts.filter rest).length = ts.length := by
    induction ts with
    | nil => rfl
    | cons s ts ih =>
      rw [List.filter_cons,List.filter_cons]
      have h : rest s = !test s := rfl
      cases ht : test s <;> simp [h,ht] <;> omega
  have := part ss
  exact ⟨_,List.filter_sublist (p := test),by omega,
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2⟩

theorem many_productive (f : Stage n j k) (hc : 0 < c) (he : 1 ≤ E) (hk : 0 < k)
    (ha : 0 < a) (hn : 0 < n) (big : sparseN c (2*(2*E)) k a ≤ n) (size : j ≤ n)
    (ss : List Snapshot) (nd : ss.Nodup) (valid : ∀ s ∈ ss, f.ValidAt c s)
    (large : ordersCount j ≤ ss.length * E^n) :
    ∃ ys : List Snapshot, ys.Sublist ss ∧ ss.length ≤ 2*ys.length ∧
      ∀ s ∈ ys, f.Productive c (2*E) a s := by
  obtain ⟨ys,sub,large,ok⟩ := many_supplied f hc he hk ha hn big size ss nd valid large
  exact ⟨ys,sub,large,fun s m => SuppliedRows.rich (ok s m)⟩

end BurntLimit.Boxes
