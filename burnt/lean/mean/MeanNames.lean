import mean.MeanGaps

/-!
# Uniform cut names

Label the cuts by time of birth. An insertion adds one fresh name
after reversing the preceding names. A setup chooses an existing name
and reverses the names strictly before it. The special name zero means
a reversal of the entire stack. For fixed setup names these maps still
generate a uniform permutation of names.
-/
namespace BurntMean.Names

abbrev Order := List Nat

def push (x j : Nat) (u : Order) : Order :=
  (u.take j).reverse ++ x :: u.drop j

def pivot (x : Nat) (u : Order) : Order :=
  (u.take (u.idxOf x)).reverse ++ u.drop (u.idxOf x)

private theorem idx_left {x : Nat} {l : Order} (absent : x ∉ l) (r : Order) :
    (l ++ x :: r).idxOf x = l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at absent
    simp [List.idxOf_cons,show (i == x) = false from beq_eq_false_iff_ne.mpr (Ne.symm absent.1), ih absent.2]

private theorem idx_none {x : Nat} {l : Order} (absent : x ∉ l) :
    l.idxOf x = l.length := by
  have := List.idxOf_le_length (l := l) (a := x)
  have := mt (List.idxOf_lt_length_iff (l := l) (a := x)).mp absent
  omega

private theorem arrive {x j : Nat} {u : Order} (fresh : x ∉ u) (hj : j ≤ u.length) :
    (push x j u).idxOf x = j := by
  have a : x ∉ (u.take j).reverse := by
    simpa using (show x ∉ u.take j from fun h => fresh (List.mem_of_mem_take h))
  rw [push,idx_left a,List.length_reverse,List.length_take,Nat.min_eq_left hj]

private theorem recover {x j : Nat} {u : Order} (hj : j ≤ u.length) :
    ((push x j u).take j).reverse ++ (push x j u).drop (j+1) = u := by
  let l := (u.take j).reverse
  let r := u.drop j
  have eq : l.length = j := by simp [l,Nat.min_eq_left hj]
  have a : (l ++ x::r).take j = l := by rw [← eq,List.take_left]
  have b : (l ++ x::r).drop (j+1) = r := by
    rw [← eq, ← List.drop_drop, List.drop_left]; rfl
  change ((l ++ x::r).take j).reverse ++ (l ++ x::r).drop (j+1) = u
  rw [a,b]
  simp [l,r]

private theorem push_inj {x j k : Nat} {u v : Order}
    (fu : x ∉ u) (fv : x ∉ v) (hj : j ≤ u.length) (hk : k ≤ v.length)
    (eq : push x j u = push x k v) : j = k ∧ u = v := by
  have e := arrive fu hj
  rw [eq,arrive fv hk] at e
  subst k
  have r := recover (x := x) hj
  rw [eq,recover hk] at r
  exact ⟨rfl,r.symm⟩

theorem push_perm (x j : Nat) (u : Order) : (push x j u).Perm (x::u) := by
  refine List.perm_middle.trans (.cons x ?_)
  have h := (List.reverse_perm (u.take j)).append_right (u.drop j)
  rwa [List.take_append_drop] at h

open Gaps

def orders (n : Nat) := draws n n

theorem order_mem {n : Nat} {u : Order} (h : u ∈ orders n) {i : Nat}
    (lo : 1 ≤ i) (hi : i ≤ n) : i ∈ u := by
  have base := pool_length h
  have pe : pool n u = [] := List.eq_nil_of_length_eq_zero (by omega)
  exact Classical.byContradiction fun ne => by
    have m : i ∈ pool n u := mem_pool.mpr ⟨⟨lo,hi⟩,ne⟩
    simp [pe] at m

private theorem fresh {n : Nat} {u : Order} (h : u ∈ orders n) : n+1 ∉ u :=
  fun he => Nat.not_succ_le_self _ ((mem_draws.mp h).2.2 _ he).2

theorem pivot_eq (x : Nat) (l r : Order) (h : x ∉ l) :
    pivot x (l ++ x :: r) = l.reverse ++ x :: r := by
  rw [pivot,idx_left h,List.take_left,List.drop_left]

theorem pivot_twice (x : Nat) {u : Order} (nd : u.Nodup) :
    pivot x (pivot x u) = u := by
  by_cases e : x ∈ u
  · obtain ⟨l,r,rfl⟩ := List.append_of_mem e
    have no : x ∉ l := fun m => (List.nodup_append.mp nd).2.2 _ m _ (.head _) rfl
    rw [pivot_eq x l r no,pivot_eq x l.reverse r (by simpa using no),List.reverse_reverse]
  · have none : x ∉ u.reverse := by simpa using e
    have eq {v : Order} (no : x ∉ v) : pivot x v = v.reverse := by simp [pivot,idx_none no]
    rw [eq e,eq none,List.reverse_reverse]

theorem pivot_perm (x : Nat) (u : Order) : (pivot x u).Perm u := by
  have p := (List.reverse_perm (u.take (u.idxOf x))).append_right (u.drop (u.idxOf x))
  rwa [List.take_append_drop] at p

theorem pivot_mem (x : Nat) {u : Order} {n : Nat} (h : u ∈ orders n) :
    pivot x u ∈ orders n := by
  obtain ⟨len,nd,b⟩ := mem_draws.mp h
  have p := pivot_perm x u
  exact mem_draws.mpr ⟨p.length_eq.trans len,p.symm.nodup nd,fun i hi => b i (p.subset hi)⟩

theorem uniform_pivot (n x : Nat) : ((orders n).map (pivot x)).Perm (orders n) := by
  have nd : ((orders n).map (pivot x)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (draws_nodup n n)
    intro u v hu hv ne e
    have h := congrArg (pivot x) e
    rw [pivot_twice _ (mem_draws.mp hu).2.1,pivot_twice _ (mem_draws.mp hv).2.1] at h
    exact ne h
  apply List.perm_iff_count.mpr
  intro u
  have iff : u ∈ (orders n).map (pivot x) ↔ u ∈ orders n := by
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact pivot_mem _ hv
    · intro h
      exact List.mem_map.mpr ⟨_,pivot_mem x h,pivot_twice _ (mem_draws.mp h).2.1⟩
  rw [nd.count,(show (orders n).Nodup from draws_nodup n n).count]
  simp [iff]

def adds (n : Nat) (u : Order) :=
  (List.range (n+1)).map fun j => push (n+1) j u

theorem mem_adds {n : Nat} {u w : Order} (h : u ∈ orders n)
    (m : w ∈ adds n u) : w ∈ orders (n+1) := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  have p := push_perm (n+1) j u
  obtain ⟨ln,nd,b⟩ := mem_draws.mp h
  refine mem_draws.mpr ⟨p.length_eq.trans (by simp [ln]),
    p.symm.nodup (List.nodup_cons.mpr ⟨fresh h,nd⟩),?_⟩
  intro i hi
  rcases List.mem_cons.mp (p.subset hi) with e|e
  · omega
  · have := b _ e; omega

theorem uniform_add (n : Nat) : ((orders n).flatMap (adds n)).Perm (orders (n+1)) := by
  have nd : ((orders n).flatMap (adds n)).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro u hu
      have len := (mem_draws.mp hu).1
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro j k hj hk ne e
      rw [List.mem_range] at hj hk
      exact ne (push_inj (fresh hu) (fresh hu) (by omega) (by omega) e).1
    · apply List.Pairwise.imp_of_mem _ (draws_nodup n n)
      intro u v hu hv ne a ha b hb e
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at hj hk
      have := (mem_draws.mp hu).1
      have := (mem_draws.mp hv).1
      exact ne (push_inj (fresh hu) (fresh hv) (by omega) (by omega) e).2
  apply List.perm_iff_count.mpr
  intro w
  have iff : w ∈ (orders n).flatMap (adds n) ↔ w ∈ orders (n+1) := by
    constructor
    · intro h
      obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp h
      exact mem_adds hu m
    · intro h
      obtain ⟨l,r,rfl⟩ := List.append_of_mem (order_mem h (by omega) (Nat.le_refl _))
      obtain ⟨len,nd,b⟩ := mem_draws.mp h
      simp only [List.length_append,List.length_cons] at len
      have tail := List.nodup_cons.mp (List.perm_middle.nodup nd)
      have pm := (List.reverse_perm l).append_right r
      have h0 : l.reverse ++ r ∈ orders n := by
        refine mem_draws.mpr ⟨by simp; omega,pm.symm.nodup tail.2,?_⟩
        intro i hi
        have m := pm.subset hi
        have le := b i (List.perm_middle.symm.subset (.tail _ m))
        have ne : i ≠ n+1 := fun e => tail.1 (e ▸ m)
        omega
      exact List.mem_flatMap.mpr ⟨_,h0,List.mem_map.mpr ⟨l.reverse.length,
        List.mem_range.mpr (by simp; omega), by
          dsimp only [push]
          rw [List.take_left,List.drop_left,List.reverse_reverse]⟩⟩
  rw [nd.count,(show (orders (n+1)).Nodup from draws_nodup _ _).count]
  simp [iff]

end BurntMean.Names
