import rate.ClockBounds

/-!
Geometric collision tests for both clocks. A visit belongs to one
job. Input cuts name their initial piece. Target cuts name both
ends in the graph of original cuts and planned contacts. Use disjoint
names for the two sides. Empty jobs occupy no space.
-/
namespace BurntLimit.Rate

open Wiring FinalSteps Timing Clocks Incidences Assembly

variable {α β : Type} {h n i j x y k : Nat}

theorem flat_bound (xs : List α) (f : α → List β) (d : Nat)
    (bound : ∀ i ∈ xs, (f i).length ≤ d) :
    (xs.flatMap f).length ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ m => bound _ (.tail _ m))) (bound _ (.head _))

theorem subset_length [BEq α] [LawfulBEq α] {xs ys : List α} (d : xs.Nodup)
    (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at d
    have m := sub (.head _)
    have small := ih (ys := ys.erase x) d.2 (fun _ t =>
      (List.mem_erase_of_ne (by rintro rfl; exact d.1 t)).mpr (sub (.tail x t)))
    rw [List.length_erase_of_mem m] at small
    rw [List.length_cons]
    have := List.length_pos_of_mem m
    omega

structure Venue (h : Nat) where
  neighbors : Nat → List Nat
  symmetric : ∀ x y, x ∈ neighbors y → y ∈ neighbors x
  degree : ∀ x, (neighbors x).length ≤ 4
  posts : Nat → List Nat
  pair : ∀ x, (posts x).length ≤ 2
  visits : Nat → List Nat
  cover : ∀ i x, x ∈ posts i → i ∈ visits x
  incident : ∀ x, (visits x).length ≤ 4*h

def reachLength (h : Nat) := 2*h*h+2

namespace Venue

variable (g : Venue h)

def region : Nat → Nat → List Nat
  | 0, x => [x]
  | k+1, x => (x :: g.neighbors x).flatMap (region k)

theorem volume (k x : Nat) : (g.region k x).length ≤ 5^k := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [region,Nat.pow_succ,Nat.mul_comm _ 5]
    exact Nat.le_trans (flat_bound _ _ _ (fun y _ => ih y))
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (g.degree _)))

theorem center (k x : Nat) : x ∈ g.region k x := by
  induction k with
  | zero => exact .head _
  | succ k ih =>
    rw [region]
    exact List.mem_flatMap.mpr ⟨_,.head _,ih⟩

theorem append (m : y ∈ g.region k x) (near : i ∈ y :: g.neighbors y) :
    i ∈ g.region (k+1) x := by
  induction k generalizing x with
  | zero =>
    have e : y = x := List.mem_singleton.mp m
    rw [← e,region]
    exact List.mem_flatMap.mpr ⟨_,near,.head _⟩
  | succ k ih =>
    rw [region] at m ⊢
    obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨_,ma,ih m⟩

theorem reverse (m : y ∈ g.region k x) : x ∈ g.region k y := by
  induction k generalizing x with
  | zero => simpa [region,eq_comm] using m
  | succ k ih =>
    rw [region] at m
    obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp m
    apply g.append (ih m)
    rcases List.mem_cons.mp ma with rfl|u
    · exact .head _
    · exact .tail _ (g.symmetric _ _ u)

def footprint (v : Nat) := (g.posts v).flatMap (g.region (reachLength h))
def readers (x : Nat) := (g.region (reachLength h) x).flatMap g.visits

theorem reads (m : x ∈ g.footprint i) : i ∈ g.readers x := by
  obtain ⟨y,post,near⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨_,g.reverse near,g.cover i _ post⟩

theorem size (i : Nat) : (g.footprint i).length ≤ 2*5^(reachLength h) :=
  Nat.le_trans (flat_bound _ _ _ (fun _ _ => g.volume _ _))
    (Nat.mul_le_mul_right _ (g.pair _))

theorem burden (hh : 4 ≤ h) (x : Nat) : (g.readers x).length ≤ clockCapacity h :=
  Nat.le_trans (flat_bound _ _ _ (fun _ _ => g.incident _))
    (Nat.le_trans (Nat.mul_le_mul_right _ (g.volume _ _)) (capacity_bound hh).2)

end Venue

/-- The identifiers 0,…,n−1 are target visits and n,…,2n−1 are
input visits. The same convention applies to the two kinds of jobs. -/
structure Booking (n h : Nat) where
  venue : Venue h
  owner : Nat → Nat
  inside : ∀ i < 2*n, owner i < 2*n
  hands : ∀ i, ((List.range (2*n)).filter (fun j => owner j == i)).length ≤
    componentSize h * h
  target : ∀ i < n, ((List.range (2*n)).filter (fun j => owner j == i)).length ≤ 2

namespace Booking

variable (b : Booking n h)

def roster (i : Nat) := (List.range (2*n)).filter (fun j => b.owner j == i)

def job (i : Nat) : Job :=
  ⟨decide (i < n), if i < n then i else i-n, (b.roster i).flatMap b.venue.footprint, b.roster i⟩

def jobs := (List.range (2*n)).map b.job

theorem member : x ∈ b.roster i ↔ x < 2*n ∧ b.owner x = i := by
  simp [roster]

theorem covers (v : Nat) (hv : v < 2*n) :
    b.job (b.owner v) ∈ b.jobs ∧ v ∈ (b.job (b.owner v)).visits :=
  ⟨List.mem_map_of_mem (List.mem_range.mpr (b.inside _ hv)), b.member.mpr ⟨hv,rfl⟩⟩

theorem footprint (t : Nat) (v : Nat) (m : v ∈ b.roster i)
    (u : t ∈ b.venue.posts v) (near : x ∈ b.venue.region (reachLength h) t) :
    x ∈ (b.job i).footprint :=
  List.mem_flatMap.mpr ⟨v,m,List.mem_flatMap.mpr ⟨t,u,near⟩⟩

private theorem inventory : (b.jobs.flatMap Job.visits).Perm (List.range (2*n)) := by
  rw [jobs,List.flatMap_map]
  apply List.perm_iff_count.mpr
  intro x
  change (List.flatMap b.roster (List.range (2*n))).count x = _
  have byOwner (ids : List Nat) : (ids.flatMap b.roster).count x =
      ids.count (b.owner x) * (List.range (2*n)).count x := by
    induction ids with
    | nil => simp
    | cons i ids ih =>
      rw [List.flatMap_cons,List.count_append,ih,List.count_cons,Nat.add_mul,Nat.add_comm]
      apply congrArg (Nat.add _)
      by_cases eq : b.owner x = i
      · rw [if_pos (beq_iff_eq.mpr eq.symm),Nat.one_mul]
        exact List.count_filter (beq_iff_eq.mpr eq)
      · rw [if_neg (by simp [Ne.symm eq]),Nat.zero_mul]
        exact List.count_eq_zero.mpr (by rw [member]; simp [eq])
  rw [byOwner]
  by_cases lt : x < 2*n
  · have m := List.count_pos_iff.mpr (List.mem_range.mpr (b.inside _ lt))
    have sm := List.nodup_iff_count.mp (List.nodup_range (n := 2*n)) (b.owner x)
    rw [show (List.range (2*n)).count (b.owner x) = 1 by omega,Nat.one_mul]
  · rw [List.count_eq_zero.mpr (by simpa using lt : x ∉ List.range (2*n)),Nat.mul_zero]

theorem packed (hh : 4 ≤ h) : Packed b.jobs (clockCapacity h) (clockCapacity h) n := by
  refine ⟨?_,?_,_,b.inventory,List.Sublist.refl _⟩
  · intro j m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact Nat.le_trans (flat_bound (b.roster i) _ _ (fun _ _ => b.venue.size _))
      (Nat.le_trans (Nat.mul_le_mul_right _ (b.hands i)) (capacity_bound hh).1)
  · intro x
    rw [jobs,List.filter_map,List.length_map]
    refine Nat.le_trans (subset_length (List.filter_sublist.nodup List.nodup_range)
      (ys := (b.venue.readers x).map b.owner) ?_) ?_
    · intro i mi
      have m : x ∈ (b.job i).footprint := of_decide_eq_true (List.mem_filter.mp mi).2
      obtain ⟨v,mv,s⟩ := List.mem_flatMap.mp m
      exact List.mem_map.mpr ⟨v,b.venue.reads s,(b.member.mp mv).2⟩
    · rw [List.length_map]
      exact b.venue.burden hh _

def probe (follow : Nat → Bool → List Nat) (i : Nat) : Probe :=
  ⟨i,(b.roster i).flatMap (fun x => [follow x false,follow x true])⟩

def probes (follow : Nat → Bool → List Nat) :=
  (List.range n).map (b.probe follow)

theorem probed (follow : Nat → Bool → List Nat) : Probed n (b.probes follow) := by
  refine ⟨by simp [probes],?_⟩
  intro q m
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
  have lt := List.mem_range.mp mi
  refine ⟨lt,?_⟩
  rw [probe]
  exact Nat.le_trans (flat_bound _ _ 2 (fun _ _ => Nat.le_refl _))
    (Nat.mul_le_mul_right 2 (b.target i lt))

end Booking

end BurntLimit.Rate
