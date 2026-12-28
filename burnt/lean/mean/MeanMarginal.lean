import mean.MeanNames

/-!
# Uniform positions of a fixed list of cut names

Relabeling names by their positions in any fixed order preserves
the uniform distribution on orders. It follows that a test of the
positions of k named cuts has the same mass for every choice of k
distinct names. Sum over the names to compute this mass exactly.
-/

namespace BurntMean.Names

open Gaps

def positions (u : Order) (xs : List Nat) : List Nat :=
  xs.map (fun i => u.idxOf i + 1)

variable {m k d : Nat} {xs ys : List Nat} {u v : Order}

theorem index_of_entry (nd : u.Nodup) {i : Nat} (hi : i < u.length) :
    u.idxOf u[i] = i := by
  induction u generalizing i with
  | nil => simp at hi
  | cons a u ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => rw [List.getElem_cons_zero,List.idxOf_cons_self]
    | succ i =>
      have atI : i < u.length := by simpa using hi
      have ne : a ≠ u[i] := fun e => absent (e.symm ▸ List.getElem_mem atI)
      rw [List.getElem_cons_succ,List.idxOf_cons,beq_eq_false_iff_ne.mpr ne]
      exact congrArg (·+1) (ih tail atI)

theorem index_injective (nd : u.Nodup) {i j : Nat} (hi : i ∈ u) (hj : j ∈ u)
    (eq : u.idxOf i = u.idxOf j) : i = j := by
  obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp hi
  obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.mp hj
  rw [index_of_entry nd hp,index_of_entry nd hq] at eq
  subst q
  rfl

private theorem contained (h : xs ∈ draws m k) (hu : u ∈ orders m) : xs ⊆ u := by
  intro x hx
  obtain ⟨lo,hi⟩ := (mem_draws.mp h).2.2 x hx
  exact order_mem hu lo hi

theorem positions_mem (hu : u ∈ orders m) (h : xs ∈ draws m k) :
    positions u xs ∈ draws m k := by
  have on := contained h hu
  obtain ⟨len,nd,_⟩ := mem_draws.mp h
  obtain ⟨size,du,_⟩ := mem_draws.mp hu
  refine mem_draws.mpr ⟨by simp [positions,len],?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj ne e
    exact ne (index_injective du (on hi) (on hj) (Nat.succ.inj e))
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have := List.idxOf_lt_length_iff.mpr (on hx)
    omega

theorem positions_injective (hu : u ∈ orders m) (hx : xs ∈ draws m k)
    (hy : ys ∈ draws m k) (eq : positions u xs = positions u ys) : xs = ys := by
  apply List.ext_getElem ((mem_draws.mp hx).1.trans (mem_draws.mp hy).1.symm)
  intro i ix iy
  have e : (positions u xs)[i]'(by simpa [positions] using ix) =
      (positions u ys)[i]'(by simpa [positions] using iy) := by simp [eq]
  simp only [positions,List.getElem_map] at e
  exact index_injective (mem_draws.mp hu).2.1
    (contained hx hu (List.getElem_mem ix)) (contained hy hu (List.getElem_mem iy))
    (Nat.succ.inj e)

private theorem full {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : xs ⊆ ys) (size : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero size.symm]
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have mem := sub (.head _)
    have rest : xs ⊆ ys.erase x := by
      intro y my
      have ne : y ≠ x := fun e => absent (e ▸ my)
      exact (List.mem_erase_of_ne ne).mpr (sub (.tail _ my))
    have len : xs.length = (ys.erase x).length := by
      rw [List.length_erase_of_mem mem,← size,List.length_cons,Nat.succ_sub_one]
    exact ((ih tail rest len).cons x).trans (List.perm_cons_erase mem).symm

theorem positions_perm (hu : u ∈ orders m) (k : Nat) :
    ((draws m k).map (positions u)).Perm (draws m k) := by
  refine full ?_ ?_ (List.length_map (f := positions u))
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (draws_nodup m k)
    intro xs ys hx hy ne e
    exact ne (positions_injective hu hx hy e)
  · intro ys hy
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hy
    exact positions_mem hu hx


/-- Changing the naming convention of the order and the tracked names
together leaves all observed positions unchanged. -/
theorem rename_positions (hu : u ∈ orders m) (hv : v ∈ orders m)
    (hx : xs ∈ draws m k) :
    positions (positions v u) (positions v xs) = positions u xs := by
  unfold positions
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (contained hx hu hi)
  have nd := (mem_draws.mp (positions_mem hv hu)).2.1
  have lt : j < (positions v u).length := by simpa [positions]
  have idx := index_of_entry nd lt
  simp only [positions,List.getElem_map] at idx
  simp only [Function.comp_apply,idx,index_of_entry (mem_draws.mp hu).2.1 hj]

/-- Any ordered injection of k names extends to a permutation of the m names. -/
theorem complete (hx : xs ∈ draws m k) : ∃ v ∈ orders m, positions v xs = List.range' 1 k := by
  obtain ⟨len,nd,bounds⟩ := mem_draws.mp hx
  have card : k ≤ m := by
    have sub : xs ⊆ List.range' 1 m := by
      intro x hx
      have := bounds x hx
      exact List.mem_range'_1.mpr (by omega)
    have count := mass_subset nd sub (fun _ => 1)
    simpa [mass_const,len] using count
  let v := xs ++ pool m xs
  have valid : v ∈ orders m := by
    refine mem_draws.mpr ⟨?_,List.nodup_append.mpr ⟨nd,pool_nodup _ _,?_⟩,?_⟩
    · rw [show v = xs ++ pool m xs from rfl, List.length_append, len, pool_length hx]
      omega
    · intro x mx y my eq
      exact (mem_pool.mp my).2 (eq ▸ mx)
    · intro x mx
      rcases List.mem_append.mp mx with h|h
      · exact bounds x h
      · exact (mem_pool.mp h).1
  refine ⟨v,valid,?_⟩
  apply List.ext_getElem (by simp [positions,len])
  intro i hi hj
  have old : i < xs.length := by simpa [positions] using hi
  have lt : i < v.length := by simp [v]; omega
  have idx := index_of_entry (mem_draws.mp valid).2.1 lt
  have same : v[i] = xs[i] := List.getElem_append_left old
  rw [same] at idx
  simp only [positions,List.getElem_map,List.getElem_range',idx,Nat.one_mul,Nat.add_comm]


private theorem mass_eq {α : Type} {us : List α} {f g : α → Nat}
    (h : ∀ u ∈ us, f u = g u) : mass us f = mass us g := by
  unfold mass
  rw [List.map_congr_left h]

private theorem commute {α β : Type} (us : List α) (vs : List β) (f : α → β → Nat) :
    mass us (fun u => mass vs (f u)) = mass vs (fun v => mass us (fun u => f u v)) := by
  induction us with
  | nil =>
    simp only [mass_nil,mass_const,Nat.mul_zero]
  | cons u us ih =>
    rw [mass_cons,ih]
    have add (vs : List β) :
        mass vs (f u) + mass vs (fun v => mass us (fun a => f a v)) =
        mass vs (fun v => mass (u :: us) (fun a => f a v)) := by
      induction vs with
      | nil => rfl
      | cons v vs tail =>
        simp only [mass_cons] at tail ⊢
        omega
    exact add _

theorem mapped_mass (hu : u ∈ orders m) (k : Nat) (f : Order → Nat) :
    mass (draws m k) (fun xs => f (positions u xs)) = mass (draws m k) f := by
  have h := mass_perm (positions_perm hu k) f
  simpa only [mass,List.map_map,Function.comp_def] using h

private theorem fixed_names (hx : xs ∈ draws m k) (f : Order → Nat) :
    mass (orders m) (fun u => f (positions u xs)) =
    mass (orders m) (fun u => f (positions u (List.range' 1 k))) := by
  obtain ⟨v,hv,eq⟩ := complete hx
  rw [← eq, orders, ← mapped_mass hv m (fun w => f (positions w (positions v xs)))]
  apply mass_eq
  intro u hu
  rw [rename_positions hu hv hx]

/-- For fixed distinct names, the ordered vector of their positions
in a uniform order is a uniform ordered sample without replacement. -/
theorem marginal (hx : xs ∈ draws m k) (f : Order → Nat) :
    (draws m k).length * mass (orders m) (fun u => f (positions u xs)) =
      (orders m).length * mass (draws m k) f := by
  calc
    _ = mass (draws m k) (fun _ => mass (orders m) (fun u => f (positions u xs))) :=
      (mass_const _ _).symm
    _ = mass (draws m k) (fun ys => mass (orders m) (fun u => f (positions u ys))) :=
      mass_eq (fun _ hy => (fixed_names hx f).trans (fixed_names hy f).symm)
    _ = mass (orders m) (fun u => mass (draws m k) (fun ys => f (positions u ys))) :=
      commute _ _ (fun ys u => f (positions u ys))
    _ = mass (orders m) (fun _ => mass (draws m k) f) :=
      mass_eq (fun _ hu => mapped_mass hu k f)
    _ = _ := mass_const _ _

/-- Transfer the exponential moment from the sequential draw to the
actual positions of any fixed ordered injection of names. -/
theorem ineligible_moment (hx : xs ∈ draws m k) (room : 4096*k^2*d ≤ m) :
    m * mass (orders m) (fun u => 2^(2*ineligible m d (positions u xs))) ≤
      (m + 4096*k^2*d) * (orders m).length := by
  apply Nat.le_of_mul_le_mul_left _ (List.length_pos_of_mem hx)
  rw [Nat.mul_left_comm (draws m k).length m, marginal hx (fun ys => 2^(2*ineligible m d ys))]
  rw [Nat.mul_left_comm m]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Gaps.ineligible_moment room))
  exact Nat.le_of_eq (by ac_rfl)

end BurntMean.Names

