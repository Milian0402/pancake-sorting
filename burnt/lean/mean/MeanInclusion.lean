import mean.MeanNamed
import mean.MeanMarginal

/-!
# Inclusion of the named histories in the full reverse experiment

The initial insertions form a subset of the possible seeds. At each
further insertion all choices are used, and at each setup only distinct
positions in the list of children are used. Passing to arbitrary
nonnegative tests retains the multiplicity of every paid history.
-/
namespace BurntMean.Named
open Names Families

variable {t s : Nat} {z : State} {zs : List State}

private theorem enumerate (xs : List Stack) {n : Nat} (e : xs.length = n) :
    (List.range n).map (fun i => (xs[i]?).getD []) = xs := by
  apply List.ext_getElem (by simp [e])
  intro i _ hi
  rw [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hi]
  rfl

theorem births_map (h : Valid t z) : (births t z).map State.word = choices z.word := by
  rw [births,List.map_map]
  exact enumerate _ ((choices_length _).trans h.len)

theorem setup_sub (h : Valid t z) (le : s ≤ t) (a l : Nat) (g : Trace → Nat) :
    mass (setups a s l z) (fun w => g (trace w)) ≤
    mass (children z.word) (fun y => g (y,z.price + charge a s l y)) := by
  have mem : pivots s ⊆ z.order := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hx
    simp only [Nat.one_mul]
    exact order_mem h.names (by omega) (by omega)
  have nd : ((pivots s).map z.order.idxOf).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show (pivots s).Nodup from List.nodup_range' _)
    intro x y hx hy ne e
    exact ne (index_injective (Gaps.mem_draws.mp h.names).2.1 (mem hx) (mem hy) e)
  have sub : (pivots s).map z.order.idxOf ⊆ List.range t := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have lt := List.idxOf_lt_length_iff.mpr (mem hx)
    have size := (Gaps.mem_draws.mp h.names).1
    exact List.mem_range.mpr (by omega)
  let f := fun y => g (y,z.price + charge a s l y)
  have m := mass_subset nd sub (fun i => f (((children z.word)[i]?).getD []))
  rw [mass_map,← mass_map (List.range t) (fun i => ((children z.word)[i]?).getD []) f,
    enumerate _ ((children_length _).trans h.len)] at m
  rw [setups,mass_map]
  exact m


theorem births_mass (h : Valid t z) (g : Trace → Nat) :
    mass (births t z) (fun w => g (trace w)) =
    mass (choices z.word) (fun y => g (y,z.price)) := by
  rw [← births_map h,mass_map,births,mass_map,mass_map]
  rfl

private theorem seed_le (k : Nat) (g : Trace → Nat) :
    mass (iterate 1 [start] k) (fun w => g (trace w)) ≤
    mass (productive 1 k) (fun x => g (x,0)) := by
  induction k generalizing g with
  | zero =>
    have sub : [start.word] ⊆ sample 1 := by simpa using valid_start.stack
    exact mass_subset (by simp) sub (fun x => g (x,0))
  | succ k ih =>
    rw [iterate,productive,mass_flat,mass_flat]
    refine Nat.le_trans ?_ (ih (fun t => mass (choices t.1) (fun y => g (y,t.2))))
    apply mass_le
    intro z hz
    have h := valid_iterate (s := 1) (zs := [start]) (by simpa using valid_start) k z hz
    exact Nat.le_of_eq (births_mass h g)

private theorem iterate_block (h : ∀ w ∈ zs, Valid s w) (l k : Nat)
    (f : Nat → Stack → Nat) :
    mass (iterate s zs l) (fun w => mass (block k w.word) (f w.price)) =
    mass zs (fun w => mass (block (l+k) w.word) (f w.price)) := by
  induction l generalizing k with
  | zero => rw [Nat.zero_add,iterate]
  | succ l ih =>
    rw [iterate,mass_flat,Nat.succ_add,← Nat.add_succ,← ih]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    rw [block,mass_flat]
    exact births_mass (valid_iterate h l z hz) (fun t => mass (block k t.1) (f t.2))


/-- Any nonnegative test on the output stack and accumulated charge
has at most as much mass under the named trajectories. -/
theorem inclusion (hs : 2 ≤ s) (a l j : Nat) (g : Trace → Nat) :
    mass ((output a s l j).map trace) g ≤ mass (history a s l j) g := by
  induction j generalizing g with
  | zero =>
    rw [output,history,mass_map,mass_map]
    have sub := productive_subset 1 (s-1)
    rw [show 1+(s-1) = s by omega] at sub
    exact Nat.le_trans (seed_le _ _) (mass_subset (productive_nodup _ _) sub _)
  | succ j ih =>
    let t := s+j*l
    let f := fun p y => g (y,p + charge a t l y)
    have valid := valid_output (s := s) (by omega) a l j
    have eq := iterate_block valid l 0 f
    rw [Nat.add_zero] at eq
    rw [output,mass_map,mass_flat,history,update,mass_flat]
    specialize ih (fun u => mass (block l u.1) (f u.2))
    rw [mass_map] at ih
    refine Nat.le_trans ?_ (Nat.le_trans ih ?_)
    · refine Nat.le_trans ?_ (Nat.le_of_eq eq)
      apply mass_le
      intro z hz
      exact setup_sub (valid_iterate valid l z hz) (Nat.le_add_right t l) a l g
    · apply mass_le
      intro u _
      rw [mass_map]
      exact Nat.le_refl _

end BurntMean.Named

