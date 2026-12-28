import Runs

/-!
Preserving the number of signed orders over many batches.

Use the integer potential (n + w mod n) 2^(w / n) in the exponent
of the reciprocal density. It is linear between multiples of n, with
a doubling slope. Each ordinary transition spends a constant amount
of w, each tail spends O(n), and only the number of types bounds the
number of tails. The resulting input threshold is uniform over all
orders and all intermediate densities.
-/
namespace BurntLimit.Runs

open Boxes Completions

variable {n w j d k a b c E A H m M : Nat}

def rate (n w : Nat) := 2^(w/n)
def potential (n w : Nat) := (n + w%n)*rate n w
def base (n w : Nat) := 2^(2*rate n w)

private theorem rise (hn : 0 < n) (w : Nat) :
    potential n w + rate n w ≤ potential n (w+1) := by
  unfold potential rate
  have b := Nat.mod_lt w hn
  by_cases h : w%n+1 < n
  · have eq : (w+1)%n = w%n+1 := by rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt h]
    rw [eq]
    have r := Nat.pow_le_pow_right (n := 2) (by decide)
      (Nat.div_le_div_right (c := n) (Nat.le_succ w))
    rw [← Nat.add_assoc n (w%n),Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ r) r
  · have jump : w/n+1 ≤ (w+1)/n := by
      rw [Nat.le_div_iff_mul_le hn,Nat.succ_mul]
      have := Nat.mod_add_div' w n
      omega
    have r := Nat.pow_le_pow_right (n := 2) (by decide) jump
    rw [Nat.pow_succ] at r
    rw [← Nat.succ_mul]
    calc
      _ ≤ (2*n)*2^(w/n) := Nat.mul_le_mul_right _ (by omega)
      _ = n*(2^(w/n)*2) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (by omega) r

theorem increase (hn : 0 < n) (w t : Nat) :
    potential n w + t*rate n w ≤ potential n (w+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc w]
    have r : rate n w ≤ rate n (w+t) := Nat.pow_le_pow_right (by decide)
      (Nat.div_le_div_right (Nat.le_add_right _ _))
    exact Nat.le_trans (Nat.add_le_add ih r) (rise hn _)

theorem base_bound (hn : 0 < n) (w : Nat) :
    2^potential n w ≤ (base n w)^n := by
  rw [base,← Nat.pow_mul,potential,Nat.mul_right_comm]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mod_lt w hn
  exact Nat.mul_le_mul_right _ (by omega)

/-- Pascal's inequality in factorial form. -/
theorem interleavings (j d : Nat) : fac (j+d) ≤ (2^(j+d) * fac j) * fac d := by
  induction j generalizing d with
  | zero =>
    simp only [Nat.zero_add,fac,Nat.mul_one]
    exact Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  | succ j ih =>
    induction d with
    | zero =>
      rw [Nat.add_zero,show fac 0 = 1 from rfl,Nat.mul_one]
      exact Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    | succ d prev =>
      specialize ih (d+1)
      rw [Nat.succ_add j d] at prev
      rw [Nat.succ_add j (d+1),fac,Nat.pow_succ]
      have p := Nat.mul_le_mul_left (j+1) ih
      have q := Nat.mul_le_mul_left (d+1) prev
      calc
        _ = (j+1)*fac (j+(d+1)) + (d+1)*fac (j+(d+1)) := by
          rw [← Nat.add_mul,show j+(d+1)+1 = j+1+(d+1) by omega]
        _ ≤ _ := Nat.add_le_add p q
        _ = _ := by
          rw [show fac (j+1) = (j+1)*fac j from rfl,show fac (d+1) = (d+1)*fac d from rfl]
          rw [show (j+d).succ = j+(d+1) by omega]
          rw [show (j+1)*(2^(j+(d+1))*fac j*((d+1)*fac d)) =
            2^(j+(d+1))*((j+1)*fac j)*((d+1)*fac d) by ac_rfl]
          rw [show (d+1)*(2^(j+(d+1))*((j+1)*fac j)*fac d) =
            2^(j+(d+1))*((j+1)*fac j)*((d+1)*fac d) by ac_rfl]
          rw [← Nat.two_mul]
          ac_rfl

private theorem order_size (bound : j+a ≤ n) :
    ordersCount (j+a) ≤ ordersCount j * (2^a * n^a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [ordersCount,← Nat.add_assoc,fac,Nat.pow_succ,Nat.pow_succ 2 a,Nat.pow_succ n]
    calc
      _ = ordersCount (j+a) * (2*(j+a+1)) := by unfold ordersCount; ac_rfl
      _ ≤ ordersCount j * (2^a * n^a) * (2*n) :=
        Nat.mul_le_mul (ih (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ac_rfl

private theorem pos_fac (d : Nat) : 0 < fac d := by
  induction d with
  | zero => exact Nat.zero_lt_succ _
  | succ d ih => exact Nat.mul_pos (Nat.succ_pos d) ih

theorem pos_orders (j : Nat) : 0 < ordersCount j :=
  Nat.mul_pos Nat.one_le_two_pow (pos_fac j)

def Dense (n w j count : Nat) := ordersCount j ≤ count * 2^potential n w

/-- All d! orders of the short tail, with at most 2^b possible
inverses per singleton, cost a bounded increase in the density
exponent, regardless of d. -/
theorem tail_step (hn : 0 < n) (size : j+d ≤ n) (cur : Dense n w j m)
    (expand : m * fac d ≤ M * (2^b)^d) :
    Dense n (w+(2+b)*n) (j+d) M := by
  have room : potential n w + ((d + (j+d)) + b*d) ≤ potential n (w+(2+b)*n) := by
    have e : d + (j+d) + b*d ≤ (2+b)*n := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left b (by omega))
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans e
      (Nat.le_mul_of_pos_right _ (show 0 < rate n w from Nat.one_le_two_pow))) _)
      (increase hn w _)
  unfold Dense
  unfold Dense at cur
  calc
    ordersCount (j+d) ≤ 2^(j+d) * (2^(j+d)*fac j*fac d) :=
      Nat.mul_le_mul_left _ (interleavings j d)
    _ = ordersCount j * fac d * (2^d * 2^(j+d)) := by
      unfold ordersCount
      rw [Nat.pow_add]
      ac_rfl
    _ ≤ m * 2^potential n w * fac d * (2^d * 2^(j+d)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cur)
    _ = m * fac d * (2^potential n w * (2^d * 2^(j+d))) := by ac_rfl
    _ ≤ M * (2^b)^d * (2^potential n w * (2^d * 2^(j+d))) :=
      Nat.mul_le_mul_right _ expand
    _ = M * 2^(potential n w + (d + (j+d) + b*d)) := by
      rw [Nat.pow_add 2 (potential n w),Nat.pow_add 2 (d+(j+d)),Nat.pow_add 2 d,
        Nat.pow_mul]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) room)

def fee (b a H : Nat) := (1+b+a) + 4*H

/-- At each full batch the loss factor is polynomial in the current
reciprocal density base. No fixed density is assumed for later layers. -/
theorem full_step (hn : 0 < n) (size : j+a ≤ n) (cur : Dense n w j m)
    (expand : m * n^a ≤ M * 2^b * (2 * (2*(2*base n w))^H)) :
    Dense n (w+fee b a H) (j+a) M := by
  let r := rate n w
  have room : potential n w + ((1+b+a) + (2+2*r)*H) ≤ potential n (w+fee b a H) := by
    have pr : 0 < r := Nat.one_le_two_pow
    have e : (1+b+a) + (2+2*r)*H ≤ fee b a H * r := by
      rw [fee,Nat.add_mul (1+b+a)]
      apply Nat.add_le_add (Nat.le_mul_of_pos_right _ pr)
      rw [Nat.mul_right_comm 4]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans (Nat.add_le_add_left e _) (increase hn w _)
  have f : 2*(2*base n w) = 2^(2+2*r) := by
    rw [Nat.pow_add,Nat.pow_succ 2 1,Nat.pow_one,base,Nat.mul_assoc]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hn : 0 < n^a)
  calc
    ordersCount (j+a)*n^a ≤ ordersCount j * (2^a*n^a)*n^a :=
      Nat.mul_le_mul_right _ (order_size size)
    _ ≤ m * 2^potential n w * (2^a*n^a)*n^a :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cur)
    _ = m * n^a * (2^potential n w * 2^a) * n^a := by ac_rfl
    _ ≤ M * 2^b * (2 * (2*(2*base n w))^H) * (2^potential n w * 2^a) * n^a :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ expand)
    _ = M * 2^(potential n w + ((1+b+a) + (2+2*r)*H)) * n^a := by
      rw [f,Nat.pow_add 2 (potential n w),Nat.pow_add 2 (1+b+a),Nat.pow_add 2 (1+b),
        Nat.pow_add 2 1,Nat.pow_one,Nat.pow_mul]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) room))

/-! ### Counting inverse records -/

open scoped Classical

private theorem names_le {α : Type} {xs ys : List α} (d : xs.Nodup)
    (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,dx⟩ := List.nodup_cons.mp d
    have m := sub (.head _)
    have small : xs ⊆ ys.erase x := by
      intro i hi
      have ne : i ≠ x := fun e => nx (e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (sub (.tail _ hi))
    have less := ih dx small
    rw [List.length_erase_of_mem m] at less
    have := List.length_pos_of_mem m
    rw [List.length_cons]; omega

/-- Each ordered choice at a source has at least one successor and
one index below A from which both source and choice can be recovered.
The forward assignment need not itself be given as a function. -/
theorem decoder_count {α β γ : Type} {sources : List α} {dest : List β}
    (nd : sources.Nodup) (decode : β → Nat → α × γ)
    (access : ∀ s ∈ sources, ∃ cs : List γ, cs.Nodup ∧ m ≤ M*cs.length ∧
        ∀ x ∈ cs, ∃ t ∈ dest, ∃ i < A, decode t i = (s,x)) :
    sources.length * m ≤ M * (dest.length * A) := by
  let menu s := Classical.epsilon (fun cs : List γ => cs.Nodup ∧ m ≤ M*cs.length ∧
      ∀ x ∈ cs, ∃ t ∈ dest, ∃ i < A, decode t i = (s,x))
  have ok (s) (mem : s ∈ sources) : (menu s).Nodup ∧ m ≤ M*(menu s).length ∧
      ∀ x ∈ menu s, ∃ t ∈ dest, ∃ i < A, decode t i = (s,x) :=
    Classical.epsilon_spec (access s mem)
  let pairs := fun s => (menu s).map (Prod.mk s)
  have size (xs : List α) (sub : xs ⊆ sources) :
      xs.length*m ≤ M*(xs.flatMap pairs).length := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.mul_add,
        Nat.add_comm (xs.length*m)]
      apply Nat.add_le_add _ (ih (fun _ h => sub (.tail _ h)))
      rw [show pairs s = _ from (rfl : pairs s = (menu s).map (Prod.mk s)),List.length_map]
      exact (ok s (sub (.head _))).2.1
  have uniq : (sources.flatMap pairs).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro s ms
      exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun h eq => h (Prod.mk.inj eq).2) (ok s ms).1)
    · apply List.Pairwise.imp _ nd
      intro s t ne x hx y hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (Prod.mk.inj eq).1
  let all := fun t => (List.range A).map (decode t)
  have sub : sources.flatMap pairs ⊆ dest.flatMap all := by
    intro x hx
    obtain ⟨s,ms,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,mt,i,hi,e⟩ := (ok _ ms).2.2 _ my
    exact List.mem_flatMap.mpr ⟨t,mt,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,e⟩⟩
  have cap := Boxes.flat_cap dest all A (by simp [all])
  exact Nat.le_trans (size _ (fun _ h => h))
    (Nat.mul_le_mul_left M (Nat.le_trans (names_le uniq sub) cap))

/-! ### Uniform thresholds -/

variable {h R L : Nat}

private def ceiling (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | j+1 => max (f (j+1)) (ceiling f j)

private theorem below (f : Nat → Nat) (m : k ≤ R) : f k ≤ ceiling f R := by
  induction R with
  | zero => obtain rfl : k = 0 := (by omega); exact Nat.le_refl _
  | succ R ih =>
    rw [ceiling]
    by_cases h : k = R+1
    · exact h ▸ Nat.le_max_left _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_right _ _)

def stageFee (h R L b k : Nat) := fee b (span h R)
  (degreeBatches (cutoff h R L) k (span h R))

def maximumFee (h R L b : Nat) := ceiling (stageFee h R L b) R

def ceilingIndex (h R L b : Nat) := maximumFee h R L b + (2+b)*L

/-- All arities, all intermediate densities and the minimum scale
required by the tail estimate. Only h, the two class bounds and the
per-batch inverse bit budget b determine this threshold. -/
def start (h R L b : Nat) := max (cutoff h R L)
  (ceiling (fun k => ceiling (fun u =>
    sparseN (cutoff h R L) (2*(2*2^(2*2^u))) k (span h R))
      (ceilingIndex h R L b)) R)

theorem stage_le (h L b : Nat) (hk : k ≤ R) : stageFee h R L b k ≤ maximumFee h R L b :=
  below _ hk

theorem uniform (hn : 0 < n) (big : start h R L b ≤ n) (hk : k ≤ R)
    (room : w ≤ ceilingIndex h R L b*n) :
    sparseN (cutoff h R L) (2*(2*base n w)) k (span h R) ≤ n := by
  have power : w/n ≤ ceilingIndex h R L b := by rw [Nat.div_le_iff_le_mul hn]; omega
  unfold base rate
  have top := Nat.le_trans (below _ hk) (Nat.max_le.mp big).2
  exact Nat.le_trans (below (fun u => sparseN (cutoff h R L) (2*(2*2^(2*2^u))) k (span h R)) power) top

end BurntLimit.Runs
