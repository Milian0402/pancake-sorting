import Neighborhood
import Contacts
import Discrepancy

/-!
From a finite ensemble of paired walks to the asymptotic diameter.

The open input to this reduction is the construction of the walks and
their local incidence data. A pair of walks need not meet at the same
stack, and no trial is assumed to have both high savings and low error.
The common pieces pay for the last rearrangement.
-/

namespace BurntLimit

/-- Natural numbers index trials with repetition. N is the size after
contracting common adjacencies. D and M may depend on h, while W must
be uniform. The losses cover omitted visits and broken contacts. -/
structure Ensemble (n h W D M : Nat) where
  N : Nat
  F : Nat
  splits : Nat
  pieces : List (List Nat)
  blocked : Nat → Bool
  copies : Nat
  trials : List Nat
  before : Nat → List Nat
  kept : Nat → List Nat
  loss : Nat → Nat
  cells : List (List (Nat → Int))
  pos : trials ≠ []
  contracted : N ≤ n
  live : pieces.flatten.length + 2 * F + splits + 1 = N
  few_splits : splits ≤ 2
  few_blocked : h * (pieces.flatten.filter blocked).length ≤ 5 * N
  fair : (trials.map before).Perm (List.replicate copies (picks blocked pieces)).flatten
  trimming : h * (mass (trials.map before) - mass (trials.map kept)) ≤ 2 * N * trials.length
  losses : total trials (fun x => (loss x : Int)) ≤
    (trials.length : Int) * ((W * (n / h) : Nat) : Int)
  small_bias : bias trials cells ≤ trials.length * (W * (n / h))
  local_cells : ∀ c ∈ cells, LocalCell trials D c
  bounded_cells : cells.length ≤ M
  bounded_ends : ∀ c ∈ cells, c.length ≤ 2 * n

variable {n h W D M : Nat}

private theorem mass_total (xs : List Nat) (f : Nat → List Nat) :
    total xs (fun x => ((f x).length : Int)) = (mass (xs.map f) : Int) := by
  induction xs with
  | nil => simp [total, mass]
  | cons x xs ih =>
    rw [total_cons, ih]
    simp [mass]

private theorem round_budget {N : Nat} (hn : h ≤ n) (hp : 0 < h) (le : N ≤ n) :
    3 * h + 10 * N ≤ h * (23 * (n / h)) := by
  have high := Nat.lt_mul_div_succ n hp
  rw [Nat.mul_add, Nat.mul_one] at high
  have one := (Nat.le_div_iff_mul_le hp).mpr (show 1*h ≤ n by omega)
  have := Nat.mul_le_mul_left h one
  rw [Nat.mul_left_comm h 23]
  omega

def Ensemble.cost (e : Ensemble n h W D M) (x : Nat) : Int :=
  (e.N : Int) - 2 * ((e.kept x).length + (e.F : Int)) +
    ((8 * W : Nat) : Int) * (e.loss x : Int)

private theorem contact_average (e : Ensemble n h W D M) (hn : h ≤ n) (hp : 0 < h) :
    e.N * e.trials.length ≤ 2 * (mass (e.trials.map e.kept) + e.trials.length * e.F)
      + 23 * (n / h) * e.trials.length := by
  have t := trimmed_contacts e.blocked e.pieces (e.trials.map e.before) (e.trials.map e.kept)
    e.N h e.F e.splits e.copies e.live e.few_splits e.few_blocked e.fair
    (by simpa using e.trimming)
  rw [List.length_map] at t
  have r := Nat.mul_le_mul_right e.trials.length (round_budget hn hp e.contracted)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.mul_add, ← Nat.mul_assoc h e.N, ← Nat.mul_assoc h 2,
    Nat.mul_comm h 2, ← Nat.mul_assoc h (23 * (n / h))]
  omega

private theorem cost_average (e : Ensemble n h W D M) (hn : h ≤ n) (hp : 0 < h) :
    total e.trials e.cost ≤ (e.trials.length : Int) *
      (↑(23 * (n / h) : Nat) + ↑(8 * W : Nat) * ↑(W * (n / h) : Nat)) := by
  have t := contact_average e hn hp
  rw [Nat.mul_comm e.N, Nat.mul_comm (23 * (n / h))] at t
  have cast := Int.ofNat_le.mpr t
  simp only [Int.natCast_add, Int.natCast_mul] at cast
  have losses := Int.mul_le_mul_of_nonneg_left e.losses (Int.natCast_nonneg (8 * W))
  unfold Ensemble.cost
  rw [total_add, total_sub, total_const, total_scale, total_add, mass_total, total_const,
    total_scale, Int.mul_add (e.trials.length : Int),
    Int.mul_left_comm (e.trials.length : Int) (↑(8 * W : Nat) : Int)]
  simp only [Int.natCast_mul] at losses ⊢
  omega

/-- A trial gives walks on both sides. The live contacts reduce the
number of visits. Omissions, discarded rows and discrepancies can leave
extra pieces for the final rearrangement. -/
def Ensemble.Executes (e : Ensemble n h W D M) (xs ys : List Int) : Prop :=
  ∀ x ∈ e.trials, ∃ (left right : List (List Int)) (a b : Nat),
    Path xs left.flatten a ∧ Path ys right.flatten b ∧
    (left.map blockKey).Perm (right.map blockKey) ∧
    a + b + (e.kept x).length + e.F ≤ 2 * e.N + W * (n / h + e.loss x + delta e.cells x) ∧
    right.length ≤ W * (n / h + e.loss x + delta e.cells x)

def allowance (W : Nat) := 23 + 8 * W * (2 * W + 2)

theorem selected (e : Ensemble n h W D M)
    (hp : 0 < h) (hn : h ≤ n) (large : fluctuationThreshold h M D ≤ n) :
    ∃ x ∈ e.trials,
      e.N + 8 * W * (n / h + e.loss x + delta e.cells x) ≤
        2 * ((e.kept x).length + e.F) + allowance W * (n / h) := by
  obtain ⟨R, size, small⟩ := chooseRadius e.cells n h M D hp large
    e.bounded_cells e.bounded_ends
  obtain ⟨x, hx, bound⟩ := low_cost_weighted e.trials e.cost e.cells _
    (W * (n / h)) D R (8 * W) e.pos (cost_average e hn hp) e.small_bias
    e.local_cells size
  refine ⟨x, hx, ?_⟩
  have sm : R * e.cells.length ≤ n / h :=
    (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact small)
  have room := Nat.mul_le_mul_left (8 * W) sm
  have part : e.N + 8 * W * e.loss x + 8 * W * delta e.cells x ≤
      2 * ((e.kept x).length + e.F) + 23 * (n / h) +
      8 * W * (W * (n / h)) + 8 * W * (W * (n / h) + R * e.cells.length) := by
    apply Int.ofNat_le.mp
    unfold Ensemble.cost at bound
    simp only [Int.natCast_add, Int.natCast_mul] at bound ⊢
    omega
  rw [Nat.mul_add (8 * W) (W * (n / h))] at part
  have alg (q : Nat) : allowance W * q =
      23 * q + 2 * (8 * W * (W * q)) + 2 * (8 * W * q) := by
    unfold allowance
    rw [Nat.add_mul, Nat.mul_assoc (8 * W), Nat.add_mul, Nat.mul_add,
        Nat.mul_assoc 2 W, Nat.mul_left_comm (8 * W) 2,
        Nat.mul_left_comm (8 * W) 2, Nat.add_assoc]
  rw [alg, Nat.mul_add (8 * W), Nat.mul_add (8 * W)]
  omega

/-- Choose a single trial and close its two concrete paths. -/
theorem Ensemble.route (e : Ensemble n h W D M) {xs ys : List Int}
    (exec : e.Executes xs ys) (hp : 0 < h) (hn : h ≤ n)
    (large : fluctuationThreshold h M D ≤ n) :
    ∃ m, Path xs ys m ∧ 2 * m ≤ 3 * n + allowance W * (n / h) := by
  obtain ⟨x, hx, bound⟩ := selected e hp hn large
  obtain ⟨left, right, a, b, p, q, samePieces, visits, count⟩ := exec x hx
  obtain ⟨m, path, length⟩ := meet p q samePieces
  rw [Nat.mul_assoc 8] at bound
  have := e.contracted
  exact ⟨m, path, by omega⟩

/-- No ensemble is needed for either of these two classes. -/
def Direct (xs : List Int) (n h : Nat) : Prop :=
  Shared xs (sorted n) (3 * n / 4) ∨ Shared xs (negative n) (n / h)

theorem direct_bound {xs : List Int} (small : Direct xs n h)
    (hp : 0 < h) (hn : h ≤ n) :
    ∃ m, Path xs (sorted n) m ∧ 2 * m ≤ 3 * n + 25 * (n / h) := by
  rcases small with close | near
  · obtain ⟨m, path, le⟩ := close.route
    exact ⟨m, path, by omega⟩
  · obtain ⟨m, path, le⟩ := near_upper near
    have := (Nat.le_div_iff_mul_le hp).mpr (show 1*h ≤ n by omega)
    exact ⟨m, path, by omega⟩

/-- Open construction problem. The same W must work at all precisions.
The covariance degree D, number of cells M and threshold start may grow
with h. No upper estimate on the diameter is assumed as a field. -/
def Construction : Prop :=
  ∃ W : Nat, ∀ h : Nat, 4 ≤ h → ∃ D M start : Nat, ∀ n : Nat, start ≤ n →
    ∀ xs : List Int, (xs.map Int.natAbs).Perm (List.range' 1 n) →
      Direct xs n h ∨
      ∃ e : Ensemble n h W D M, e.Executes xs (sorted n)

/-- Conditional upper bound for the actual diameter. -/
theorem upper_of_construction (build : Construction) : Upper diameter := by
  obtain ⟨W, build⟩ := build
  refine ⟨max 25 (allowance W), ?_⟩
  intro h hh
  obtain ⟨D, M, start, generate⟩ := build h hh
  refine ⟨fun _ => 0, fun k _ => ⟨0, by simp⟩,
    max (max h start) (fluctuationThreshold h M D), ?_⟩
  intro n hn
  have hp : 0 < h := by omega
  have point : 2 * diameter n ≤ 3 * n + max 25 (allowance W) * (n / h) := by
    refine diameter_mul_le n 2 _ (by decide) ?_
    intro xs perm
    rcases generate n (by omega) xs perm with small | ⟨e, exec⟩
    · obtain ⟨m, path, le⟩ := direct_bound small hp (by omega)
      have := Nat.mul_le_mul_right (n/h) (Nat.le_max_left 25 (allowance W))
      exact ⟨m, path, by omega⟩
    · obtain ⟨m, path, le⟩ := e.route exec hp (by omega) (by omega)
      have := Nat.mul_le_mul_right (n/h) (Nat.le_max_right 25 (allowance W))
      exact ⟨m, path, by omega⟩
  have scale := Nat.mul_le_mul_left h point
  rw [Nat.mul_add, Nat.mul_left_comm h (max 25 (allowance W))] at scale
  have rem := Nat.mul_le_mul_left (max 25 (allowance W)) (Nat.mul_div_le n h)
  omega

theorem limit_of_construction (build : Construction) : TendsToThreeHalves diameter :=
  limit_of_upper diameter sufficient_diameter (upper_of_construction build)

end BurntLimit
