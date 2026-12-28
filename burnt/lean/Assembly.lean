import Phases
import Trimming
import Pairing
import Programs

/-!
Interface between the changing target, parity experiment, greedy joins
and physical execution. The maps of physical ends to requests, roles,
clocks and inexpensive symbolic schedules are still inputs.
-/

namespace BurntLimit.Assembly
open Phases Trimming Ledger Pairing

variable {n h W D M : Nat}

/-- Data fixed before taking parity and marking coins. -/
structure Pool (n h : Nat) where
  N : Nat
  F : Nat
  splits : Nat
  pieces : List (List Nat)
  blocked : Nat → Bool
  graph : List Nat → Graph
  contracted : N ≤ n
  live_count : pieces.flatten.length + 2 * F + splits + 1 = N
  few_splits : splits ≤ 2
  few_blocked : h * (pieces.flatten.filter blocked).length ≤ 5 * N

/-- Select target pairs and exclusions, allowing the physical list of
red positions and then the order of the surviving arrows to be supplied
after selection. No trimming or expected-gain estimate is required. -/
theorem choose_pool {N s : Nat} {start : List Nat} {es : List Request}
    (disp : List Phase → Display) (ordered : ∀ past, Positioned (disp past))
    (valid : On start es) (unique : (es.flatMap slots).Nodup) (distinct : start.Nodup)
    (size : start.length + s + 1 = N) (splits : s ≤ 2) (small : N ≤ n) (hp : 0 < h) :
    ∃ done, Trace disp es N h done ∧ done.length ≤ 6*h ∧
      ∀ red : List (List Nat), red.length ≤ N → (∀ x ∈ red, x.length ≤ 2) →
      ∃ bad, Prepared (disp done) (remaining es done) (live start done) red h N bad ∧
        ∀ ps : List (List Nat), ps.flatten.Perm (live start done) →
        ∀ g : List Nat → Graph, ∃ p : Pool n h, p.N = N ∧ p.F = countPairs done ∧
          p.splits = s ∧ p.pieces = ps ∧ p.blocked = bad ∧ p.graph = g := by
  obtain ⟨done,t,len,eq,ready⟩ := Phases.plan disp ordered valid unique distinct size hp
  refine ⟨done,t,len,?_⟩
  intro red num ends
  obtain ⟨bad,b⟩ := ready red num ends
  refine ⟨bad,b,?_⟩
  intro ps ord g
  have few := b.few
  rw [← (ord.filter bad).length_eq] at few
  rw [← ord.length_eq] at eq
  exact ⟨⟨N,countPairs done,s,ps,bad,g,small,eq,splits,few⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Pool.outcomes (p : Pool n h) :=
  samples h (List.range p.N) (picks p.blocked p.pieces)

/-- Each copy can receive its own additional clock and direction coins.
Writing the repetitions explicitly keeps the uniform distribution exact. -/
def Pool.trials (p : Pool n h) (copies : Nat) :=
  List.range ((List.replicate copies p.outcomes).flatten.length)

def Pool.choice (p : Pool n h) (copies i : Nat) :=
  trialAt (List.replicate copies p.outcomes).flatten i

def Pool.kept (p : Pool n h) (copies i : Nat) :=
  keep h (List.range p.N) p.graph (p.choice copies i)

private theorem repeated (k : Nat) (ts : List Trial) (f : Trial → List Nat) :
    mass ((List.replicate k ts).flatten.map f) = k * mass (ts.map f) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,List.map_append,Nat.succ_mul,← ih]
    simp [mass,Nat.add_comm]

private theorem repeat_fair (k : Nat) (ts : List Trial) (xs : List (List Nat)) (b : Nat)
    (eq : ts.map Prod.fst = (List.replicate b xs).flatten) :
    (List.replicate k ts).flatten.map Prod.fst = (List.replicate (k*b) xs).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,List.map_append,eq,ih,Nat.succ_mul,
      Nat.add_comm,← List.replicate_append_replicate,List.flatten_append]

/-- These estimates concern the clock assignments and later omissions.
The experiment itself supplies all the other fields of Ensemble. -/
structure Clocks (p : Pool n h) (copies W D M : Nat) where
  loss : Nat → Nat
  cells : List (List (Nat → Int))
  losses : total (p.trials copies) (fun x => (loss x : Int)) ≤
    ((p.trials copies).length : Int) * ((W * (n / h) : Nat) : Int)
  small_bias : bias (p.trials copies) cells ≤ (p.trials copies).length * (W * (n / h))
  local_cells : ∀ c ∈ cells, LocalCell (p.trials copies) D c
  bounded_cells : cells.length ≤ M
  bounded_ends : ∀ c ∈ cells, c.length ≤ 2 * n

variable {p : Pool n h} {copies : Nat}

def ensemble (hp : 0 < h) (pos : 0 < copies) (clock : Clocks p copies W D M) :
    Ensemble n h W D M where
  N := p.N
  F := p.F
  splits := p.splits
  pieces := p.pieces
  blocked := p.blocked
  copies := copies * h ^ p.N
  trials := p.trials copies
  before := fun i => (p.choice copies i).1
  kept := p.kept copies
  loss := clock.loss
  cells := clock.cells
  pos := by
    have ne := (sample_fields h p.N hp p.blocked p.pieces p.graph).1
    have nz : p.outcomes.length ≠ 0 := List.range_ne_nil.mp ne
    unfold Pool.trials
    rw [List.range_ne_nil,List.length_flatten,List.map_replicate,List.sum_replicate_nat]
    exact Nat.ne_of_gt (Nat.mul_pos pos (Nat.pos_of_ne_zero nz))
  contracted := p.contracted
  live := p.live_count
  few_splits := p.few_splits
  few_blocked := p.few_blocked
  fair := by
    have eq := samples_fair h (List.range p.N) (picks p.blocked p.pieces)
    rw [marks_length h hp,List.length_range] at eq
    exact List.Perm.of_eq ((trials_map _ Prod.fst).trans (repeat_fair copies p.outcomes _ _ eq))
  trimming := by
    have le := samples_cost h hp (List.range p.N) (picks p.blocked p.pieces) p.graph
    rw [List.length_range] at le
    unfold Pool.trials Pool.kept Pool.choice
    rw [trials_map _ Prod.fst, trials_map _ (keep h (List.range p.N) p.graph),
      repeated, repeated, List.length_range, List.length_flatten, List.map_replicate,
      List.sum_replicate_nat, ← Nat.mul_sub, Nat.mul_left_comm h,
      Nat.mul_left_comm (2 * p.N)]
    exact Nat.mul_le_mul_left copies le
  losses := clock.losses
  small_bias := clock.small_bias
  local_cells := clock.local_cells
  bounded_cells := clock.bounded_cells
  bounded_ends := clock.bounded_ends

/-- Geometry and accounting needed at one outcome. H is the number
of paths before joining. The planned target includes their internal
bonds and the joins. The losses charge omissions and preparation.
There is no lower bound on the number of joins among these fields. -/
structure Install (xs ys : List Int) (cells : List (List (Nat → Int)))
    (x credit N budget : Nat) where
  a : Side
  b : Side
  g : Nat
  roles : Roles
  groups : List (List Nat)
  H : Nat
  left : Nat
  right : Nat
  error : Nat
  unique : groups.flatten.Nodup
  missing : 2*H ≤ groups.flatten.length + 2*left + 2*right
  discrepancy : Pairing.loss roles groups ≤ delta cells x + error
  target : Edges
  input : Sheet xs target
  goal : Sheet ys target
  target_size : 2*xs.length + 2*(greedy roles (obstacles a b g) groups).1.length ≤
    target.length + 2*H
  visits : input.time + goal.time + credit ≤ 2*N + budget
  charges : input.loss + goal.loss + 2*left + 2*right + delta cells x + error +
    16*5^g*groups.length ≤ 2*budget

theorem Install.enough {xs ys : List Int} {cells x credit N budget}
    (i : Install xs ys cells x credit N budget) :
    2*xs.length + i.input.loss + i.goal.loss ≤ i.target.length + 2*budget := by
  have count := (join_count_with_error i.a i.b i.g i.H i.left i.right i.unique i.missing
    cells x i.error i.discrepancy).2.2
  have := i.charges
  have := i.target_size
  omega

/-- Produce actual signed walks from the two sets of symbolic schedules.
The projections and the clock bounds are required for all outcomes.
The proof chooses a single outcome for both walks. -/
theorem execute {xs ys : List Int} (hp : 0 < h) (pos : 0 < copies)
    (clock : Clocks p copies W D M)
    (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (plans : ∀ x ∈ p.trials copies, Nonempty (Install xs ys clock.cells x
      ((p.kept copies x).length + p.F) p.N (W * (n/h + clock.loss x + delta clock.cells x)))) :
    (ensemble hp pos clock).Executes xs ys := by
  apply Ensemble.executes_of_planned _ v u labels
  intro x hx
  obtain ⟨i⟩ := plans x hx
  refine ⟨i.target,i.input,i.goal,?_,i.enough⟩
  rw [Nat.add_assoc]
  exact i.visits

/-- The matching estimate on inputs with the specified finite data.
For the unconditional result see rate/SharpDiameter.lean. -/
theorem route {xs : List Int} (hp : 0 < h) (pos : 0 < copies)
    (clock : Clocks p copies W D M)
    (labels : (xs.map Int.natAbs).Perm (List.range' 1 n))
    (plans : ∀ x ∈ p.trials copies, Nonempty (Install xs (sorted n) clock.cells x
      ((p.kept copies x).length + p.F) p.N (W * (n/h + clock.loss x + delta clock.cells x))))
    (hn : h ≤ n) (large : fluctuationThreshold h M D ≤ n) :
    ∃ m, Path xs (sorted n) m ∧ 2*m ≤ 3*n + allowance W * (n/h) := by
  have lab : ((sorted n).map Int.natAbs).Perm (List.range' 1 n) := by
    simp [sorted,List.map_map,Function.comp_def]
  exact (ensemble hp pos clock).route
    (execute hp pos clock (valid_of_labels labels) (valid_of_labels lab)
      (labels.trans lab.symm) plans) hp hn large

end BurntLimit.Assembly
