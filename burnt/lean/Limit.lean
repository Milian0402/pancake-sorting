import Std

/-!
# A lower bound for signed prefix reversals and a conditional limit

A signed stack is a list of integers with distinct, nonzero absolute values.
Each step reverses a nonempty prefix and negates its entries. On the input
[-1, -2, ..., -n], any sorting path of length m satisfies 2m ≥ 3n - 3.

This is a simplified adjacency potential in the spirit of Cibulka, Theorem 1
(https://arxiv.org/abs/0901.3119). Dropping endpoint corrections weakens
the finite bound but keeps the leading coefficient. A unit ascent has
edge value 1, a unit descent -1, and other edges 0. Count each edge twice,
add its value once more for a continuation of the same run, and include
the top edge once more. Reversing and negating preserves internal edge
values in reverse order. Only the cut and the top correction matter.

'lower' and 'noSmallerSlope' need no batching or upper estimate.
'limit_of_upper' isolates the uniform upper estimate. The unconditional
result with its quantitative bound is in rate/SharpDiameter.lean.
-/

namespace BurntLimit

def edge (a b : Int) : Int :=
  if b = a + 1 then 1 else if b = a - 1 then -1 else 0

def edges : List Int → List Int
  | [] => []
  | [_] => []
  | a :: b :: xs => edge a b :: edges (b :: xs)

def same (a b : Int) : Int := if a = b then a else 0

def score : List Int → Int
  | [] => 0
  | [a] => 2 * a
  | a :: b :: xs => 2 * a + same a b + score (b :: xs)

def potential (xs : List Int) : Int :=
  score (edges xs) + (edges xs).headD 0

def flip (xs : List Int) : List Int := xs.reverse.map (fun x => -x)

def Valid (xs : List Int) : Prop := (xs.map Int.natAbs).Nodup ∧ (0 : Int) ∉ xs

theorem score_append (xs ys : List Int) :
    score (xs ++ ys) = score xs + score ys + same (xs.getLastD 0) (ys.headD 0) := by
  induction xs with
  | nil => simp [score, same]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => by_cases h : a = 0 <;> simp [score, same, h]
      | cons b ys =>
        simp only [List.cons_append, List.nil_append, score, List.getLastD_cons,
          List.getLastD_nil, List.headD_cons]
        omega
    | cons b xs =>
      simp only [List.cons_append, score, List.getLastD_cons] at ih ⊢
      omega

theorem score_rev (xs : List Int) : score xs.reverse = score xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      have symm : same b a = same a b := by
        unfold same
        split <;> split <;> omega
      rw [List.reverse_cons, score_append, ih, List.reverse_cons, List.getLastD_concat,
        List.headD_cons, symm, score, score]
      omega

theorem edges_append (p : List Int) (a : Int) (s : List Int) (hp : p ≠ []) :
    edges (p ++ a :: s) = edges p ++ edge (p.getLastD 0) a :: edges (a :: s) := by
  induction p with
  | nil => contradiction
  | cons b p ih =>
    cases p with
    | nil => rfl
    | cons c p =>
      have h := ih (by simp)
      simp only [List.cons_append, List.getLastD_cons, edges] at h ⊢
      rw [h]

theorem edges_flip (p : List Int) : edges (flip p) = (edges p).reverse := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      have ne : flip (b :: p) ≠ [] := by simp [flip]
      have last : (flip (b :: p)).getLastD 0 = -b := by
        simp only [flip, List.reverse_cons, List.map_append, List.map_cons,
          List.map_nil, List.getLastD_concat]
      have neg : edge (-b) (-a) = edge a b := by
        unfold edge
        repeat' first | omega | split
      have step : flip (a :: b :: p) = flip (b :: p) ++ [-a] := by
        simp [flip]
      rw [step, edges_append _ _ _ ne, ih, last, neg, edges, edges, List.reverse_cons]
private theorem smallEdge (a b : Int) : -1 ≤ edge a b ∧ edge a b ≤ 1 := by
  unfold edge
  repeat' first | omega | split

private theorem smallFirst (p : List Int) :
    -1 ≤ (edges p).headD 0 ∧ (edges p).headD 0 ≤ 1 := by
  match p with
  | [] | [_] => simp [edges]
  | a :: b :: _ => exact smallEdge a b

private theorem revLast (l : List Int) : l.reverse.getLastD 0 = l.headD 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_reverse, List.headD_eq_head?_getD]

private theorem revFirst (l : List Int) : l.reverse.headD 0 = l.getLastD 0 := by
  rw [List.getLastD_eq_getLast?, List.headD_eq_head?_getD, List.head?_reverse]

theorem valid_flip {p s : List Int} (v : Valid (p ++ s)) : Valid (flip p ++ s) := by
  rcases v with ⟨dist, nz⟩
  constructor
  · simp only [flip, List.map_append, List.map_map, Function.comp_def,
      Int.natAbs_neg, List.map_reverse] at dist ⊢
    exact ((List.reverse_perm (p.map Int.natAbs)).append_right _).nodup_iff.mpr dist
  · simpa [flip] using nz

-- Two consecutive unit steps of opposite signs would repeat a label.
private theorem adjacent (a b c : Int) (h : a ≠ c) :
    (edge a b = 1 → edge b c ≠ -1) ∧ (edge a b = -1 → edge b c ≠ 1) := by
  unfold edge
  repeat' first | omega | split

private theorem beforeCut (p : List Int) (a : Int) (h : a.natAbs ∉ p.map Int.natAbs) :
    let x := edge (p.getLastD 0) a
    let q := (edges p).getLastD 0
    (x = 1 → q ≠ -1) ∧ (x = -1 → q ≠ 1) := by
  induction p with
  | nil => simp [edges]
  | cons b p ih =>
    cases p with
    | nil => simp [edges]
    | cons c p =>
      cases p with
      | nil =>
        have e : b ≠ a := by intro eq; subst b; simp at h
        have pair := adjacent b c a e
        change (edge c a = 1 → edge b c ≠ -1) ∧ (edge c a = -1 → edge b c ≠ 1)
        omega
      | cons d p =>
        have tail := ih (fun mem => h (List.mem_cons_of_mem _ mem))
        simp only [List.getLastD_cons, edges] at tail ⊢
        exact tail

private theorem afterCut (p : List Int) (a : Int) (s : List Int)
    (hp : p ≠ []) (v : Valid (p ++ a :: s)) :
    let x := edge (p.getLastD 0) a
    let d := (edges (a :: s)).headD 0
    (x = 1 → d ≠ -1) ∧ (x = -1 → d ≠ 1) := by
  cases s with
  | nil => simp [edges]
  | cons b s =>
    have ne : p.getLastD 0 ≠ b := by
      have m : p.getLastD 0 ∈ p := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hp]
        exact List.getLast_mem hp
      have nodup := v.1
      rw [List.map_append, List.nodup_append] at nodup
      exact fun he => (nodup.2.2 _ (List.mem_map_of_mem m) b.natAbs (by simp)) (congrArg Int.natAbs he)
    exact adjacent _ _ _ ne

-- Remove the two endpoint terms common to both orientations of the prefix.
-- With d fixed, the remaining boundary contribution is always in [d-2,d+2].
private def cost (q x d : Int) : Int := 2*x + same q x + same x d - q

private theorem cost_bounds (p : List Int) (a : Int) (s : List Int)
    (hp : p ≠ []) (v : Valid (p ++ a :: s)) :
    let q := (edges p).getLastD 0
    let x := edge (p.getLastD 0) a
    let d := (edges (a :: s)).headD 0
    d - 2 ≤ cost q x d ∧ cost q x d ≤ d + 2 := by
  have ha : a.natAbs ∉ p.map Int.natAbs := by
    have nd := v.1
    rw [List.map_append, List.nodup_append] at nd
    exact fun m => nd.2.2 _ m a.natAbs (by simp) rfl
  have hq := smallFirst (flip p)
  rw [edges_flip, revFirst] at hq
  have hx := smallEdge (p.getLastD 0) a
  have hd := smallFirst (a :: s)
  have l := beforeCut p a ha
  have r := afterCut p a s hp v
  dsimp only [cost, same] at *
  split <;> split <;> omega

private theorem score_cons (x : Int) (l : List Int) :
    score (x :: l) = 2*x + same x (l.headD 0) + score l := by
  cases l with
  | nil => by_cases h : x = 0 <;> simp [same, score, h]
  | cons => rfl

private theorem potential_split (p : List Int) (a : Int) (s : List Int)
    (hp : p ≠ []) (he : edges p ≠ []) :
    potential (p ++ a :: s) =
      score (edges p) + score (edges (a :: s)) +
      (edges p).headD 0 + (edges p).getLastD 0 +
      cost ((edges p).getLastD 0) (edge (p.getLastD 0) a) ((edges (a :: s)).headD 0) := by
  have front (l : List Int) : (edges p ++ l).headD 0 = (edges p).headD 0 := by
    cases h : edges p with
    | nil => contradiction
    | cons => rfl
  rw [potential, edges_append p a s hp, score_append, score_cons, List.headD_cons, front]
  unfold cost
  omega

private theorem single (b a : Int) (s : List Int) (ha : a ≠ 0) :
    potential (-b :: a :: s) ≤ potential (b :: a :: s) + 4 := by
  have hx := smallEdge b a
  have hy := smallEdge (-b) a
  have impossible : ¬ (edge b a = -1 ∧ edge (-b) a = 1) := by
    unfold edge
    repeat' first | omega | split
  simp only [potential, edges, score_cons, List.headD_cons]
  unfold same
  split <;> split <;> omega

/-- A signed reversal of any prefix gains at most four units. -/
theorem gain (p s : List Int) (v : Valid (p ++ s)) :
    potential (flip p ++ s) ≤ potential (p ++ s) + 4 := by
  cases s with
  | nil =>
    have old := smallFirst p
    have new := smallFirst (flip p)
    simp only [List.append_nil, potential, edges_flip, score_rev] at *
    omega
  | cons a s =>
    by_cases hp : p = []
    · subst p
      simp [flip]
      omega
    by_cases he : edges p = []
    · match p with
      | [] => contradiction
      | [b] =>
        have ha : a ≠ 0 := by
          intro h
          apply v.2
          simp [h]
        exact single b a s ha
      | _ :: _ :: _ => simp [edges] at he
    have hf : flip p ≠ [] := by simp [flip, hp]
    have hfe : edges (flip p) ≠ [] := by simp [edges_flip, he]
    have lo := (cost_bounds p a s hp v).1
    have hi := (cost_bounds (flip p) a s hf (valid_flip v)).2
    rw [potential_split _ a s hf hfe, potential_split _ a s hp he,
      edges_flip, score_rev, revFirst, revLast]
    rw [edges_flip, revLast] at hi
    omega

/-- Exactly m signed prefix reversals. Every nonempty prefix is allowed. -/
inductive Path : List Int → List Int → Nat → Prop where
  | done (xs : List Int) : Path xs xs 0
  | step (p s : List Int) {ys : List Int} {m : Nat} (used : p ≠ [])
      (rest : Path (flip p ++ s) ys m) : Path (p ++ s) ys (m + 1)

theorem path_bound {xs ys : List Int} {m : Nat} (path : Path xs ys m) (v : Valid xs) :
    potential ys ≤ potential xs + 4 * (m : Int) := by
  induction path with
  | done => simp
  | step p s _ _ ih =>
    have h := gain p s v
    have hh := ih (valid_flip v)
    omega

def sorted (n : Nat) : List Int := (List.range' 1 n).map Int.ofNat
def negative (n : Nat) : List Int := (sorted n).map (fun x => -x)

theorem negative_labels (n : Nat) : (negative n).map Int.natAbs = List.range' 1 n := by
  simp [negative, sorted, List.map_map, Function.comp_def]

theorem negative_valid (n : Nat) : Valid (negative n) := by
  constructor
  · rw [negative_labels]
    exact List.nodup_range'
  · intro h
    have hz := List.mem_map_of_mem (f := Int.natAbs) h
    rw [negative_labels, List.mem_range'] at hz
    obtain ⟨i, _, he⟩ := hz
    simp at he
    omega

private theorem edge_run (f : Nat → Int) (d : Int)
    (h : ∀ i, edge (f i) (f (i + 1)) = d) (a k : Nat) :
    edges ((List.range' a (k + 1)).map f) = List.replicate k d := by
  induction k generalizing a with
  | zero => simp [List.range'_succ, edges]
  | succ k ih =>
    rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, edges, h]
    rw [← List.map_cons, ← List.range'_succ, ih, List.replicate_succ]

private theorem score_run (k : Nat) (d : Int) :
    score (List.replicate (k + 1) d) + d = 3 * (((k : Int) + 1) * d) := by
  induction k with
  | zero => simp [score]; omega
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, score, ← List.replicate_succ]
    simp only [same, if_true, Int.natCast_succ, Int.add_mul, Int.one_mul] at *
    omega

private theorem potential_run (f : Nat → Int) (d : Int)
    (h : ∀ i, edge (f i) (f (i + 1)) = d) (n : Nat) :
    potential ((List.range' 1 n).map f) = 3 * ((↑(n - 1) : Int) * d) := by
  cases n with
  | zero => simp [potential, edges, score]
  | succ k =>
    rw [potential, edge_run f d h]
    cases k with
    | zero => simp [score]
    | succ k =>
      have hd : (List.replicate (k + 1) d).headD 0 = d := by simp [List.replicate_succ]
      rw [hd, score_run]
      simp

/-- The all-negative identity witnesses the lower leading coefficient 3/2. -/
theorem lower (n m : Nat) (path : Path (negative n) (sorted n) m) : 3 * n ≤ 2 * m + 3 := by
  have bound := path_bound path (negative_valid n)
  have pos : ∀ i, edge (Int.ofNat i) (Int.ofNat (i + 1)) = 1 := by
    intro i
    simp [edge]
  have neg : ∀ i, edge (-Int.ofNat i) (-Int.ofNat (i + 1)) = -1 := by
    intro i
    simp only [edge, Int.ofNat_eq_natCast, Int.natCast_succ]
    split
    · omega
    · split <;> omega
  unfold negative sorted at bound
  rw [List.map_map, potential_run Int.ofNat 1 pos,
      potential_run ((fun x => -x) ∘ Int.ofNat) (-1) neg] at bound
  simp only [Int.mul_one, Int.mul_neg] at bound
  omega

/-- The upper estimate from the signed manuscript, expressed without division.
The absolute coefficient C is chosen before h. For each fixed h, E bounds
the sublinear remainder and the estimate may start at a different size.
This hypothesis must be justified by the sorting construction. -/
def Upper (B : Nat → Nat) : Prop :=
  ∃ C : Nat, ∀ h : Nat, 4 ≤ h → ∃ E : Nat → Nat,
    (∀ m : Nat, 1 ≤ m → ∃ N : Nat, ∀ n : Nat, N ≤ n → m * E n ≤ n) ∧
    (∃ N : Nat, ∀ n : Nat, N ≤ n →
      h * (2 * B n) ≤ h * (3 * n) + C * n + h * E n)

/-- For each k ≥ 1 and all sufficiently large positive n, the ratio
B n / n differs from 3/2 by at most 1/(2k), in integer arithmetic. -/
def TendsToThreeHalves (B : Nat → Nat) : Prop :=
  ∀ k : Nat, 1 ≤ k → ∃ N : Nat, 1 ≤ N ∧ ∀ n : Nat, N ≤ n →
    k * (3 * n) ≤ k * (2 * B n) + n ∧
    k * (2 * B n) ≤ k * (3 * n) + n

/-- The sharp leading coefficient follows conditionally on the uniform
upper estimate and a lower estimate with a constant error. -/
theorem squeeze (B : Nat → Nat) (lo : ∀ n : Nat, 3 * n ≤ 2 * B n + 3)
    (hi : Upper B) : TendsToThreeHalves B := by
  obtain ⟨C, upper⟩ := hi
  intro k hk
  let h := 2 * k * C + 4
  have large : 4 ≤ h := by unfold h; omega
  obtain ⟨E, small, N₁, bound⟩ := upper h large
  obtain ⟨N₂, tiny⟩ := small (2 * k) (by omega)
  refine ⟨max (max N₁ N₂) (k * 3), by omega, ?_⟩
  intro n hn
  constructor
  · have lower := Nat.mul_le_mul_left k (lo n)
    rw [Nat.mul_add] at lower
    omega
  · -- Each error costs at most half the allowed tolerance.
    have first : 2 * k * (C * n) ≤ h * n := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right n (by unfold h; omega)
    have second : 2 * k * (h * E n) ≤ h * n := by
      rw [Nat.mul_left_comm (2 * k) h]
      exact Nat.mul_le_mul_left h (tiny n (by omega))
    have step := Nat.mul_le_mul_left (2 * k) (bound n (by omega))
    rw [Nat.mul_add, Nat.mul_add] at step
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * h by omega)
    have swap (x : Nat) : 2 * h * (k * x) = 2 * k * (h * x) := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm 2 h k, Nat.mul_assoc (2 * k)]
    rw [Nat.mul_add (2 * h) (k * (3 * n)) n, swap, swap, Nat.mul_assoc 2 h n]
    omega

/-- Every permutation of the absolute labels 1,...,n can reach the sorted
stack within the budget B n. This includes the worst-case minimum itself. -/
def Sufficient (B : Nat → Nat) : Prop :=
  ∀ (n : Nat) (xs : List Int), (xs.map Int.natAbs).Perm (List.range' 1 n) →
    ∃ m, m ≤ B n ∧ Path xs (sorted n) m

theorem lower_budget (B : Nat → Nat) (ok : Sufficient B) (n : Nat) :
    3 * n ≤ 2 * B n + 3 := by
  obtain ⟨m, hm, witness⟩ := ok n (negative n) (by rw [negative_labels])
  have := lower n m witness
  omega

/-- For any rational a/b < 3/2, every sufficient budget eventually exceeds
(a/b)n. The threshold 3b is independent of the chosen algorithm. -/
theorem noSmallerSlope (B : Nat → Nat) (ok : Sufficient B) (a b : Nat)
    (below : 2 * a < 3 * b) (n : Nat) (large : 3 * b < n) :
    a * n < b * B n := by
  have h := Nat.mul_le_mul_left b (lower_budget B ok n)
  rw [Nat.mul_add, Nat.mul_left_comm b 3, Nat.mul_left_comm b 2, Nat.mul_comm b 3] at h
  have k := Nat.mul_le_mul_right n (show 2 * a + 1 ≤ 3 * b from below)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc 3] at k
  omega

/-- Conditional only on the coverage of the budget and the upper estimate.
In particular, no separate lower-bound assumption is needed. -/
theorem limit_of_upper (B : Nat → Nat) (ok : Sufficient B) (hi : Upper B) :
    TendsToThreeHalves B :=
  squeeze B (lower_budget B ok) hi

end BurntLimit
