import Std

/-!
Selected finite steps of the regrouping and batching argument.
The decision trees take freshness of a row and its entry coin as hypotheses.
The maps from physical paths to these trees and from states to pattern counts
remain in the paper. All masses below are exact integer counts.
-/

namespace Restart

/-- p = h-1 surviving choices, q = T-1 other numbers. At a fresh entry,
one mark choice blocks the walk whatever the number. At most p unblocked
choices per number remain. A walk may stop early, or choose among arbitrary
disjoint subtrees of histories before examining the next entry.
The two continuation populations need not be the same decision tree. -/
inductive Walk (p q : Nat) : Nat → Nat → Prop
  | stop (m : Nat) : Walk p q m 0
  | mix {m n s t} (x : Walk p q m s) (y : Walk p q n t) :
      Walk p q (m+n) (s+t)
  | fresh {m s t} (rest : Walk p q (p*q*m) s) (first : t ≤ p*m) :
      Walk p q ((p+1)*(q+1)*m) (t+s)

theorem hit {p q m s : Nat} (w : Walk p q m s) :
    (q+1+p)*s ≤ p*m := by
  induction w with
  | stop => simp
  | mix _ _ h₁ h₂ =>
    rw [Nat.mul_add, Nat.mul_add p]
    exact Nat.add_le_add h₁ h₂
  | fresh _ first ih =>
    rw [Nat.mul_add]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ first) ih)
    exact Nat.le_of_eq (by grind)

/-- The looser estimate used in the paper. -/
theorem hit_basic {p q m s : Nat} (w : Walk p q m s) :
    (q+1)*s ≤ (p+1)*m := by
  have x := Nat.mul_le_mul_right s (Nat.le_add_right (q+1) p)
  exact Nat.le_trans (Nat.le_trans x (hit w)) (Nat.mul_le_mul_right m (by omega))

theorem all_walks {p q m : Nat} (xs : List Nat)
    (ok : ∀ s ∈ xs, Walk p q m s) :
    (q+1+p)*xs.sum ≤ xs.length * (p*m) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.sum_cons, Nat.mul_add, List.length_cons, Nat.add_mul xs.length, Nat.one_mul,
        Nat.add_comm (xs.length * _)]
    exact Nat.add_le_add (hit (ok a (by simp))) (ih (fun s hs => ok s (by simp [hs])))

/-- The small groups charge at most four times their number of visits,
and a large group's replacement exceptional count is at most its row count.
The total payments include the initial exceptional count once. -/
inductive Event
  | localRows (visits : Nat)
  | restart (rows : Nat)

def extra : Event → Nat
  | .localRows v => 4*v
  | .restart k => k

inductive Trace : Nat → List Event → Nat → Nat → Prop
  | done (b) : Trace b [] b 0
  | localRows {b b' v xs out paid} (cap : b' ≤ b + 4*v)
      (rest : Trace b' xs out paid) :
      Trace b (.localRows v :: xs) out paid
  | restart {b b' k xs out paid} (cap : b' ≤ k)
      (rest : Trace b' xs out paid) :
      Trace b (.restart k :: xs) out (b+paid)

theorem charge {b xs out paid} (t : Trace b xs out paid) :
    paid + out ≤ b + (xs.map extra).sum := by
  induction t with
  | done => simp
  | localRows cap _ ih => simp only [List.map_cons, List.sum_cons, extra]; omega
  | restart cap _ ih => simp only [List.map_cons, List.sum_cons, extra]; omega

/-- The ordered matching recurrence, after normalising by side^(r-1).
Here u=(a-1)^r, w=s^(r-1), v=r*choose(s,a)*s*D_{r-1}.
The maximum on a grid of side s^i is bounded by 2*v*w^i. -/
theorem grid (u v w : Nat) (f : Nat → Nat) (thin : 2*u ≤ w)
    (one : f 0 ≤ 2*v)
    (step : ∀ i, f (i+1) ≤ u*f i + v*w^(i+1)) (i : Nat) :
    f i ≤ (2*v)*w^i := by
  induction i with
  | zero => simpa
  | succ i ih =>
    apply Nat.le_trans (step i)
    have h := Nat.mul_le_mul_right (v*w^i) thin
    rw [Nat.pow_succ]
    have eq : u*(2*v*w^i) = 2*u*(v*w^i) := by grind
    apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left u ih) _)
    rw [eq]
    apply Nat.le_trans (Nat.add_le_add_right h _)
    exact Nat.le_of_eq (by grind)

/-- The order on the left of the cut turns over. An item x is represented
by its left end, with right end -x. -/
def turn (xs : List Int) := xs.reverse.map fun x => -x

@[simp] theorem turn_involutive (xs : List Int) : turn (turn xs) = xs := by
  simp [turn, List.map_map, Function.comp_def]

/-- At the time of a visit, the unvisited original cut at the output y
has input given by mate y. Its input end occurs once.
Recording uniqueness in the turned part is sufficient. -/
inductive Visit (mate : Int → Int) : List Int → Int → List Int → Prop
  | apply (a b : List Int) (y : Int) (fresh : mate y ∉ turn a) :
      Visit mate (a ++ -y :: mate y :: b) y (y :: (turn a ++ mate y :: b))

theorem split_unique (c : Int) (a b d e : List Int)
    (h : c ∉ a) (k : c ∉ d) (eq : a ++ c :: b = d ++ c :: e) :
    a = d ∧ b = e := by
  induction a generalizing d with
  | nil =>
    cases d with
    | nil => simpa using eq
    | cons x d =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
      exact False.elim (k (by simp [eq.1]))
  | cons x a ih =>
    cases d with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
      exact False.elim (h (by simp [eq.1]))
    | cons y d =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨l,r⟩ := ih d (fun m => h (by simp [m])) (fun m => k (by simp [m])) eq.2
      exact ⟨by rw [l, eq.1], r⟩

theorem undo {mate : Int → Int} {u v w y z}
    (a : Visit mate u y w) (b : Visit mate v z w) :
    u = v ∧ y = z := by
  cases a with
  | apply l r x hx =>
    generalize eq : (y :: (turn l ++ mate y :: r)) = w' at b
    cases b with
    | apply l' r' x' hx' =>
      have pair := List.cons.inj eq
      obtain ⟨rfl, e⟩ := pair
      have s := split_unique (mate y) (turn l) r (turn l') r' hx hx' e
      have left := congrArg turn s.1
      simp only [turn_involutive] at left
      exact ⟨by rw [left, s.2], rfl⟩

/-- Chronology stored in reverse order. -/
inductive Batch (mate : Int → Int) : List Int → List Int → List Int → Prop
  | start (x) : Batch mate x [] x
  | add {x a y w z} (b : Batch mate x a w) (t : Visit mate w y z) :
      Batch mate x (y::a) z

theorem recover {mate : Int → Int} {u v w a b}
    (l : Batch mate u a w) (r : Batch mate v b w) (len : a.length = b.length) :
    u = v ∧ a = b := by
  induction l generalizing v b with
  | start =>
    cases r with
    | start => simp
    | add => simp at len
  | add left step ih =>
    cases r with
    | start => simp at len
    | add right final =>
      obtain ⟨rfl,rfl⟩ := undo step final
      obtain ⟨old,rows⟩ := ih right (by simpa using len)
      exact ⟨old, by rw [rows]⟩

end Restart
