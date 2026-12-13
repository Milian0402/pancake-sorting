import Direct
/-!
Optional input from any search engine. Shorter proposals must still replay
successfully. If none meets the cap, the constructive solver supplies one.
-/
namespace Pancakes.Direct
open List
variable {p cs ks : Row} {words : List Row}

def Sorts (p cs : Row) : Prop :=
  (∀ k ∈ cs, 2 ≤ k ∧ k ≤ p.length) ∧ play p cs = range p.length

instance (p cs : Row) : Decidable (Sorts p cs) := by unfold Sorts;infer_instance

def limit (p : Row) : Option Row → Nat
  | none => cap p.length
  | some cs => cs.length

/-- Check only candidates that could still improve the answer. -/
def choose (p : Row) : List Row → Option Row
  | [] => none
  | cs::rest =>
    let best := choose p rest
    if cs.length ≤ limit p best ∧ Sorts p cs then some cs else best

theorem limit_le (p : Row) (words : List Row) : limit p (choose p words) ≤ cap p.length := by
  induction words with
  | nil => exact Nat.le_refl _
  | cons cs words ih =>
    rw [choose]
    split
    · rename_i h;exact Nat.le_trans h.1 ih
    · exact ih

theorem selected (h : choose p words = some cs) : Sorts p cs := by
  induction words with
  | nil => contradiction
  | cons x xs ih =>
    rw [choose] at h
    split at h
    · rename_i g
      cases h
      exact g.2
    · exact ih h

theorem dominates (h : cs ∈ words) (ok : Sorts p cs) :
    limit p (choose p words) ≤ cs.length := by
  induction words with
  | nil => contradiction
  | cons x xs ih =>
    rw [choose]
    split
    · rename_i test
      rcases mem_cons.mp h with rfl|post
      · exact Nat.le_refl _
      · exact Nat.le_trans test.1 (ih post)
    · rename_i test
      rcases mem_cons.mp h with rfl|post
      · exact Nat.le_of_not_gt (fun lt => test ⟨Nat.le_of_lt lt,ok⟩)
      · exact ih post

/-- The fallback is evaluated only if every supplied proposal fails a
replay or misses the bound. -/
def best (p : Row) (valid : p.Perm (range p.length)) (words : List Row) : Row :=
  match choose p words with
  | some cs => cs
  | none => solve p valid

theorem best_correct (p : Row) (valid : p.Perm (range p.length)) (words : List Row) :
    let cs := best p valid words
    cs.length ≤ cap p.length ∧ Sorts p cs ∧
      ∀ alt ∈ words, Sorts p alt → cs.length ≤ alt.length := by
  have bound := limit_le p words
  have h : (best p valid words).length ≤ limit p (choose p words) ∧
      Sorts p (best p valid words) := by
    unfold best
    cases t : choose p words with
    | none => exact solve_correct p valid
    | some cs => exact ⟨Nat.le_refl _,selected t⟩
  exact ⟨Nat.le_trans h.1 bound,h.2,fun _ m good => Nat.le_trans h.1 (dominates m good)⟩

def runWith (p : Row) (words : List Row) : Option Row :=
  if eq : p.mergeSort = range p.length then
    some (best p (by rw [← eq];exact (mergeSort_perm ..).symm) words)
  else none

theorem runWith_correct (p : Row) (valid : p.Perm (range p.length)) (words : List Row) :
    ∃ cs, runWith p words = some cs ∧ cs.length ≤ cap p.length ∧ Sorts p cs ∧
      ∀ alt ∈ words, Sorts p alt → cs.length ≤ alt.length := by
  obtain ⟨_,hr,_⟩ := run_correct p valid
  have eq : p.mergeSort = range p.length := by
    by_cases ne : p.mergeSort = range p.length
    · exact ne
    · simp [run,ne] at hr
  exact ⟨best p valid words,by simp [runWith,eq],best_correct p valid words⟩

theorem cap_improved (n : Nat) : cap n ≤ Boost.improved Boost.pathCount n := Nat.min_le_right _ _

/-- An integer inequality for every positive stack size. -/
theorem cap_slope (n : Nat) (hn : 1 ≤ n) :
    5*Boost.span Boost.pathCount*cap n + (16*Boost.pathCount+15) ≤
      (8*Boost.span Boost.pathCount-1)*n := by
  have le := cap_improved n
  unfold Boost.improved Boost.rounds Boost.span Boost.pathCount at le
  unfold Boost.span Boost.pathCount
  omega

theorem strict_slope :
    5 * (8*Boost.span Boost.pathCount-1) < 8 * (5*Boost.span Boost.pathCount) := by decide

/-- The uniform estimate, including the empty stack via natural subtraction. -/
theorem cap_uniform (n : Nat) : cap n ≤ (8*n-4)/5 := by
  have h := cap_improved n
  unfold Boost.improved at h
  omega

theorem cap_previous (n : Nat) : cap n ≤ (13*n+6)/8 := by have := cap_uniform n;omega

theorem cap_strict (n : Nat) (hn : 1 ≤ n) : cap n < (13*n+6)/8 := by
  have := cap_uniform n
  omega

theorem cap_integer (n : Nat) (hn : 1 ≤ n) : cap n < 13*n/8 := by
  have := cap_uniform n
  if big : 16 ≤ n then omega
  else
    have low : cap n ≤ Seeds.target n := Nat.min_le_left _ _
    unfold Seeds.target at low
    (repeat' split at low) <;> omega

theorem cap_below (n : Nat) (hn : 1 ≤ n) : 8*cap n < 13*n := by
  have := cap_uniform n
  omega

theorem cap_gain (n : Nat) : cap n + 1 ≤ (21*n+22)/13 := by
  have := cap_uniform n
  omega

theorem cap_tighter (n : Nat) : cap n ≤ (21*n+9)/13 := by
  have := cap_uniform n
  omega

theorem cap_stronger (n : Nat) (hn : 1 ≤ n) : cap n < (21*n+9)/13 := by
  have := cap_uniform n
  omega

/-- The comparison uses only arithmetic on the proposed expression.
No assumption about the earlier experimental algorithm is needed. -/
theorem cap_experimental (n : Nat) : cap n ≤ (21*n-10)/13 := by
  have := cap_uniform n
  if hn : 11 ≤ n then omega
  else
    have low : cap n ≤ Seeds.target n := Nat.min_le_left _ _
    unfold Seeds.target at low
    (repeat' split at low) <;> omega

theorem cap_experimental_strict (n : Nat) (hn : 59 ≤ n) :
    cap n < (21*n-10)/13 := by
  have := cap_uniform n
  if h : 63 ≤ n then omega
  else
    have : n=59 ∨ n=60 ∨ n=61 ∨ n=62 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide


#print axioms cap_slope
#print axioms dominates
#print axioms best_correct
#print axioms runWith_correct
end Pancakes.Direct
