import Lean

/-!
# An exact solver for unsigned pancake sorting

This file uses Lean's standard library. The labels are 0 through n−1,
top first. A move reverses a prefix of length 2 through n. All proofs
below are checked by the kernel. No search tables or external solver
are needed. The search terminates, but its worst-case cost can be large.

Checked with Lean 4.30.0-rc2. Examples from a shell with that toolchain

    lean ExactPancake.lean
    lean --run ExactPancake.lean 5 9 8 2 11 3 12 4 10 1 0 7 6
    lean --run ExactPancake.lean --batch
    lean --run ExactPancake.lean --verify

In batch mode send one space-separated stack per line. Each output
line is a shortest list of prefix lengths, or null for a malformed
stack. A blank input line denotes the empty stack. In --verify mode,
each input is a stack and proposed word separated by |. The answer
is true exactly for a valid stack and shortest word. For example,
1 0 | 2 is accepted.

The gap bound follows the same sentinel argument as the one in
proof85/lean/Direct/StrideBound.lean. It is included here to make
verification independent of the large worst-case proof.
-/

namespace ExactPancake
open List
abbrev Row := List Nat
variable {n d k : Nat} {p q cs : Row}

def flip (p : Row) (k : Nat) := (p.take k).reverse ++ p.drop k
def play (p cs : Row) := cs.foldl flip p
def Legal (n : Nat) (cs : Row) := ∀ k ∈ cs, 2 ≤ k ∧ k ≤ n
def Solves (n : Nat) (p cs : Row) := Legal n cs ∧ play p cs = range n
def Shortest (n : Nat) (p cs : Row) :=
  Solves n p cs ∧ ∀ alt, Solves n p alt → cs.length ≤ alt.length

instance (n : Nat) (p cs : Row) : Decidable (Solves n p cs) := by
  unfold Solves Legal
  infer_instance

/-! ## A finite search limit for every permutation -/

theorem frame (h : Legal p.length cs) (q : Row) :
    play (p ++ q) cs = play p cs ++ q := by
  induction cs generalizing p with
  | nil => rfl
  | cons k ks ih =>
    have le := (h k (mem_cons_self ..)).2
    have eq : flip (p ++ q) k = flip p k ++ q := by
      simp only [flip, take_append_of_le_length le, drop_append_of_le_length le, append_assoc]
    have sz : (flip p k).length = p.length := by simp [flip]; omega
    change play (flip (p ++ q) k) ks = play (flip p k) ks ++ q
    rw [eq, ih]
    rw [sz]
    exact fun i hi => h i (mem_cons_of_mem k hi)

/-- Move the current maximum to the top, then to the bottom. -/
theorem finite_limit (pm : p.Perm (range n)) :
    ∃ cs, Solves n p cs ∧ cs.length ≤ 2*n := by
  induction n generalizing p with
  | zero =>
    have e : p = [] := pm.eq_nil
    subst p
    exact ⟨[], ⟨by simp [Legal], rfl⟩, Nat.zero_le _⟩
  | succ n ih =>
    by_cases zero : n = 0
    · subst n
      have e : p = [0] := by simpa using pm
      subst p
      exact ⟨[], ⟨by simp [Legal], rfl⟩, Nat.zero_le _⟩
    obtain ⟨l,r,rfl⟩ := mem_iff_append.mp
      (pm.symm.subset (mem_range.mpr (Nat.lt_succ_self n)))
    have sz := pm.length_eq
    simp only [length_append, length_cons, length_range] at sz
    rw [range_succ] at pm
    have both : (n :: (l ++ r)).Perm (n :: range n) :=
      perm_middle.symm.trans (pm.trans perm_append_comm)
    have prev : (r.reverse ++ l).Perm (range n) :=
      ((reverse_perm r).append_right l).trans (perm_append_comm.trans both.cons_inv)
    obtain ⟨ks, ⟨ok, done⟩, len⟩ := ih prev
    obtain ⟨before, cost, leg, top⟩ :
        ∃ before : Row, before.length ≤ 1 ∧ Legal (n+1) before ∧
        play (l ++ n::r) before = n :: (l.reverse ++ r) := by
      by_cases empty : l = []
      · subst l
        exact ⟨[], by simp, by simp [Legal], rfl⟩
      have pos : 0 < l.length := by simp [List.length_pos_iff, empty]
      refine ⟨[(l ++ [n]).length], by simp, ?_, ?_⟩
      · simp [Legal]
        omega
      · rw [append_cons]
        change flip ((l ++ [n]) ++ r) (l ++ [n]).length = _
        unfold flip
        rw [take_left, drop_left]
        simp
    have put : flip (n :: (l.reverse ++ r)) (n+1) = (r.reverse ++ l) ++ [n] := by
      have e : (n :: (l.reverse ++ r)).length = n+1 := by simp; omega
      unfold flip
      rw [take_of_length_le (Nat.le_of_eq e), drop_eq_nil_of_le (Nat.le_of_eq e)]
      simp
    refine ⟨before ++ (n+1)::ks, ⟨?_, ?_⟩, ?_⟩
    · intro k hk
      rcases mem_append.mp hk with hl|hr
      · exact leg k hl
      rcases mem_cons.mp hr with rfl|hm
      · omega
      have := ok k hm
      omega
    · have h : Legal (r.reverse ++ l).length ks := by
        rw [prev.length_eq, length_range]
        exact ok
      rw [play, foldl_append]
      change play (flip (play (l ++ n::r) before) (n+1)) ks = _
      rw [top, put, frame h, done, range_succ]
    · rw [length_append, length_cons]
      omega

/-! ## A lower bound for pruning -/

def edge (x y : Nat) := if x+1 = y ∨ y+1 = x then 0 else 1

def inside : Row → Nat
  | [] => 0
  | [_] => 0
  | x::y::xs => edge x y + inside (y::xs)

/-- Count nonconsecutive neighbors, including the bottom against n. -/
def gaps (p : Row) (n : Nat) := inside (p ++ [n])

theorem gaps_cons (x : Nat) (p : Row) (n : Nat) :
    gaps (x::p) n = edge x (p.headD n) + gaps p n := by cases p <;> rfl

theorem gaps_append (p q : Row) (z : Nat) :
    gaps (p++q) z = gaps p (q.headD z) + gaps q z := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons x p ih =>
    rw [cons_append, gaps_cons, gaps_cons, ih, Nat.add_assoc]
    cases p <;> rfl

theorem gaps_reverse (p : Row) (x : Nat) : gaps p.reverse x = inside (x::p) := by
  induction p generalizing x with
  | nil => rfl
  | cons y p ih =>
    have e : edge y x = edge x y := by simp [edge, or_comm]
    rw [reverse_cons, gaps_append, inside]
    change gaps p.reverse y + edge y x = _
    rw [Nat.add_comm]
    rw [ih, e]

theorem flip_bound (p : Row) (k n : Nat) :
    gaps p n ≤ gaps (flip p k) n + 1 := by
  let a := p.take k
  let b := p.drop k
  have split : gaps p n = gaps a (b.headD n) + gaps b n := by
    rw [← gaps_append, show a ++ b = p from take_append_drop ..]
  have rev : inside a.reverse = inside a := by
    cases a with
    | nil => rfl
    | cons x xs => rw [reverse_cons]; exact gaps_reverse xs x
  have h : gaps a (b.headD n) ≤ inside a + 1 := by
    have hh := gaps_reverse a.reverse (b.headD n)
    rw [reverse_reverse] at hh
    rw [hh, ← rev]
    cases a.reverse with
    | nil => simp [inside]
    | cons x xs => rw [inside]; unfold edge; split <;> omega
  change gaps p n ≤ gaps (a.reverse ++ b) n + 1
  rw [split, gaps_append, gaps_reverse]
  generalize a = xs at h ⊢
  cases xs with
  | nil => simp [inside, gaps] at *
  | cons x q => rw [inside]; omega

theorem gaps_sorted (n : Nat) : gaps (range n) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [range_succ, gaps_append]
    change gaps (range n) n + gaps [n] (n+1) = 0
    rw [ih, gaps_cons]
    simp [edge, gaps, inside]

theorem lower (h : play p cs = range n) : gaps p n ≤ cs.length := by
  induction cs generalizing p with
  | nil => change p = range n at h; rw [h, gaps_sorted]; exact Nat.zero_le _
  | cons k ks ih =>
    have := ih (p := flip p k) h
    have := flip_bound p k n
    rw [length_cons]
    omega


/-! ## Exact depth-limited search

Search every legal first cut. A branch is discarded only when one flip
per remaining gap would already exceed the budget.
-/

/-- A reversal changes only the edge at the cut. In the case
p = a ++ [y] ++ b, the cut is just after y. -/
theorem boundary (a b : Row) (y n : Nat) :
    let p := (a ++ [y]) ++ b
    gaps (flip p (a.length+1)) n + edge y (b.headD n) =
      gaps p n + edge (p.headD n) (b.headD n) := by
  dsimp only
  have turn : flip ((a ++ [y]) ++ b) (a.length+1) = (a ++ [y]).reverse ++ b := by
    have len : a.length+1 = (a ++ [y]).length := by simp
    rw [len, flip, take_left, drop_left]
  have add : gaps (a ++ [y]) (b.headD n) = inside (a ++ [y]) + edge y (b.headD n) := by
    rw [gaps_append]
    rfl
  have rev : inside (b.headD n :: (a ++ [y])) =
      edge (((a ++ [y]) ++ b).headD n) (b.headD n) + inside (a ++ [y]) := by
    have sym (x z : Nat) : edge x z = edge z x := by simp [edge, or_comm]
    cases a with
    | nil => exact congrArg (· + 0) (sym (b.headD n) y)
    | cons x xs =>
      simp only [cons_append, inside, headD_cons]
      rw [sym (b.headD n) x]
  rw [turn, gaps_append, gaps_reverse, gaps_append (a ++ [y]), add, rev]
  omega

/-- One scan, before allocating any child stacks. Here x is the original
top, i is the current cut length, and d is the budget after one move. -/
def cuts (x n g d i : Nat) : Row → List (Nat × Nat)
  | [] => []
  | y::ys =>
    let z := ys.headD n
    let rest := cuts x n g d (i+1) ys
    if 2 ≤ i ∧ i ≤ n ∧ g + edge x z ≤ d + edge y z then
      (i, g + edge x z - edge y z)::rest
    else rest

theorem cuts_legal {x g i : Nat} {e : Nat × Nat} (h : e ∈ cuts x n g d i p) :
    2 ≤ e.1 ∧ e.1 ≤ n := by
  induction p generalizing i with
  | nil => simp [cuts] at h
  | cons y ys ih =>
    simp only [cuts] at h
    split at h
    · rename_i ok
      rcases mem_cons.mp h with rfl | hm
      · exact ⟨ok.1, ok.2.1⟩
      · exact ih hm
    · exact ih h

theorem scan_keeps {x g y i : Nat} {a b : Row}
    (len : i + a.length = k) (legal : 2 ≤ k ∧ k ≤ n)
    (room : g + edge x (b.headD n) ≤ d + edge y (b.headD n)) :
    (k, g + edge x (b.headD n) - edge y (b.headD n)) ∈ cuts x n g d i (a ++ y::b) := by
  induction a generalizing i with
  | nil =>
    simp only [length_nil, Nat.add_zero] at len
    subst i
    rw [nil_append, cuts, if_pos ⟨legal.1, legal.2, room⟩]
    exact mem_cons_self ..
  | cons z zs ih =>
    have tail := ih (i := i+1) (by rw [length_cons] at len; omega)
    rw [cons_append, cuts]
    split
    · exact mem_cons_of_mem _ tail
    · exact tail

theorem cuts_complete (sz : p.length = n) (legal : 2 ≤ k ∧ k ≤ n)
    (room : gaps (flip p k) n ≤ d) :
    (k, gaps (flip p k) n) ∈ cuts (p.headD n) n (gaps p n) d 1 p := by
  have len : (p.take k).length = k := by simp [sz, Nat.min_eq_left legal.2]
  rcases eq_nil_or_concat (p.take k) with empty | ⟨a,y,pre⟩
  · rw [empty, length_nil] at len; omega
  rw [concat_eq_append] at pre
  rw [pre, length_append, length_singleton] at len
  let b := p.drop k
  have eq : (a ++ [y]) ++ b = p := by rw [← pre]; exact take_append_drop ..
  have change := boundary a b y n
  dsimp only at change
  rw [eq, len] at change
  have cost : gaps p n + edge (p.headD n) (b.headD n) ≤ d + edge y (b.headD n) := by omega
  have keep := scan_keeps (a := a) (i := 1) (by omega) legal cost
  have delta : gaps p n + edge (p.headD n) (b.headD n) - edge y (b.headD n) =
      gaps (flip p k) n := by omega
  rw [append_cons, eq, delta] at keep
  exact keep

theorem play_length (p cs : Row) : (play p cs).length = p.length := by
  induction cs generalizing p with
  | nil => rfl
  | cons k ks ih =>
    change (play (flip p k) ks).length = _
    rw [ih]
    simp [flip]
    omega

/-- Accumulate the reversed prefix directly onto the unchanged suffix. -/
def reverseInto : Nat → Row → Row → Row
  | 0, _, out => out
  | _+1, [], out => out
  | k+1, x::xs, out => reverseInto k xs (x::out)

theorem reverseInto_spec (k : Nat) (p out : Row) :
    reverseInto k p out = (p.take k).reverse ++ out := by
  induction k generalizing p out with
  | zero => simp [reverseInto]
  | succ k ih =>
    cases p with
    | nil => simp [reverseInto]
    | cons x xs =>
      rw [reverseInto, ih]
      simp

def turn (p : Row) (k : Nat) := reverseInto k p (p.drop k)

@[simp] theorem turn_eq (p : Row) (k : Nat) : turn p k = flip p k :=
  reverseInto_spec k p (p.drop k)

/-- Pass the updated count along the edge, so no child has to rescan
its stack to compute gaps. The sortedness test still uses the full row. -/
def visit (n : Nat) (p : Row) (g : Nat) : Nat → Option Row
  | 0 => if p = range n then some [] else none
  | d+1 =>
      if g = 0 ∧ p = range n then some []
      else if d+1 < g then none
      else (cuts (p.headD n) n g d 1 p).findSome? fun step =>
        (visit n (turn p step.1) step.2 d).map (step.1 :: ·)

def search (n : Nat) (p : Row) (d : Nat) := visit n p (gaps p n) d

theorem visit_sound {g : Nat} (h : visit n p g d = some cs) :
    Solves n p cs ∧ cs.length ≤ d := by
  induction d generalizing p cs g with
  | zero =>
    rw [visit] at h
    split at h
    · rename_i e; cases h
      exact ⟨⟨by simp [Legal], e⟩, Nat.zero_le _⟩
    · contradiction
  | succ d ih =>
    rw [visit] at h
    split at h
    · rename_i e; cases h
      exact ⟨⟨by simp [Legal], e.2⟩, Nat.zero_le _⟩
    split at h
    · contradiction
    obtain ⟨k, hk, step⟩ := exists_of_findSome?_eq_some h
    have := cuts_legal hk
    obtain ⟨xs, ok, rfl⟩ := Option.map_eq_some_iff.mp step
    rw [turn_eq] at ok
    obtain ⟨⟨leg, done⟩, size⟩ := ih ok
    refine ⟨⟨?_, done⟩, Nat.succ_le_succ size⟩
    intro i hi
    rcases mem_cons.mp hi with rfl | hm
    · omega
    · exact leg i hm

theorem found (h : search n p d = some cs) :
    Solves n p cs ∧ cs.length ≤ d := visit_sound h

theorem excluded (h : search n p d = none) (sol : Solves n p cs) :
    d < cs.length := by
  unfold search at h
  induction d generalizing p cs with
  | zero =>
    cases cs with
    | nil =>
      have e : p = range n := sol.2
      simp [visit, e] at h
    | cons => simp
  | succ d ih =>
    rw [visit] at h
    split at h
    · contradiction
    rename_i ne
    split at h
    · exact Nat.lt_of_lt_of_le (by assumption) (lower sol.2)
    cases cs with
    | nil =>
      have eq : p = range n := sol.2
      exact False.elim (ne ⟨by rw [eq, gaps_sorted], eq⟩)
    | cons k ks =>
      have ok := sol.1 k (mem_cons_self ..)
      have tail : Solves n (flip p k) ks :=
        ⟨fun i hi => sol.1 i (mem_cons_of_mem k hi), sol.2⟩
      by_cases over : d < ks.length
      · exact Nat.succ_lt_succ over
      have sz : p.length = n := by rw [← play_length p (k::ks), sol.2, length_range]
      have room := Nat.le_trans (lower tail.2) (Nat.le_of_not_gt over)
      have step := findSome?_eq_none_iff.mp h _ (cuts_complete sz ok room)
      have fail : search n (flip p k) d = none := by simpa [search] using step
      exact Nat.succ_lt_succ (ih fail tail)

/-- Start at the gap lower bound. Success at the first viable budget
provides an optimal word. The parameter counts the extra moves tested. -/
def deepen (n : Nat) (p : Row) : Nat → Option Row
  | 0 => search n p (gaps p n)
  | d+1 => match deepen n p d with
    | some cs => some cs
    | none => search n p (gaps p n + d + 1)

theorem deepen_excluded (h : deepen n p d = none) (sol : Solves n p cs) :
    gaps p n + d < cs.length := by
  apply excluded _ sol
  cases d with
  | zero => exact h
  | succ d =>
    rw [deepen] at h
    split at h
    · contradiction
    · exact h

theorem deepen_optimal (h : deepen n p d = some cs) :
    Shortest n p cs ∧ cs.length ≤ gaps p n + d := by
  induction d with
  | zero =>
    obtain ⟨ok, len⟩ := found (d := gaps p n) h
    exact ⟨⟨ok, fun alt other => Nat.le_trans len (lower other.2)⟩, len⟩
  | succ d ih =>
    rw [deepen] at h
    split at h
    · rename_i _ eq
      cases h
      obtain ⟨ok, len⟩ := ih eq
      exact ⟨ok, Nat.le_succ_of_le len⟩
    · rename_i fail
      obtain ⟨ok, len⟩ := found h
      exact ⟨⟨ok, fun _ other => Nat.le_trans len (deepen_excluded fail other)⟩, len⟩

/-- A checked search using only the ordinary pancake problem.
The result is none precisely for invalid permutations. -/
def optimal (p : Row) : Option Row :=
  if p.Perm (range p.length) then deepen p.length p (2*p.length - gaps p p.length) else none

theorem optimal_spec (pm : p.Perm (range p.length)) :
    ∃ cs, optimal p = some cs ∧ Shortest p.length p cs := by
  rw [optimal, if_pos pm]
  cases h : deepen p.length p (2*p.length - gaps p p.length) with
  | none =>
    obtain ⟨ks, good, le⟩ := finite_limit pm
    have := deepen_excluded h good
    omega
  | some cs => exact ⟨cs, rfl, (deepen_optimal h).1⟩

theorem rejects_iff : optimal p = none ↔ ¬p.Perm (range p.length) := by
  constructor
  · intro no pm
    obtain ⟨cs, h, _⟩ := optimal_spec pm
    rw [no] at h
    contradiction
  · intro bad
    exact if_neg bad

/-- The strongest possible pointwise comparison. The exact solver wins
strictly if and only if a better word exists. Otherwise it ties. -/
theorem strict_iff (pm : p.Perm (range p.length)) :
    ∃ cs, optimal p = some cs ∧ Solves p.length p cs ∧
      ∀ prev, Solves p.length p prev →
        cs.length ≤ prev.length ∧
        (cs.length < prev.length ↔ ∃ alt, Solves p.length p alt ∧ alt.length < prev.length) ∧
        (cs.length = prev.length ↔ Shortest p.length p prev) := by
  obtain ⟨cs, run, done, best⟩ := optimal_spec pm
  refine ⟨cs, run, done, fun prev ok => ⟨best prev ok, ?_, ?_⟩⟩
  · exact ⟨fun lt => ⟨cs, done, lt⟩, fun ⟨alt, works, lt⟩ =>
      Nat.lt_of_le_of_lt (best alt works) lt⟩
  · exact ⟨fun eq => ⟨ok, fun alt works => eq ▸ best alt works⟩, fun shortest =>
      Nat.le_antisymm (best prev ok) (shortest.2 cs done)⟩

/-- Check a proposed solution without rerunning the positive search. -/
def verifyShortest (n : Nat) (p cs : Row) : Bool :=
  decide (Solves n p cs) && (cs.isEmpty || (search n p (cs.length - 1)).isNone)

theorem verify_iff : verifyShortest n p cs = true ↔ Shortest n p cs := by
  rw [verifyShortest, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      List.isEmpty_iff, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨ok, h⟩
    refine ⟨ok, fun alt works => ?_⟩
    rcases h with rfl|fail
    · exact Nat.zero_le _
    · have := excluded fail works; omega
  · rintro ⟨ok, best⟩
    refine ⟨ok, ?_⟩
    by_cases empty : cs = []
    · exact Or.inl empty
    right
    cases h : search n p (cs.length - 1) with
    | none => rfl
    | some alt =>
      obtain ⟨works, size⟩ := found h
      have := best alt works
      have pos : 0 < cs.length := List.length_pos_iff.mpr empty
      omega


/-- An untrusted proposal is acceptable exactly when the input is valid
and the word has minimum length. -/
def accepts (p cs : Row) : Bool :=
  decide (p.Perm (range p.length)) && verifyShortest p.length p cs

theorem accepts_iff : accepts p cs = true ↔
    p.Perm (range p.length) ∧ Shortest p.length p cs := by
  rw [accepts, Bool.and_eq_true, decide_eq_true_eq, verify_iff]

/-- An external proposal may come from any source. A failed check
falls back to the standalone search. -/
def certified (p proposal : Row) : Option Row :=
  if accepts p proposal then some proposal else optimal p

theorem certified_spec (pm : p.Perm (range p.length)) (proposal : Row) :
    ∃ cs, certified p proposal = some cs ∧ Shortest p.length p cs := by
  unfold certified
  split
  · rename_i h
    exact ⟨proposal, rfl, (accepts_iff.mp h).2⟩
  · exact optimal_spec pm

theorem certified_rejects (bad : ¬p.Perm (range p.length)) (proposal : Row) :
    certified p proposal = none := by
  simp [certified, accepts_iff, bad, rejects_iff.mpr bad]

/-! ## Examples checked by reduction in Lean's kernel -/

/-- Even among unsorted inputs a strict win need not exist.
[1, 0] takes exactly one move. -/
theorem one_flip_is_best : Shortest 2 [1,0] [2] := by
  apply verify_iff.mp
  decide +kernel

theorem no_strict_win : ¬∃ cs, Solves 2 [1,0] cs ∧ cs.length < 1 := by
  rintro ⟨cs,ok,h⟩
  exact Nat.not_lt_of_ge (one_flip_is_best.2 cs ok) h

def sample : Row := [5,9,8,2,11,3,12,4,10,1,0,7,6]
def oldWord : Row := [7,2,3,8,13,11,2,9,7,5,7,13,9,13]
def fastWord : Row := [7,13,5,7,2,11,12,10,5,11,9,11]
def shortestWord : Row := [12,9,2,5,11,5,7,9,10,13,7]

/-- These words are checked directly. Their provenance from particular
implementations is an experimental observation, outside this theorem. -/
theorem sample_lengths :
    sample.Perm (range 13) ∧
    Solves 13 sample oldWord ∧ oldWord.length = 14 ∧
    Solves 13 sample fastWord ∧ fastWord.length = 12 ∧
    Shortest 13 sample shortestWord ∧ shortestWord.length = 11 := by
  rw [← verify_iff]
  decide +kernel

theorem sample_run : optimal sample = some shortestWord := by
  decide +kernel

open Lean in
run_elab do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[`ExactPancake.optimal_spec,
                `ExactPancake.rejects_iff,
                `ExactPancake.strict_iff,
                `ExactPancake.verify_iff,
                `ExactPancake.accepts_iff,
                `ExactPancake.certified_spec,
                `ExactPancake.certified_rejects,
                `ExactPancake.no_strict_win,
                `ExactPancake.sample_lengths,
                `ExactPancake.sample_run] do
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"

end ExactPancake

private def parseRow (line : String) : Option (List Nat) :=
  ((line.trimAscii.toString.splitOn " ").filter (· != "")).mapM String.toNat?

private def checkLine (line : String) : Bool :=
  match line.splitOn "|" with
  | [left, right] =>
    match parseRow left, parseRow right with
    | some p, some cs => ExactPancake.accepts p cs
    | _, _ => false
  | _ => false

private def batch (verify : Bool) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if verify then
      output.putStrLn (toString (checkLine line))
    else
      let answer := (parseRow line).bind ExactPancake.optimal
      output.putStrLn ((answer.map toString).getD "null")
    output.flush

def main (args : List String) : IO Unit := do
  if args == ["--batch"] then return ← batch false
  if args == ["--verify"] then return ← batch true
  let some stack := args.mapM String.toNat?
    | throw (IO.userError "Expected nonnegative integers, top first.")
  let some cs := ExactPancake.optimal stack
    | throw (IO.userError "Use each integer from 0 to n−1 once.")
  IO.println s!"Minimum flips = {cs.length}"
  IO.println s!"Prefix lengths = {cs}"
