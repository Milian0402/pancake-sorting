import SplitSearch

/-!
A reduction can be checked in smaller parts by storing lists of
children. The 'kept' lemma forces every affordable first flip to appear
in the frontier. The 'excludes' lemma proves the negative test sound.
-/

namespace ExactPancake.Limit
open List
variable {n d s x y k : Nat} {cs p a b : Row}

def allowed (x y z s : Nat) : Bool :=
  if s = 0 then adj x z && !(adj y z) else decide (1 + edge x z ≤ s + edge y z)

def left (x y z s : Nat) :=
  if s = 0 then 0 else s + edge y z - (1 + edge x z)

def frontier (n d x s : Nat) (rev : Row) : Row → List Task
  | [] => []
  | y::ys =>
    let z := ys.headD n
    let tail := frontier n d x s (y::rev) ys
    if allowed x y z s then ((y::rev) ++ ys, d, left x y z s)::tail else tail

theorem layer (n d x s : Nat) (rev p : Row) :
    all n (frontier n d x s rev p) =
      if s = 0 then tight (blocked n d) x n rev p else slack (blocked n d) x n s rev p := by
  induction p generalizing rev with
  | nil => by_cases hs : s = 0 <;> simp [frontier, all, tight, slack, hs]
  | cons y ys ih =>
    have h := ih (y::rev)
    by_cases hs : s = 0
    · simp only [hs, if_pos, frontier, allowed, left, tight] at h ⊢
      split <;> simp [all, ok] at h ⊢ <;> rw [h]
    · simp only [hs, if_false, frontier, allowed, left, slack, decide_eq_true_eq] at h ⊢
      split <;> simp [all, ok] at h ⊢ <;> rw [h]

theorem permitted (x y z s : Nat) (h : 1 + edge x z ≤ s + edge y z) :
    allowed x y z s = true ∧ left x y z s = s + edge y z - (1 + edge x z) := by
  by_cases hs : s = 0
  · subst s
    unfold edge at h ⊢
    simp [allowed, left, adj]
    split at h <;> split at h <;> first | omega | simp_all
  · simp [allowed, left, hs, h]

theorem contains (rev : Row)
    (room : 1 + edge x (b.headD n) ≤ s + edge y (b.headD n)) :
    ((y::(a.reverse ++ rev)) ++ b, d, s + edge y (b.headD n) - (1 + edge x (b.headD n))) ∈
      frontier n d x s rev (a ++ y::b) := by
  induction a generalizing rev with
  | nil =>
    obtain ⟨can,eq⟩ := permitted _ _ _ _ room
    simp only [nil_append, reverse_nil, frontier, can, if_true, eq]
    exact mem_cons_self ..
  | cons t ts ih =>
    have h := ih (t::rev)
    simp only [reverse_cons, append_assoc, singleton_append]
    rw [cons_append, frontier]
    split
    · exact mem_cons_of_mem _ h
    · exact h

/-- A legal move to a state that can still fit the budget must appear
in the checked list. The budget counts one unit per gap plus s. -/
theorem kept (sz : p.length = n) (eq : gaps p n + s = d+1)
    (legal : 2 ≤ k ∧ k ≤ n) (room : gaps (flip p k) n ≤ d) :
    (flip p k, d, d - gaps (flip p k) n) ∈ frontier n d (p.headD n) s [] p := by
  have len : (p.take k).length = k := by simp [sz, Nat.min_eq_left legal.2]
  rcases eq_nil_or_concat (p.take k) with empty | ⟨a,y,pre⟩
  · rw [empty, length_nil] at len; omega
  rw [concat_eq_append] at pre
  rw [pre, length_append, length_singleton] at len
  let b := p.drop k
  have full : (a ++ [y]) ++ b = p := by rw [← pre]; exact take_append_drop ..
  have change := boundary a b y n
  dsimp only at change
  rw [full, len] at change
  have room' : 1 + edge (p.headD n) (b.headD n) ≤ s + edge y (b.headD n) := by omega
  have budget : s + edge y (b.headD n) - (1 + edge (p.headD n) (b.headD n)) =
      d - gaps (flip p k) n := by omega
  have f := contains (a := a) (d := d) [] room'
  have row : a ++ y::b = p := by simpa only [append_assoc, singleton_append] using full
  have turn : flip p k = (y::a.reverse) ++ b := by rw [flip, pre, reverse_append]; rfl
  rw [row, budget, append_nil, ← turn] at f
  exact f

theorem excludes {alt : Row} (eq : gaps p n + s = d)
    (h : blocked n d p s = true) (ha : Solves n p alt) :
    d < alt.length := by
  induction d generalizing p s alt with
  | zero => simp [blocked] at h
  | succ d ih =>
    rw [blocked] at h
    split at h
    · contradiction
    rename_i le
    rw [← layer] at h
    cases alt with
    | nil =>
      have e : p = range n := ha.2
      rw [e, gaps_sorted] at eq
      omega
    | cons k ks =>
      have ok := ha.1 k (mem_cons_self ..)
      have tail : Solves n (flip p k) ks :=
        ⟨fun i hi => ha.1 i (mem_cons_of_mem k hi), ha.2⟩
      by_cases over : d < ks.length
      · exact Nat.succ_lt_succ over
      have sz : p.length = n := by rw [← play_length p (k::ks), ha.2, length_range]
      have room := Nat.le_trans (lower tail.2) (Nat.le_of_not_gt over)
      have hit := List.all_eq_true.mp h _ (kept sz eq ok room)
      exact Nat.succ_lt_succ (ih (Nat.add_sub_of_le room) hit tail)

end ExactPancake.Limit
