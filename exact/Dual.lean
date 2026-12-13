import SplitProof

/-!
For a permutation and its inverse, a sorting word for either one can be
read backwards to sort the other. We use that option at selected branches
to shorten the calculation. Each change of direction is checked here.
-/
namespace ExactPancake.Limit
open List
variable {n d s k : Nat} {cs p q : Row} {t : Task} {u v : List Task}

def Bad (n : Nat) (t : Task) : Prop :=
  gaps t.1 n + t.2.2 = t.2.1 → ∀ alt, Solves n t.1 alt → t.2.1 < alt.length

def Closed (n : Nat) (ts : List Task) := ∀ j ∈ ts, Bad n j

theorem from_all (h : all n u = true) : Closed n u := by
  intro t ht eq alt ok
  exact excludes eq (List.all_eq_true.mp h t ht) ok

theorem alone (h : Bad n t) : Closed n [t] := by
  intro r hr
  have eq := List.mem_singleton.mp hr
  subst r
  exact h

theorem only (h : Closed n [t]) : Bad n t := h t (mem_cons_self ..)

theorem together (a : Closed n u) (b : Closed n v) : Closed n (u ++ v) := by
  intro x hx
  rcases mem_append.mp hx with l|r
  · exact a x l
  · exact b x r

/-- Each listed child is itself hard enough. The equality forces
coverage of every first flip within budget. -/
theorem grow {kids : List Task} (h : s ≤ d)
    (e : frontier n d (p.headD n) s [] p = kids) (kidsBad : Closed n kids) :
    Bad n (p,d+1,s) := by
  intro eq alt ha
  change gaps p n + s = d+1 at eq
  change Solves n p alt at ha
  change d+1 < alt.length
  rw [← e] at kidsBad
  cases alt with
  | nil =>
    have sorted : p = range n := ha.2
    rw [sorted, gaps_sorted] at eq
    omega
  | cons k ks =>
    have legal := ha.1 k (mem_cons_self ..)
    have tail : Solves n (flip p k) ks :=
      ⟨fun i hi => ha.1 i (mem_cons_of_mem k hi), ha.2⟩
    by_cases over : d < ks.length
    · exact Nat.succ_lt_succ over
    have sz : p.length = n := by rw [← play_length p (k::ks), ha.2, length_range]
    have room := Nat.le_trans (lower tail.2) (Nat.le_of_not_gt over)
    have hit := kidsBad _ (kept sz eq legal room)
    exact Nat.succ_lt_succ (hit (Nat.add_sub_of_le room) ks tail)

theorem twice (p : Row) (k : Nat) : flip (flip p k) k = p := by
  by_cases le : k ≤ p.length
  · have eq : (p.take k).reverse.length = k := by simp [Nat.min_eq_left le]
    have aux (a b : Row) (h : a.length = k) : flip (a ++ b) k = a.reverse ++ b := by
      rw [flip, ← h, take_left, drop_left]
    have h := aux (p.take k).reverse (p.drop k) eq
    rw [reverse_reverse, take_append_drop] at h
    exact h
  · have hi := Nat.le_of_not_ge le
    unfold flip
    have hi' : p.reverse.length ≤ k := by simpa using hi
    simp [take_of_length_le hi, drop_eq_nil_of_le hi,
      take_of_length_le hi', drop_eq_nil_of_le hi']

theorem undo (p ks : Row) : play (play p ks) ks.reverse = p := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih =>
    rw [reverse_cons, play, foldl_append]
    change flip (play (play (flip p k) ks) ks.reverse) k = p
    rw [ih, twice]

theorem map_play (p ks : Row) (f : Nat → Nat) :
    play (p.map f) ks = (play p ks).map f := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih =>
    have h : flip (p.map f) k = (flip p k).map f := by
      simp [flip, map_take, map_drop]
    change play (flip (p.map f) k) ks = (play (flip p k) ks).map f
    rw [h, ih]

def label (q : Row) (i : Nat) := q[i]?.getD 0

/-- Apply q as a relabeling to the reversed sorting path from the
identity to p. This gives a path from q to the identity of equal length. -/
theorem via_inverse (hard : Bad n (q,d,s))
    (base : (range n).map (label q) = q)
    (inv : p.map (label q) = range n) (eq : gaps q n + s = d) : Bad n (p,d,s) := by
  intro _ alt ha
  change Solves n p alt at ha
  have back : play (range n) alt.reverse = p := by rw [← ha.2]; exact undo p alt
  have solved : Solves n q alt.reverse := by
    constructor
    · intro i hi
      exact ha.1 i (mem_reverse.mp hi)
    · calc
        play q alt.reverse = play ((range n).map (label q)) alt.reverse :=
          congrArg (fun r => play r alt.reverse) base.symm
        _ = (play (range n) alt.reverse).map (label q) := map_play _ _ _
        _ = range n := by rw [back, inv]
  have low := hard eq _ solved
  rw [length_reverse] at low
  exact low

end ExactPancake.Limit
