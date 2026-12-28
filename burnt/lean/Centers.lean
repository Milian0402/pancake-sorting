import Std
/-!
Local lemmas for the mixed-sign argument.

The input to the first part is the physical order of red cuts, including cuts
of other components. The hypotheses on neighbors encode the two ends of a
full target block. Consecutive tails cannot both be marked. Pruning can
leave several consecutive tails unmarked, each subject to the double-cut
condition. We check the mountain and center arguments, including the
case of intervening cuts without tails.

Projection constructs legal signed presentations for rows with one link.
Opening applies this to a freely exposed sender and to the start of a cycle.
Target treats the fixed traversal in a phase of left-slot contacts and
both traversals in an outward phase. Transfer checks the local update of
a moving center and the one-link test at its new position. Activation
gives the deterministic trace argument used at a tick after thinning and
counts the distinct rows on a continuation. Outside bounds the length of a passage through
completed contacts.

These lemmas do not formalize the construction of the geometric data from
a permutation, the entire schedule, or the asymptotic batching argument.
-/
namespace Centers

inductive Dir where
  | left
  | right
  deriving DecidableEq
open Dir

structure Board where
  tail : Int → Option Dir
  double : Int → Prop
  marked : Int → Bool

def Has (b : Board) (i : Int) : Prop := ∃ d, b.tail i = some d

def Gap (b : Board) (i j : Int) : Prop :=
  ∀ k, i < k → k < j → ¬ Has b k

/-- Conditions inside one surviving contiguous interval. Indices without a
tail are still present. Among any two consecutive tails at most one is
marked. A double cut has a tail and a head. On its head side
the neighboring slot is a tail, and on its tail side the neighbor has a head. -/
structure Interval (b : Board) (lo hi : Int) : Prop where
  alternate : ∀ i j, lo ≤ i → i < j → j ≤ hi → Has b i → Has b j →
    Gap b i j → b.marked i = true → b.marked j = true → False
  opened : ∀ i, lo ≤ i → i ≤ hi → Has b i → b.marked i = false → b.double i
  headLeft : ∀ i, lo ≤ i → i < hi → b.double i → b.tail i = some left →
    b.tail (i+1) = some left
  headRight : ∀ i, lo < i → i ≤ hi → b.double i → b.tail i = some right →
    b.tail (i-1) = some right
  tailLeft : ∀ i, lo < i → i ≤ hi → b.double i → b.tail i = some left →
    b.tail (i-1) ≠ some right
  tailRight : ∀ i, lo ≤ i → i < hi → b.double i → b.tail i = some right →
    b.tail (i+1) ≠ some left

variable {b : Board} {lo hi i j : Int}

theorem Interval.sub (h : Interval b lo hi) (l : lo ≤ i) (r : j ≤ hi) :
    Interval b i j where
  alternate := fun _ _ a d c => h.alternate _ _ (by omega) d (by omega)
  opened := fun _ a d => h.opened _ (by omega) (by omega)
  headLeft := fun _ a d => h.headLeft _ (by omega) (by omega)
  headRight := fun _ a d => h.headRight _ (by omega) (by omega)
  tailLeft := fun _ a d => h.tailLeft _ (by omega) (by omega)
  tailRight := fun _ a d => h.tailRight _ (by omega) (by omega)

/-- Consecutive tails cannot form a trough. -/
theorem noTrough (h : Interval b lo hi) (l : lo ≤ i) (lt : i < j) (r : j ≤ hi)
    (a : b.tail i = some left) (z : b.tail j = some right) (g : Gap b i j) :
    False := by
  have x : Has b i := ⟨_, a⟩
  have y : Has b j := ⟨_, z⟩
  have diff := h.alternate i j l lt r x y g
  cases m : b.marked i with
  | false =>
    have u := h.headLeft i l (by omega) (h.opened i l (by omega) x m) a
    by_cases eq : i+1 = j
    · rw [eq,z] at u
      contradiction
    exact g (i+1) (by omega) (by omega) ⟨_,u⟩
  | true =>
    have w : b.marked j = false := by simpa [m] using diff
    have u := h.headRight j (by omega) r (h.opened j (by omega) r y w) z
    by_cases eq : j-1 = i
    · rw [eq,a] at u
      contradiction
    exact g (j-1) (by omega) (by omega) ⟨_,u⟩

/-- The nonempty directions on every surviving interval are a sequence of
right arrows followed by a sequence of left arrows. -/
theorem mountain {i j : Int} (h : Interval b lo hi) (l : lo ≤ i) (lt : i < j) (r : j ≤ hi)
    (a : b.tail i = some left) (z : b.tail j = some right) : False := by
  by_cases g : Gap b i j
  · exact noTrough h l lt r a z g
  unfold Gap at g
  simp only [Classical.not_forall, Classical.not_not] at g
  obtain ⟨k,ik,kj,d,t⟩ := g
  cases d with
  | left => exact mountain h (by omega) kj r t z
  | right => exact mountain h l ik (by omega) a t
termination_by (j-i).toNat
decreasing_by all_goals omega

/-- A sender whose tail leads straight to a terminal without a tail, or to
the boundary. All centers used before transferring a link have this form. -/
def Center (b : Board) (lo hi i : Int) : Prop :=
  lo ≤ i ∧ i ≤ hi ∧ b.marked i = true ∧
  ((b.tail i = some right ∧ (i = hi ∨ b.tail (i+1) = none)) ∨
   (b.tail i = some left ∧ (i = lo ∨ b.tail (i-1) = none)))

def Inward (b : Board) (lo hi i : Int) : Prop :=
  (∀ k, lo ≤ k → k < i → b.tail k ≠ some left) ∧
  (∀ k, i < k → k ≤ hi → b.tail k ≠ some right)

theorem Center.live (c : Center b lo hi i) : Has b i := by
  rcases c.2.2.2 with ⟨a,_⟩ | ⟨a,_⟩ <;> exact ⟨_,a⟩

/-- If any tail beyond a center points away from it, so does the first one.
The latter was unmarked and has no neighbor on its head side bearing a tail. -/
theorem beyondRight {i j : Int} (h : Interval b lo hi) (l : lo ≤ i) (lt : i < j) (r : j ≤ hi)
    (a : b.tail i = some right) (m : b.marked i = true) (next : b.tail (i+1) = none)
    (z : b.tail j = some right) : False := by
  by_cases g : Gap b i j
  · have x : Has b j := ⟨_,z⟩
    have diff := h.alternate i j l lt r ⟨_,a⟩ x g
    have w : b.marked j = false := by simpa [m] using diff
    have u := h.headRight j (by omega) r (h.opened j (by omega) r x w) z
    by_cases eq : i+1 = j
    · rw [eq,z] at next
      contradiction
    exact g (j-1) (by omega) (by omega) ⟨_,u⟩
  unfold Gap at g
  simp only [Classical.not_forall, Classical.not_not] at g
  obtain ⟨k,ik,kj,d,t⟩ := g
  cases d with
  | left => exact mountain h (by omega) kj r t z
  | right => exact beyondRight h l ik (by omega) a m next t
termination_by (j-i).toNat
decreasing_by omega

theorem beyondLeft {i j : Int} (h : Interval b lo hi) (l : lo ≤ i) (lt : i < j) (r : j ≤ hi)
    (a : b.tail i = some left) (m : b.marked j = true) (prev : b.tail (j-1) = none)
    (z : b.tail j = some left) : False := by
  by_cases g : Gap b i j
  · have x : Has b i := ⟨_,a⟩
    have diff := h.alternate i j l lt r x ⟨_,z⟩ g
    have w : b.marked i = false := by simpa [m] using diff
    have u := h.headLeft i l (by omega) (h.opened i l (by omega) x w) a
    by_cases eq : j-1 = i
    · rw [eq,a] at prev
      contradiction
    exact g (i+1) (by omega) (by omega) ⟨_,u⟩
  unfold Gap at g
  simp only [Classical.not_forall, Classical.not_not] at g
  obtain ⟨k,ik,kj,d,t⟩ := g
  cases d with
  | left => exact beyondLeft h (by omega) kj r t m prev z
  | right => exact mountain h l ik (by omega) a t
termination_by (j-i).toNat
decreasing_by omega

theorem pointIn (h : Interval b lo hi) (c : Center b lo hi i) :
    Inward b lo hi i := by
  rcases c with ⟨l,r,m,(⟨a,eq|next⟩|⟨a,eq|prev⟩)⟩
  · exact ⟨fun _ kl ki t => mountain h kl ki r t a,fun _ _ _ => by omega⟩
  · exact ⟨fun _ kl ki t => mountain h kl ki r t a,
      fun _ ik kr => beyondRight h l ik kr a m next⟩
  · exact ⟨fun _ _ _ => by omega,fun _ ik kr => mountain h l ik kr a⟩
  · exact ⟨fun _ kl ki t => beyondLeft h kl ki r t m prev a,
      fun _ ik kr => mountain h l ik kr a⟩

theorem uniqueCenter (h : Interval b lo hi) (c : Center b lo hi i)
    (d : Center b lo hi j) : i = j := by
  have impossible {s t : Int} (a : Center b lo hi s) (z : Center b lo hi t)
      (st : s < t) : False := by
    have g : Gap b s t := by
      have := a.1
      have := z.2.1
      rintro k sk kt ⟨q,hq⟩
      cases q with
      | left => exact (pointIn h z).1 k (by omega) kt hq
      | right => exact (pointIn h a).2 k sk (by omega) hq
    exact h.alternate _ _ a.1 st z.2.1 a.live z.live g a.2.2.1 z.2.2.1
  by_cases lt : i < j
  · exact (impossible c d lt).elim
  by_cases gt : j < i
  · exact (impossible d c gt).elim
  omega

/-- The selected senders are any subset of the marked tails. We deliberately
use all marks for the separation and trimming assertions. -/
def Sender (b : Board) (i : Int) (d : Dir) : Prop :=
  b.tail i = some d ∧ b.marked i = true

theorem separated (h : Interval b lo hi) (l : lo ≤ i) (r : i < hi) {d e : Dir}
    (x : Sender b i d) (y : Sender b (i+1) e) : False := by
  have g : Gap b i (i+1) := by intro k a z; omega
  exact h.alternate i (i+1) l (by omega) (by omega) ⟨_,x.1⟩ ⟨_,y.1⟩ g x.2 y.2

/-- The arrow at i points physically at cut j. -/
def Faces (b : Board) (i j : Int) : Prop :=
  (j = i+1 ∧ Sender b i right) ∨ (i = j+1 ∧ Sender b i left)

/-- Turning a former sender into a terminal cannot make it a new blocker. -/
theorem noNewBlocker (h : Interval b lo hi) (l : lo ≤ i) (r : i ≤ hi)
    (l' : lo ≤ j) (r' : j ≤ hi) {d : Dir}
    (old : Sender b i d) (faces : Faces b j i) : False := by
  rcases faces with ⟨eq,a⟩ | ⟨eq,a⟩
  · subst i; exact separated h l' (by omega) a old
  · subst j; exact separated h l (by omega) old a

/-- Two marks on opposite sides would have a double cut between them.
There is no possible orientation of its tail. -/
theorem noTwo (h : Interval b lo hi) (l : lo < i) (r : i < hi)
    (x : Sender b (i-1) right) (y : Sender b (i+1) left) : False := by
  by_cases a : Has b i
  · have off : b.marked i = false := by
      have g : Gap b i (i+1) := by intro k c d; omega
      have diff := h.alternate i (i+1) (by omega) (by omega) (by omega)
        a ⟨_,y.1⟩ g
      simpa [y.2] using diff
    have d := h.opened i (by omega) (by omega) a off
    obtain ⟨v,hv⟩ := a
    cases v with
    | left => exact h.tailLeft i l (by omega) d hv x.1
    | right => exact h.tailRight i (by omega) r d hv y.1
  have g : Gap b (i-1) (i+1) := by
    intro k s t
    rw [show k = i by omega]
    exact a
  exact h.alternate (i-1) (i+1) (by omega) (by omega) (by omega)
    ⟨_,x.1⟩ ⟨_,y.1⟩ g x.2 y.2

theorem uniqueBlocked (h : Interval b lo hi) {u v : Int} (a : lo ≤ u) (z : u ≤ hi)
    (a' : lo ≤ v) (z' : v ≤ hi) (x : Faces b u i) (y : Faces b v i) : u = v := by
  rcases x with ⟨eq,x⟩ | ⟨eq,x⟩ <;> rcases y with ⟨eq',y⟩ | ⟨eq',y⟩
  · omega
  · rw [show u = i-1 by omega] at x
    rw [eq'] at y
    exact (noTwo h (by omega) (by omega) x y).elim
  · rw [show v = i-1 by omega] at y
    rw [eq] at x
    exact (noTwo h (by omega) (by omega) y x).elim
  · omega

namespace Projection

abbrev Word := List Int

/-- Turning a display negates the names of all its visible cuts. -/
def turn (s : Word) : Word := s.reverse.map (fun x => -x)

@[simp] theorem turn_nil : turn [] = [] := rfl
@[simp] theorem turn_append (a b : Word) : turn (a ++ b) = turn b ++ turn a := by
  simp [turn]
@[simp] theorem turn_cons (x : Int) (a : Word) : turn (x::a) = turn a ++ [-x] := by
  simp [turn]
@[simp] theorem turn_turn (a : Word) : turn (turn a) = a := by
  simp [turn,List.map_reverse,List.map_map,Function.comp_def]

/-- Plays w s is the literal action of visits w on a projection s, deleting
the marked cut of each visit and turning over all earlier marks. -/
inductive Plays : Word → Word → Prop where
  | done : Plays [] []
  | next {x : Int} {w : Word} (u v : Word) (rest : Plays w (turn u ++ v)) :
      Plays (x :: w) (u ++ x :: v)

variable {w s : Word}

/-- The inferred presentation cannot add, omit or duplicate a cut. -/
theorem Plays.marks (play : Plays w s) :
    (s.map Int.natAbs).Perm (w.map Int.natAbs) := by
  induction play with
  | done => exact .nil
  | @next x w a c _ ih =>
    simp only [List.map_append,List.map_cons]
    refine List.perm_middle.trans (.cons _ ?_)
    have eq : (turn a).map Int.natAbs = (a.map Int.natAbs).reverse := by
      simp [turn,List.map_reverse,List.map_map,Function.comp_def]
    rw [List.map_append,eq] at ih
    exact ((List.reverse_perm _).symm.append_right _).trans ih

theorem prepend (a : Word) (ok : Plays w s) : Plays (a ++ w) (a ++ s) := by
  induction a with
  | nil => exact ok
  | cons x a ih => exact .next [] _ ih

theorem ready (w : Word) : Plays w w := by
  simpa using prepend w Plays.done

/-- The only prescribed piece is p, which may be displayed in either
direction. Every unlinked mark is an individual piece. -/
def Fits (w p : Word) : Prop :=
  ∃ a c : Word, Plays w (a ++ p ++ c) ∨ Plays w (a ++ turn p ++ c)

theorem Fits.turnPiece {p : Word} (ok : Fits w p) : Fits w (turn p) := by
  obtain ⟨a,c,h⟩ := ok
  refine ⟨a,c,?_⟩
  rw [turn_turn]
  exact h.symm

def row (a : Word) (x : Int) (b : Word) (y : Int) (c : Word) : Word :=
  a ++ x :: (b ++ y :: c)

theorem turnRow (a b c : Word) (x y : Int) :
    turn (row a x b y c) = row (turn c) (-y) (turn b) (-x) (turn a) := by
  simp [row]

theorem inputOutput (a b c : Word) (x y : Int) :
    Fits (row a x b y c) [x,y] := by
  refine ⟨a ++ turn b,c,.inl ?_⟩
  simp only [row,List.append_assoc,List.cons_append,List.nil_append]
  apply prepend
  apply Plays.next (turn b) (y::c)
  rw [turn_turn]
  exact ready _

theorem adjacentOutputs (a c : Word) (x y : Int) :
    Fits (row a x [] y c) [-x,y] := by
  refine ⟨a,c,.inr ?_⟩
  simp only [row,turn_cons,turn_nil,Int.neg_neg,List.append_assoc,List.cons_append,
    List.nil_append]
  apply prepend
  apply Plays.next [-y] c
  simpa using ready (y :: c)

theorem inputsWithGap (a v c : Word) (x z y : Int) :
    Fits (row a x (z :: v) y c) [x,-y] := by
  refine ⟨a,turn v ++ z::c,.inl ?_⟩
  simp only [row,List.append_assoc,List.cons_append,List.nil_append]
  apply prepend
  apply Plays.next [] _
  apply Plays.next ((-y) :: turn v) c
  simpa using ready (v ++ y :: c)

theorem outputInputWithGap (a v c : Word) (x z y : Int) :
    Fits (row a x (z :: v) y c) [-x,-y] := by
  refine ⟨a,turn v ++ z::c,.inr ?_⟩
  simp only [row,turn_cons,turn_nil,Int.neg_neg,List.append_assoc,List.cons_append,
    List.nil_append]
  apply prepend
  apply Plays.next [y] _
  apply Plays.next ((-y) :: turn v) c
  simpa using ready (v ++ y :: c)

/-- A facing pair in traversal order. The flags indicate whether its two
linked slots are outputs of their respective visits. -/
def pair (x y : Int) (u v : Bool) : Word :=
  [if u then -x else x, if v then y else -y]

/-- Both possible slots of each cut are covered. The excluded case is a
link joining the output of x to the input of its immediate successor y. -/
theorem oneLink (a b c : Word) (x y : Int) (u v : Bool)
    (allowed : b = [] → u = true → v = true) :
    Fits (row a x b y c) (pair x y u v) ∨
    Fits (turn (row a x b y c)) (pair x y u v) := by
  rw [turnRow]
  cases u <;> cases v
  · cases b with
    | nil =>
      right
      simpa [pair] using (adjacentOutputs (turn c) (turn a) (-y) (-x)).turnPiece
    | cons z b => exact .inl (inputsWithGap a b c x z y)
  · exact .inl (inputOutput a b c x y)
  · cases b with
    | nil => cases allowed rfl rfl
    | cons z b => exact .inl (outputInputWithGap a b c x z y)
  · cases eq : turn b with
    | nil =>
      have : b = [] := by simpa using congrArg turn eq
      subst b
      exact .inl (adjacentOutputs a c x y)
    | cons z b' =>
      right
      simpa [pair] using (inputsWithGap (turn c) b' (turn a) (-y) z (-x)).turnPiece

end Projection

namespace Opening

/-- Seen from cut i, does side d point toward j? -/
def points (i : Int) (d : Dir) (j : Int) : Bool :=
  match d with
  | left => decide (j < i)
  | right => decide (i < j)

def opposite : Dir → Dir
  | left => right
  | right => left

/-- In a cycle every terminal is either double or is paired with a blocked
sender forming a center. If its partner is precisely the sender opening the
cycle, this pair is exceptional: the head lies on the side opposite the
partner, in the same physical direction as the partner's tail. -/
def Terminal (b : Board) (lo hi x t : Int) (head : Dir) : Prop :=
  b.tail t = some (opposite head) ∨
  (b.tail t = none ∧ ∃ w, Center b lo hi w ∧ Faces b w t ∧
    (w = x → b.tail w = some head))

variable {x t : Int} {d head : Dir}

/-- At the opening a terminal on a sender's piece always presents
its output, even when it comes from a different tile. -/
theorem away (h : Interval b lo hi) (c : Center b lo hi x) (l : lo ≤ t) (r : t ≤ hi)
    (endcut : Terminal b lo hi x t head) : points t head x = false := by
  rcases endcut with e | ⟨_,w,z,faces,same⟩
  · have u := pointIn h c
    cases head with
    | left =>
      simp only [points,decide_eq_false_iff_not]
      exact fun lt => u.2 t lt r e
    | right =>
      simp only [points,decide_eq_false_iff_not]
      exact fun lt => u.1 t l lt e
  have eq := uniqueCenter h z c
  have f := same eq
  subst w
  rcases faces with ⟨step,a⟩ | ⟨step,a⟩
  · have : head = right := Option.some.inj (f.symm.trans a.1)
    subst head
    simp [points]
    omega
  · have : head = left := Option.some.inj (f.symm.trans a.1)
    subst head
    simp [points]
    omega

open Projection

/-- The first linked visit may be anywhere in the row. The terminal is
last. Arbitrarily many intervening visits and both sender orientations are
allowed. The actual choice of a valid presentation is in oneLink. -/
theorem cycle (h : Interval b lo hi) (c : Center b lo hi x) (l : lo ≤ t) (r : t ≤ hi)
    (endcut : Terminal b lo hi x t head) (a middle : Word) (u v : Int) (dir : Dir) :
    let link := pair u v (points x dir t) (!points t head x)
    Fits (row a u middle v []) link ∨ Fits (turn (row a u middle v [])) link := by
  intro link
  exact oneLink _ _ _ _ _ _ _ (by simp [away h c l r endcut])

/-- In the acyclic case the sender sees a boundary at its output.
There is no restriction on the terminal's input. -/
theorem tree (l : lo ≤ t) (r : t ≤ hi)
    (free : (x = lo ∧ d = left) ∨ (x = hi ∧ d = right))
    (a middle : Word) (u v : Int) (head : Dir) :
    let link := pair u v (points x d t) (!points t head x)
    Fits (row a u middle v []) link ∨ Fits (turn (row a u middle v [])) link := by
  intro link
  have wrong : points x d t = false := by
    rcases free with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [points] <;> omega
  exact oneLink _ _ _ _ _ _ _ (by simp [wrong])

end Opening

namespace Target

/-- Directions of travel through the old display, with a possible turn
at a contact between two left slots. Strictly increasing jumps account
for outward contacts. Deleting cuts restricts the available traces. -/
inductive Along (turns : Bool) : Dir → Nat → Dir → Nat → Prop where
  | stay {d i} : Along turns d i d i
  | ascend {i j k d} (lt : i < j) (p : Along turns right j d k) :
      Along turns right i d k
  | descend {i j k d} (lt : j < i) (p : Along turns left j d k) :
      Along turns left i d k
  | bend {i j k d} (yes : turns = true) (p : Along turns left j d k) :
      Along turns right i d k

variable {u : Bool} {a z : Nat} {s t : Dir}

theorem backward (p : Along u left a t z) : t = left ∧ z ≤ a := by
  generalize e : Dir.left = v at p
  induction p with
  | stay => exact ⟨rfl, Nat.le_refl _⟩
  | ascend => contradiction
  | descend step _ ih => exact ⟨(ih rfl).1, Nat.le_trans (ih rfl).2 (Nat.le_of_lt step)⟩
  | bend => contradiction

theorem forward (p : Along false right a t z) : t = right ∧ a ≤ z := by
  generalize e : Dir.right = v at p
  induction p with
  | stay => exact ⟨rfl, Nat.le_refl _⟩
  | ascend step _ ih => exact ⟨(ih rfl).1, Nat.le_trans (Nat.le_of_lt step) (ih rfl).2⟩
  | descend => contradiction
  | bend => contradiction

/-- A trace from cut a to cut z starts by passing through item a or a+1
and ends by passing through item z or z+1. The conclusion means the link
is between R_a and L_z, or between R_a and R_z in a turning phase. -/
theorem pending (lt : a < z)
    (p : Along u s (if s = left then a else a+1)
      t (if t = right then z else z+1)) :
    s = right ∧ (t = right ∨ u = true) := by
  cases s with
  | left =>
    have := (backward p).2
    cases t <;> simp at this <;> omega
  | right =>
    refine ⟨rfl,?_⟩
    cases u with
    | false => exact .inl (forward p).1
    | true => exact .inr rfl

/-- Visit z then a to make L_a L_z. In this traversal both possible links
meet the output at a. They meet the output at z on a straight path and
the input at z after a turn. In both cases the same order works. -/
theorem fixedLeft (lt : a < z)
    (p : Along u s (if s = left then a else a+1)
      t (if t = right then z else z+1)) (x y : Int) :
    Projection.Fits [y,x] (Projection.pair y x (decide (t = right)) (decide (s = right))) := by
  obtain ⟨rfl,_⟩ := pending lt p
  cases t with
  | left => exact Projection.inputOutput [] [] [] y x
  | right => exact Projection.adjacentOutputs [] [] y x

/-- With no turns the outward pair works in both traversals. Reversing
the traversal includes exchanging input and output slots. -/
theorem outward (lt : a < z)
    (p : Along false s (if s = left then a else a+1)
      t (if t = right then z else z+1)) (x y : Int) :
    Projection.Fits [x,y] (Projection.pair x y (decide (s = left)) (decide (t = right))) ∧
    Projection.Fits [-y,-x] (Projection.pair x y (decide (s = left)) (decide (t = right))) := by
  obtain ⟨rfl,h⟩ := pending lt p
  have he : t = right := h.resolve_right (by decide)
  subst t
  exact ⟨Projection.inputOutput [] [] [] x y,
    by simpa [Projection.pair] using (Projection.inputOutput [] [] [] (-y) (-x)).turnPiece⟩

end Target

namespace Transfer

/-- Keep the component-start piece number on each cut even when moving a
link temporarily between pieces. -/
structure Mark where
  origin : Nat
  tail : Option Dir

abbrev Segment := List Mark

def reflect : Option Dir → Option Dir
  | none => none
  | some left => some right
  | some right => some left

def turn (s : Segment) : Segment :=
  s.reverse.map (fun x => { x with tail := reflect x.tail })

def Same (s : Segment) : Prop := ∃ n, ∀ x ∈ s, x.origin = n
def Toward (d : Dir) (s : Segment) : Prop := ∀ x ∈ s, x.tail = none ∨ x.tail = some d
def Mountain (s : Segment) : Prop :=
  s.Pairwise (fun a z => a.tail = some left → z.tail ≠ some right)

variable {a b s : Segment} {t w y : Mark}

theorem Toward.mountain {d : Dir} (h : Toward d s) : Mountain s := by
  induction s with
  | nil => exact .nil
  | cons x s ih =>
    rw [Mountain,List.pairwise_cons]
    refine ⟨?_,ih (fun u hu => h u (.tail x hu))⟩
    intro z hz l r
    have := h x (.head _)
    have := h z (.tail x hz)
    cases d <;> simp_all

theorem suffixLeft (h : Mountain (a ++ w :: b)) (dir : w.tail = some left) :
    Toward left (w :: b) := by
  have rest := (List.pairwise_append.mp h).2.1
  have all := (List.pairwise_cons.mp rest).1
  intro z hz
  cases hz with
  | head => exact .inr dir
  | tail _ hz =>
    have ne := all z hz dir
    cases t : z.tail with
    | none => exact .inl rfl
    | some d => cases d with
      | left => exact .inr rfl
      | right => exact (ne t).elim

theorem turnPart (dir : Toward left s) (one : Same s) :
    Toward right (turn s) ∧ Same (turn s) := by
  obtain ⟨n,hs⟩ := one
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rcases dir y (List.mem_reverse.mp hy) with eq | eq <;> simp [eq,reflect]
  · refine ⟨n,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hs y (List.mem_reverse.mp hy)

/-- A possible temporary bridge goes through the *one* pure terminal y.
Each side of that cut still comes from a single original piece. -/
structure Joint (a : Segment) (y : Mark) (b : Segment) : Prop where
  pure : y.tail = none
  faceA : Toward right a
  faceB : Toward left b
  oneA : Same a
  oneB : Same b

theorem Joint.mountain (h : Joint a y b) : Mountain (a ++ y::b) := by
  have tail : Toward left (y::b) := by
    intro x hx
    cases hx with
    | head => exact .inl h.pure
    | tail _ hx => exact h.faceB x hx
  refine List.pairwise_append.mpr ⟨h.faceA.mountain,tail.mountain,?_⟩
  intro x hx _ _ l
  rcases h.faceA x hx with eq | eq <;> simp [eq] at l

/-- The receiving side of the next arrow can be the back of a free sender
or the far side of another pure terminal. Orient that part toward y. -/
theorem attach (hy : y.tail = none) (face : Toward left b) (one : Same b)
    (side : Toward left s) (orig : Same s) : Joint (turn s) y b := by
  obtain ⟨a,c⟩ := turnPart side orig
  exact ⟨hy,a,face,c,one⟩

/-- In a transfer, t was blocking w. The side behind w points toward w
even if there was no center on that piece. Turning this part places w
next to y. The untouched side beyond y can be a subinterval when both
pairs belonged to the same piece. -/
theorem moveCenter (hy : y.tail = none) (face : Toward left b) (one : Same b)
    (h : Mountain (a ++ t::w::s)) (dir : w.tail = some left) (orig : Same (w::s)) :
    Joint (turn (w::s)) y b ∧ Mountain (turn (w::s) ++ y::b) ∧ Mountain a := by
  have h' : Mountain ((a ++ [t]) ++ w::s) := by simpa using h
  have next := attach hy face one (suffixLeft h' dir) orig
  exact ⟨next,next.mountain,(List.pairwise_append.mp h).1⟩

/-- Removing the central cut leaves no connection between original pieces.
Further removals can leave any sublists of the two sides. -/
theorem release (h : Joint a y b) (part : s.Sublist a ∨ s.Sublist b) :
    Same s ∧ Mountain s := by
  have sub {u : Segment} (same : Same u) (good : Mountain u) (hs : s.Sublist u) :
      Same s ∧ Mountain s := by
    obtain ⟨n,hg⟩ := same
    exact ⟨⟨n,fun x hx => hg x (hs.subset hx)⟩,List.Pairwise.sublist hs good⟩
  exact part.elim (sub h.oneA h.faceA.mountain) (sub h.oneB h.faceB.mountain)

/-- A sender at a transferred center points right, immediately into y.
A linked terminal is behind it, is y itself, or lies in the ordinary
string beyond y. In the last case its tail is opposite its head. -/
def Linked (a : Segment) (y : Mark) (b : Segment) (t : Mark) (side head : Dir) : Prop :=
  (side = left ∧ t ∈ a) ∨
  (side = right ∧ t = y ∧ head = right) ∨
  (side = right ∧ t ∈ b ∧ t.tail = some (Opening.opposite head))

/-- The receiving visit need not immediately follow this sender.
The word pre permits any number of visits before the blocked sender. -/
theorem transferred (j : Joint a y b) {side head : Dir} (atT : Linked a y b t side head)
    (pre middle : Projection.Word) (u v : Int) :
    let link := Projection.pair u v (decide (side = right)) (decide (side = head))
    let visits := Projection.row pre u middle v []
    Projection.Fits visits link ∨ Projection.Fits (Projection.turn visits) link := by
  intro link visits
  apply Projection.oneLink
  intro _ out
  have eq := of_decide_eq_true out
  subst side
  rcases atT with ⟨eq,_⟩ | ⟨_,_,eq⟩ | ⟨_,inB,tail⟩
  · contradiction
  · rw [eq]; rfl
  · have := j.faceB t inB
    cases head with
    | left => simp [tail,Opening.opposite] at this
    | right => rfl

end Transfer

namespace Activation

/-- Graph vertices can stand for physical ends, with the compulsory passage
through an item suppressed. A trace lists its vertices in reverse order. -/
abbrev Graph (α : Type) := α → α → Prop

inductive Trace {α : Type} (g : Graph α) (s : α) : Nat → List α → α → Prop where
  | start : Trace g s 0 [s] s
  | extend {n xs x y} (before : Trace g s n xs x) (fresh : y ∉ xs) (bond : g x y) :
    Trace g s (n+1) (y::xs) y

variable {α : Type} {s z : α} {actual ideal full : Graph α} {L n : Nat} {xs : List α}

def Reach (g : Graph α) (s z : α) : Prop := ∃ n xs, Trace g s n xs z

/-- At one tick, actual is the graph after omissions, ideal is the
unmarked part of the planned graph and full contains all possible bonds.
A long unmarked continuation would have caused the visit to be dropped.
Only the local refinement within the tested distance is needed. -/
structure Test (actual ideal full : Graph α) (s : α) (L : Nat) : Prop where
  contained : ∀ x y, actual x y → full x y
  near : ∀ k vs x y, Trace full s k vs x → k < L → actual x y → ideal x y
  short : ∀ vs y, ¬ Trace ideal s L vs y

theorem Test.ofSubset (h : ∀ x y, actual x y → ideal x y)
    (bound : ∀ x y, ideal x y → full x y)
    (short : ∀ vs y, ¬ Trace ideal s L vs y) : Test actual ideal full s L where
  contained := fun x y e => bound x y (h x y e)
  near := fun _ _ x y _ _ => h x y
  short := short

/-- Every surviving trace is the same trace in the intended graph and is
strictly shorter than the cutoff. -/
theorem activate (test : Test actual ideal full s L)
    (path : Trace actual s n xs z) :
    Trace ideal s n xs z ∧ Trace full s n xs z ∧ n < L := by
  induction path with
  | start =>
    refine ⟨.start,.start,?_⟩
    cases L with
    | zero => exact (test.short _ _ .start).elim
    | succ => omega
  | @extend k vs x y _ fresh e ih =>
    obtain ⟨planned,total,lt⟩ := ih
    have p := planned.extend fresh (test.near k vs x y total lt e)
    refine ⟨p,total.extend fresh (test.contained x y e),?_⟩
    by_cases eq : L = k+1
    · subst L
      exact (test.short _ _ p).elim
    omega

/-- In particular, a disconnected pair of slots cannot become linked.
Apply this to projected paths with the visited cuts taken out. -/
theorem noNewLink (test : Test actual ideal full s L) (no : ¬ Reach ideal s z) :
    ¬ Reach actual s z := by
  rintro ⟨k,vs,p⟩
  exact no ⟨k,vs,(activate test p).1⟩

/-- If another surviving support lies outside the fixed-graph neighborhood
then no current piece reaches it. -/
theorem separate (test : Test actual ideal full s L)
    (far : ∀ k vs, Trace full s k vs z → L ≤ k) : ¬ Reach actual s z := by
  rintro ⟨k,vs,p⟩
  obtain ⟨_,u,v⟩ := activate test p
  exact Nat.not_lt_of_ge (far k vs u) v

/-! Each target row owns at most two edges at an instant. Its two positions
name its unopened cuts before a visit and at most one contact afterwards. -/
variable {ρ : Type}
abbrev Snapshot (α ρ : Type) := ρ → Bool → Option (α × α)

def uses (f : Snapshot α ρ) (r : ρ) (i : Bool) (x y : α) : Prop :=
  f r i = some (x,y) ∨ f r i = some (y,x)

def slice (f : Snapshot α ρ) (keep : ρ → Prop) : Graph α :=
  fun x y => ∃ r i, keep r ∧ uses f r i x y

variable {f : Snapshot α ρ} {keep : ρ → Prop} {x y : α}

theorem slice_mono {allowed : ρ → Prop} (subset : ∀ r, keep r → allowed r)
    (e : slice f keep x y) : slice f allowed x y := by
  obtain ⟨r,i,hr,hi⟩ := e
  exact ⟨r,i,subset r hr,hi⟩

/-- Record the row names encountered at one of the two edge positions. -/
structure Record (f : Snapshot α ρ) (keep : ρ → Prop) (i : Bool)
    (xs : List α) (rs : List ρ) : Prop where
  unique : rs.Nodup
  seen : ∀ r ∈ rs, keep r ∧ ∃ x ∈ xs, ∃ y ∈ xs, f r i = some (x,y)

variable {i : Bool} {rs : List ρ}

theorem Record.extra (h : Record f keep i xs rs) (y : α) : Record f keep i (y::xs) rs := by
  refine ⟨h.unique,?_⟩
  intro r hr
  obtain ⟨k,u,hu,v,hv,edge⟩ := h.seen r hr
  exact ⟨k,u,.tail y hu,v,.tail y hv,edge⟩

theorem Record.step (h : Record f keep i xs rs) {r : ρ}
    (good : keep r) (edge : uses f r i x y) (old : x ∈ xs) (new : y ∉ xs) :
    Record f keep i (y::xs) (r::rs) := by
  have fresh : r ∉ rs := by
    intro hr
    obtain ⟨_,u,hu,v,hv,bond⟩ := h.seen r hr
    rcases edge with eq | eq <;> rw [eq] at bond <;> cases bond
    · exact new hv
    · exact new hu
  refine ⟨List.nodup_cons.mpr ⟨fresh,h.unique⟩,?_⟩
  intro a ha
  cases ha with
  | head =>
    rcases edge with eq | eq
    · exact ⟨good,x,.tail y old,y,.head _,eq⟩
    · exact ⟨good,y,.head _,x,.tail y old,eq⟩
  | tail _ ha => exact (h.extra y).seen a ha

theorem records (p : Trace (slice f keep) s n xs z) :
    ∃ a b, Record f keep false xs a ∧ Record f keep true xs b ∧ n = a.length + b.length := by
  induction p with
  | start => exact ⟨[],[],⟨.nil,by simp⟩,⟨.nil,by simp⟩,rfl⟩
  | @extend k vs u v old fresh edge ih =>
    obtain ⟨a,b,ha,hb,eq⟩ := ih
    obtain ⟨r,i,h,e⟩ := edge
    have mem : u ∈ vs := by cases old <;> exact .head _
    cases i with
    | false =>
      exact ⟨_,_,ha.step h e mem fresh,hb.extra v,by simp; omega⟩
    | true =>
      exact ⟨_,_,ha.extra v,hb.step h e mem fresh,by simp; omega⟩

/-- Every length-n continuation uses at least n/2 distinct rows.
The certificate is a list of distinct retained rows and their actual
edges on the trace. This is the deterministic input to the thinning bound. -/
theorem manyRows (p : Trace (slice f keep) s n xs z) :
    ∃ rs : List ρ, rs.Nodup ∧ n ≤ 2 * rs.length ∧
      ∀ r ∈ rs, keep r ∧ ∃ i, ∃ x ∈ xs, ∃ y ∈ xs, f r i = some (x,y) := by
  obtain ⟨a,b,ha,hb,eq⟩ := records p
  by_cases cmp : a.length < b.length
  · refine ⟨b,hb.unique,by omega,?_⟩
    intro r hr
    have := hb.seen r hr
    exact ⟨this.1,true,this.2⟩
  · refine ⟨a,ha.unique,by omega,?_⟩
    intro r hr
    have := ha.seen r hr
    exact ⟨this.1,false,this.2⟩

/-- At the start of a tick the actual retained rows are a subset of the
unmarked ones. Edges of all snapshots lie in a fixed graph also containing
the other phases. The continuation and same-tick distance tests suffice. -/
theorem disjoint {unmarked : ρ → Prop} (retained : ∀ r, keep r → unmarked r)
    (all : ∀ x y, slice f unmarked x y → full x y)
    (clean : ∀ vs y, ¬ Trace (slice f unmarked) s L vs y)
    (far : ∀ k vs, Trace full s k vs z → L ≤ k) :
    ¬ Reach (slice f keep) s z :=
  separate (.ofSubset (fun _ _ => slice_mono retained) all clean) far

end Activation

namespace Outside

/-- Trace a completed contact from its sending side. A further step can
only be through a receiving terminal with label exactly one larger. An
exceptional step reaches an unused slot and stops. -/
structure Passage (α : Type) where
  next : α → Option α
  label : α → Nat
  bound : Nat
  bounded : ∀ x, label x ≤ bound
  increase : ∀ x y, next x = some y → label y = label x + 1

variable {α : Type} (p : Passage α)

/-- Following a link to a free end takes at most the number of labels
above the starting label, even when dependencies form a directed cycle. -/
inductive Ends : α → Nat → Prop where
  | free {x} (stop : p.next x = none) : Ends x 0
  | follow {x y k} (step : p.next x = some y) (rest : Ends y k) : Ends x (k+1)

theorem terminates (x : α) : ∃ k, Ends p x k ∧ p.label x + k ≤ p.bound := by
  cases h : p.next x with
  | none => exact ⟨0,.free h,p.bounded x⟩
  | some y =>
    have inc := p.increase x y h
    obtain ⟨k,path,le⟩ := terminates y
    exact ⟨k+1,.follow h path,by omega⟩
termination_by p.bound - p.label x
decreasing_by have := p.bounded y; omega

end Outside

end Centers
