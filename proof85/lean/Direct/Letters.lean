import Direct.Pack

/-!
Letters name pieces of unknown length. A dot always denotes one label. A bar
may appear in either orientation. A cut reverses the order of the letters
and reverses each bar. Its actual length is the length of the rendered row.
-/
namespace Pancakes.Direct.Endgame
open List

inductive Mark
| dot (i : Nat)
| bar (i : Nat) (back : Bool)
deriving DecidableEq, Repr
open Mark
abbrev Pattern := List Mark
abbrev Rows := Nat → Row

def rev : Mark → Mark
  | dot i => dot i
  | bar i b => bar i (!b)
def raise (k : Nat) : Mark → Mark
  | dot i => dot (i+k)
  | bar i b => bar (i+k) b

def read (r : Rows) : Mark → Row
  | dot i => [(r i).headD 0]
  | bar i b => if b then (r i).reverse else r i

abbrev render (r : Rows) (u : Pattern) := u.flatMap (read r)
def invert (u : Pattern) := u.reverse.map rev
def twist (u : Pattern) (k : Nat) := invert (u.take k) ++ u.drop k
def arrange (u : Pattern) (ks : Row) := ks.foldl twist u

variable {i j k n : Nat} {r : Rows} {x y : Mark} {a b c u v : Pattern} {p q : Row}

@[simp] theorem rev_rev (m : Mark) : rev (rev m) = m := by cases m <;> simp [rev]
@[simp] theorem rev_read (r : Rows) (m : Mark) : read r (rev m) = (read r m).reverse := by
  cases m with
  | dot => simp [read,rev]
  | bar _ b => cases b <;> simp [read,rev]

@[simp] theorem render_invert (r : Rows) (u : Pattern) :
    render r (invert u) = (render r u).reverse := by
  induction u with
  | nil => rfl
  | cons m u ih =>
    simp only [invert,render] at *
    simp only [reverse_cons,map_append,map_singleton,flatMap_append,flatMap_cons,flatMap_nil,append_nil,reverse_append,rev_read,ih]

@[simp] theorem render_append (r : Rows) (u v : Pattern) :
    render r (u++v) = render r u ++ render r v := flatMap_append

def script (r : Rows) (a : Pattern) (ks : Row) :
    Script (render r a) (render r (arrange a ks)) ks.length := by
  cases ks with
  | nil => exact .nil _
  | cons k ks =>
    have cut := turn (render r (a.take k)) (render r (a.drop k))
    have lhs : render r (a.take k) ++ render r (a.drop k) = render r a := by
      rw [← render_append,take_append_drop]
    have rhs : (render r (a.take k)).reverse ++ render r (a.drop k) =
        render r (twist a k) := by
      rw [← render_invert,← render_append]; rfl
    rw [lhs,rhs] at cut
    exact (cut.seq (script r (twist a k) ks)).loosen (by simp;omega)

/-- A split introduces two new symbols at positions zero and one. -/
def extend (r : Rows) (p q : Row) : Rows
  | 0 => p
  | 1 => q
  | i+2 => r i

def leftPiece : Mark → Pattern
  | dot _ => []
  | bar .. => [bar 0 false]
def rightPiece : Mark → Pattern
  | dot i => [dot (i+2)]
  | bar .. => [bar 1 false]

def expandMark (x y : Mark) : Pattern :=
  if y = x then leftPiece x ++ rightPiece x
  else if y = rev x then invert (leftPiece x ++ rightPiece x)
  else [raise 2 y]

def divided (x : Mark) (a : Pattern) : Pattern := a.flatMap (expandMark x)
def rotated (a : Pattern) (x : Mark) (b : Pattern) : Pattern :=
  rightPiece x ++ (b ++ a).map (raise 2) ++ leftPiece x

@[simp] theorem read_raise (r : Rows) (p q : Row) (x : Mark) :
    read (extend r p q) (raise 2 x) = read r x := by
  cases x <;> rfl
@[simp] theorem render_raise (r : Rows) (p q : Row) (a : Pattern) :
    render (extend r p q) (a.map (raise 2)) = render r a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [render] at *
    simp [ih]

structure AtSplit (r : Rows) (x : Mark) (p q : Row) : Prop where
  eq : read r x = p++q
  right : q ≠ []

theorem AtSplit.halves (h : AtSplit r x p q) :
    render (extend r p q) (leftPiece x) = p ∧
    render (extend r p q) (rightPiece x) = q := by
  cases x with
  | bar => simp [leftPiece,rightPiece,render,read,extend]
  | dot i =>
    have eq := h.eq
    have ne := h.right
    have hp : p=[] := by
      have l := congrArg List.length eq
      simp [read] at l
      have := length_pos_iff.mpr ne
      exact length_eq_zero_iff.mp (by omega)
    simp [hp,read] at eq
    simp [leftPiece,rightPiece,render,read,extend,hp,eq]

theorem AtSplit.expanded (h : AtSplit r x p q) (y : Mark) :
    render (extend r p q) (expandMark x y) = read r y := by
  have pair : render (extend r p q) (leftPiece x ++ rightPiece x) = read r x := by
    rw [render_append,h.halves.1,h.halves.2,h.eq]
  unfold expandMark
  split
  · subst y; exact pair
  · split
    · subst y; rw [render_invert,pair,rev_read]
    · simp [render]

theorem AtSplit.source (h : AtSplit r x p q) (a : Pattern) :
    render (extend r p q) (divided x a) = render r a := by
  induction a with
  | nil => rfl
  | cons y a ih =>
    change render _ (expandMark x y ++ divided x a) = _
    rw [render_append,h.expanded,ih];rfl

theorem AtSplit.target (h : AtSplit r x p q) (a b : Pattern) :
    render (extend r p q) (rotated a x b) = q ++ render r b ++ render r a ++ p := by
  unfold rotated
  rw [render_append,render_append,h.halves.1,h.halves.2,render_raise,render_append]
  simp only [append_assoc]

def checkCut (limit : Nat) (src a : Pattern) (x : Mark) (b : Pattern) (ks : Row) :=
  decide (ks.length ≤ limit) && (arrange (divided x src) ks == rotated a x b)

def AtSplit.run {src : Pattern} (h : AtSplit r x p q)
    (ks : Row) (ok : checkCut k src a x b ks) :
    Script (render r src) (q ++ render r b ++ render r a ++ p) k := by
  simp [checkCut] at ok
  have g := script (extend r p q) (divided x src) ks
  rw [h.source,ok.2,h.target] at g
  exact g.loosen ok.1

end Pancakes.Direct.Endgame
