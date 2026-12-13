import Direct.Script

/-! A decomposition is computational data. An exposed run has explicit
endpoint names, while a gap retains the entire ordered pile it stands for. -/
namespace Pancakes.Direct
open List Tok

inductive Pile (n : Nat) : Row → Nat → Type where
| nil : Pile n [] 0
| cons {x y : Nat} {p q : Row} {w : Nat} : Arc n x y p → Pile n q w →
    Pile n (p ++ q) (cost p + w)

variable {n a b i j k l w z : Nat} {p q r : Row}

def pileOne (h : Arc n a b p) : Pile n p (cost p) := by
  simpa using Pile.cons h Pile.nil

/-- Left-to-right reversal with a suffix accumulator. Concatenating many
long tails during a reversal would otherwise dominate large instances. -/
def Pile.prependRev {p q : Row} {i j : Nat} (h : Pile n p i) (g : Pile n q j) :
    Pile n (p.reverse ++ q) (i+j) := by
  cases h with
  | nil => simpa
  | @cons x y a b w arc t =>
    rw [reverse_append, append_assoc]
    have z := Pile.prependRev t (.cons (arcRev arc) g)
    have costEq : w + (cost a.reverse+j) = cost a + w + j := by
      have e : cost a.reverse = cost a := by simp [cost]
      omega
    rw [costEq] at z
    exact z

def Pile.rev (h : Pile n p i) : Pile n p.reverse i := by
  simpa using h.prependRev .nil

def Pile.cat (h : Pile n p i) (g : Pile n q j) : Pile n (p++q) (i+j) := by
  simpa using h.rev.prependRev g

def Pile.start (n : Nat) (p : Row) : Pile n p (8*p.length) := by
  cases p with
  | nil => exact .nil
  | cons x q =>
    simpa [cost,Nat.mul_add,Nat.add_comm] using Pile.cons (.one x) (Pile.start n q)

theorem Pile.forget (h : Pile n p i) : Stack n p i := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a ih

inductive Tile (n : Nat) (f : Env) : Tok → Row → Nat → Type where
| hole {p : Row} {i : Nat} : Pile n p i → Tile n f gap p i
| named {a b : Nat} {p : Row} : Arc n (f a) (f b) p → Tile n f (run a b) p 0

inductive Pack (n : Nat) (f : Env) : View → Row → Nat → Type where
| nil : Pack n f [] [] 0
| cons {t : Tok} {ts : View} {p q : Row} {i j : Nat} :
    Tile n f t p i → Pack n f ts q j → Pack n f (t :: ts) (p ++ q) (i+j)

variable {f g : Env} {t : Tok} {ts us vs : View}

def Tile.pack (h : Tile n f t p i) : Pack n f [t] p i := by
  simpa using Pack.cons h Pack.nil

def Tile.rev (h : Tile n f t p i) : Tile n f t.rev p.reverse i := by
  cases h with
  | hole a => exact .hole a.rev
  | named a => exact .named (arcRev a)

def Pack.cat {ts us : View} {p q : Row} {i j : Nat} (h : Pack n f ts p i) (g : Pack n f us q j) :
    Pack n f (ts++us) (p++q) (i+j) := by
  cases h with
  | nil => simpa
  | cons a t => simpa [Nat.add_assoc] using Pack.cons a (Pack.cat t g)

def Pack.rev {ts : View} {p : Row} {i : Nat} (h : Pack n f ts p i) : Pack n f (turnV ts) p.reverse i := by
  cases h with
  | nil => exact .nil
  | cons a t =>
    simpa [turnV, Nat.add_comm] using (Pack.rev t).cat a.rev.pack

theorem Pack.forget (h : Pack n f ts p i) : Fits n f anyVal ts p i := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    cases a with
    | hole h => exact .cons (.hole h.forget (by simp [anyVal])) ih
    | named h => exact .cons (.named h) ih

structure Partition (n : Nat) (f : Env) (ts us : View) (p : Row) (w : Nat) where
  left : Row
  right : Row
  wl : Nat
  wr : Nat
  eq : p = left ++ right
  charge : w = wl+wr
  fst : Pack n f ts left wl
  snd : Pack n f us right wr

def Pack.split {p : Row} {w : Nat} (ts : View) (h : Pack n f (ts++us) p w) : Partition n f ts us p w := by
  cases ts with
  | nil => exact ⟨[],p,0,w,by simp,by simp,.nil,h⟩
  | cons a ts =>
    cases h with
    | cons h t =>
      obtain ⟨l,r,u,v,eq,wt,x,y⟩ := Pack.split ts t
      subst_vars
      exact ⟨_,_,_,_,by simp,by simp [Nat.add_assoc],.cons h x,y⟩

def Pack.cut (h : Pack n f ts p w) (i : Nat) :
    Partition n f (ts.take i) (ts.drop i) p w :=
  Pack.split _ (by simpa using h)

def Pack.pile {ts : View} {p : Row} {w : Nat} (h : Pack n f ts p w) (nd : p.Nodup) :
    (v : Nat) × (Pile n p v ×' PLift (v ≤ weight ts+w)) := by
  cases h with
  | nil => exact ⟨0,.nil,⟨by simp⟩⟩
  | @cons t ts u v i j a tail =>
    obtain ⟨h1,h2,_⟩ := nodup_append.mp nd
    obtain ⟨k,g,⟨b⟩⟩ := Pack.pile tail h2
    cases a with
    | hole h => exact ⟨_,h.cat g,⟨by simp; omega⟩⟩
    | @named x y _ h =>
      have c : cost u ≤ (run x y).val := by
        by_cases eq : x = y
        · subst y; simp [cost,Tok.val,h.same h1]
        · simp [cost,Tok.val,eq]; split <;> omega
      exact ⟨_,.cons h g,⟨by rw [weight_cons];omega⟩⟩

end Pancakes.Direct
