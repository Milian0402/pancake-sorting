import Pancakes.Walk
namespace Pancakes
open List

/-- Decomposition into consecutive pieces. No maximality requirement. -/
def cost (p : Row) : Nat := if p.length = 1 then 21 else 28
inductive Stack (n : Nat) : Row → Nat → Prop
| nil : Stack n [] 0
| cons {x y p q w} : Arc n x y p → Stack n q w → Stack n (p ++ q) (cost p + w)

variable {n a b c d i j k l w z : Nat} {p q r : Row}
theorem Stack.cat (h : Stack n p i) (g : Stack n q j) : Stack n (p ++ q) (i+j) := by
  induction h with
  | nil => simpa
  | cons a _ ih => simpa [Nat.add_assoc] using Stack.cons a ih
theorem singleStack (h : Arc n a b p) : Stack n p (cost p) := by
  simpa using Stack.cons h Stack.nil
theorem Stack.rev (h : Stack n p i) : Stack n p.reverse i := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [reverse_append]
    simpa [cost,Nat.add_comm] using ih.cat (singleStack (arcRev h))
theorem Stack.start (n : Nat) (p : Row) : Stack n p (21*p.length) := by
  induction p with
  | nil => exact .nil
  | cons x p ih =>
    simpa [cost, Nat.mul_add, Nat.add_comm] using Stack.cons (.one x) ih
theorem Stack.empty (h : Stack n p w) (hw : w = 0) : p = [] := by
  cases h with
  | nil => rfl
  | cons a _ => unfold cost at hw; split at hw <;> omega
theorem Stack.zero (h : Stack n p w) (hp : p = []) : w = 0 := by
  cases h with
  | nil => rfl
  | cons a _ => obtain ⟨_,e⟩ := a.front; simp [e] at hp

inductive Tok where
| gap
| run (a b : Nat)
deriving Repr, DecidableEq, Hashable
open Tok
abbrev View := List Tok
abbrev Env := Nat → Nat
abbrev Guard := Nat → Prop
abbrev anyVal : Guard := fun _ => True

def Tok.rev : Tok → Tok
| gap => gap
| run a b => run b a

def Tok.val : Tok → Nat
| gap => 0
| run a b => if a = b then 21 else 28

def weight (ts : View) := (ts.map Tok.val).sum
def turnV (ts : View) := ts.reverse.map Tok.rev

/-- w counts only unnamed runs, so that gaps cancel exactly in a plan. -/
inductive Piece (n : Nat) (f : Env) (P : Guard) : Tok → Row → Nat → Prop
| hole {p : Row} {i : Nat} : Stack n p i → (∀ x ∈ p, P x) → Piece n f P gap p i
| named {a b : Nat} {p : Row} : Arc n (f a) (f b) p → Piece n f P (run a b) p 0

inductive Fits (n : Nat) (f : Env) (P : Guard) : View → Row → Nat → Prop
| nil : Fits n f P [] [] 0
| cons {t : Tok} {ts : View} {p q : Row} {i j : Nat} : Piece n f P t p i → Fits n f P ts q j →
    Fits n f P (t :: ts) (p ++ q) (i+j)

variable {P : Guard} {f g : Env} {t : Tok} {ts us : View}
theorem Piece.rev (h : Piece n f P t p i) : Piece n f P t.rev p.reverse i := by
  cases h with
  | hole a b => exact .hole a.rev (by simpa using b)
  | named a => exact .named (arcRev a)
theorem Piece.fit (h : Piece n f P t p i) : Fits n f P [t] p i := by
  simpa using Fits.cons h Fits.nil
theorem Fits.cat (h : Fits n f P ts p i) (g : Fits n f P us q j) :
    Fits n f P (ts ++ us) (p ++ q) (i+j) := by
  induction h with
  | nil => simpa
  | cons a _ ih => simpa [Nat.add_assoc] using Fits.cons a ih
theorem Fits.rev (h : Fits n f P ts p i) : Fits n f P (turnV ts) p.reverse i := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    simpa [turnV, Nat.add_comm] using ih.cat h.rev.fit
theorem Fits.uncons (h : Fits n f P (t::ts) p i) :
    ∃ a b m k, p=a++b ∧ i=m+k ∧ Piece n f P t a m ∧ Fits n f P ts b k := by
  cases h with | cons a b => exact ⟨_,_,_,_,rfl,rfl,a,b⟩
theorem Fits.runcons (h : Fits n f P (run a b::ts) p i) :
    ∃ u v, p=u++v ∧ Arc n (f a) (f b) u ∧ Fits n f P ts v i := by
  obtain ⟨u,v,m,k,rfl,rfl,part,g⟩ := h.uncons
  cases part with | named edge => exact ⟨u,v,rfl,edge,by simpa using g⟩
theorem Fits.split (h : Fits n f P (ts++us) p w) :
    ∃ a b i j, p = a++b ∧ w = i+j ∧ Fits n f P ts a i ∧ Fits n f P us b j := by
  induction ts generalizing p w with
  | nil => exact ⟨[],p,0,w,by simp,by simp,.nil,h⟩
  | cons t ts ih =>
    obtain ⟨u,v,m,k,rfl,rfl,part,g⟩ := h.uncons
    obtain ⟨a,b,i,j,rfl,rfl,h',g'⟩ := ih g
    exact ⟨u++a,b,m+i,j,by simp,by omega,.cons part h',g'⟩
theorem Fits.cut (h : Fits n f P ts p w) (i : Nat) :
    ∃ a b u v, p = a++b ∧ w=u+v ∧ Fits n f P (ts.take i) a u ∧ Fits n f P (ts.drop i) b v :=
  Fits.split (ts:=ts.take i) (us:=ts.drop i) (by simpa using h)

theorem Chain.same (h : Chain R a a p) (nd : p.Nodup) : p = [a] := by
  cases h with
  | one => rfl
  | cons _ g => exact False.elim ((nodup_cons.mp nd).1 g.right)

theorem Fits.stack (h : Fits n f P ts p w) (nd : p.Nodup) :
    ∃ v, Stack n p v ∧ v ≤ weight ts + w := by
  induction h with
  | nil => exact ⟨0,.nil,by simp [weight]⟩
  | @cons t ts u v i j a _ ih =>
    obtain ⟨h1,h2,_⟩ := nodup_append.mp nd
    obtain ⟨k,g,b⟩ := ih h2
    have e : weight (t :: ts) = t.val + weight ts := by simp [weight]
    rw [e]
    cases a with
    | hole h _ => exact ⟨_,h.cat g,by simp [Tok.val];omega⟩
    | @named x y _ h =>
      have c : cost u ≤ (run x y).val := by
        by_cases eq : x = y
        · subst y; simp [cost,Tok.val,h.same h1]
        · simp [cost,Tok.val,eq]; split <;> omega
      exact ⟨_,.cons h g,by omega⟩

abbrev Edges := List (Nat × Nat)
def Holds (n : Nat) (f : Env) (e : Edges) := ∀ a b, (a,b) ∈ e → Near n (f a) (f b)
def linked (e : Edges) (a b : Nat) := e.contains (a,b) || e.contains (b,a)
variable {e : Edges}
theorem Holds.link (h : Holds n f e) (l : linked e a b) : Near n (f a) (f b) := by
  simp [linked] at l
  rcases l with l|l
  · exact h a b l
  · exact Or.symm (h b a l)
theorem Holds.add (h : Holds n f e) (l : Near n (f a) (f b)) : Holds n f ((a,b)::e) := by
  intro i j hi
  simp at hi
  rcases hi with ⟨rfl,rfl⟩|hi
  · exact l
  · exact h i j hi
end Pancakes
