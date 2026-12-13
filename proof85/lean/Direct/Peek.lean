import Direct.Project

namespace Pancakes.Direct
open List Tok
variable {n a b i j k l w z W : Nat} {p q r : Row} {f g : Env}
    {ts us vs : View} {e : Edges} {xs : Row} {s : State}

/-- A concrete refinement that the checker has included among its children. -/
structure Pick (n : Nat) (p : Row) (W : Nat) (kids : List State) where
  state : State
  member : state ∈ kids
  input : Input n p W state

def Pick.map {ks ls : List State} (h : Pick n p W ks) (sub : ks ⊆ ls) : Pick n p W ls :=
  ⟨_,sub h.member,h.input⟩

def Pick.relax {ks : List State} (h : Pick n p w ks) (le : w ≤ W) : Pick n p W ks :=
  ⟨_,h.member,{h.input with price := Nat.le_trans h.input.price le}⟩

inductive Peek (n : Nat) (q : Row) (w : Nat) (bot : Bool) : Type
| absent (h : q=[]) (wh : w=0)
| found {a b : Nat} {p r : Row} {j : Nat} (arc : Arc n a b p) (rest : Pile n r j)
    (wt : w=cost p+j) (shape : q=if bot then r++p else p++r)

def Pile.peek (h : Pile n q w) (bot : Bool) : Peek n q w bot := by
  cases bot with
  | false =>
    cases h with
    | nil => exact .absent rfl rfl
    | cons h t => exact .found h t rfl rfl
  | true =>
    have hv := h.rev
    generalize he : q.reverse = rev at hv
    have eq := congrArg List.reverse he
    rw [reverse_reverse] at eq
    cases hv with
    | nil => exact .absent eq rfl
    | cons ar g => exact .found (arcRev ar) g.rev (by simp [cost]) (by simpa using eq)

structure Exposed (n : Nat) (f : Env) (z a b : Nat) (p : Row) where
  tok : Tok
  form : tok = run z z ∧ a=b ∨ tok = run z (z+1)
  tile : Tile n (ext f z a b) tok p 0
  balance : tok.val = cost p

def expose (f : Env) (z : Nat) (h : Arc n a b p) : Exposed n f z a b p := by
  if eq : p.length = 1 then
    have ab : a=b := by
      cases h with
      | one => rfl
      | cons _ u => obtain ⟨_,rfl⟩ := u.front; simp at eq
    exact ⟨run z z,.inl ⟨rfl,ab⟩,.named (by simpa [ext,ab] using h),by simp [cost,Tok.val,eq]⟩
  else
    exact ⟨run z (z+1),.inr rfl,.named (by simpa [ext] using h),by simp [cost,Tok.val,eq]⟩

def inspect (bot : Bool) (sm : small (ts++gap::us) z) (o : old e z)
    (he : Holds n f e) (h : Pack n f (ts++gap::us) p w) :
    Pick n p (weight (ts++gap::us)+w) (inspected ts us e z bot) := by
  obtain ⟨u,v,i,j,rfl,rfl,hl,hr⟩ := h.split ts
  cases hr with
  | @cons _ _ q r w k a t =>
    cases a with
    | hole stack =>
      cases stack.peek bot with
      | absent hq hw =>
        subst q w
        refine ⟨_,?_,replaceGap (more:=[]) he hl t sm o (kept f z 0 0)
          (by simp [Holds]) .nil (by simp)⟩
        simp [inspected]
      | @found a b head rest m arc tail wt shape =>
        obtain ⟨tok,form,tile,bal⟩ := expose f z arc
        let v := if bot then [gap,tok] else [tok,gap]
        have pack : Pack n (ext f z a b) v q m := by
          rw [shape]
          cases bot
          · simpa [v] using Pack.cons tile (Tile.hole tail).pack
          · simpa [v] using Pack.cons (.hole tail) tile.pack
        have balance : weight v+m = w := by cases bot <;> simp [v,bal,wt]
        refine ⟨_,?_,replaceGap (more:=[]) he hl t sm o (kept f z a b)
          (by simp [Holds]) pack balance⟩
        rcases form with ⟨eq,_⟩|eq <;> simp [inspected,v,eq]

end Pancakes.Direct
