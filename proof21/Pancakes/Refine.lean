import Pancakes.Words
namespace Pancakes
open List Tok
structure State where
  ts : View
  e : Edges
  z : Nat
  deriving Repr, DecidableEq, Hashable

def Covered (B : Nat) (s : State) : Prop :=
  ∀ (n : Nat) (f : Env) (p : Row) (w : Nat), Holds n f s.e → Fits n f anyVal s.ts p w →
    p.Perm (range n) → Below n B (weight s.ts+w) → Won n B p (weight s.ts+w)

def small (ts : View) (z : Nat) := ts.all fun t => match t with
  | gap => true
  | run a b => decide (a < z ∧ b < z)
def old (e : Edges) (z : Nat) := e.all fun t => decide (t.1 < z ∧ t.2 < z)
def keep (f g : Env) (z : Nat) := ∀ i, i < z → g i = f i
def ext (f : Env) (z a b : Nat) : Env := fun i =>
  if i = z then a else if i = z+1 then b else f i

variable {n a b c d i j k l w z B x y : Nat} {p q r u : Row} {P : Guard}
    {f g : Env} {t : Tok} {ts us vs : View} {e : Edges}
theorem kept (f : Env) (z a b : Nat) : keep f (ext f z a b) z := by
  intro i hi
  simp [ext,show i ≠ z by omega,show i ≠ z + 1 by omega]
theorem Fits.kept (h : Fits n f P ts p w) (s : small ts z) (le : keep f g z) :
    Fits n g P ts p w := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [small,all_cons,Bool.and_eq_true] at s
    apply Fits.cons _ (ih s.2)
    cases h with
    | hole a b => exact .hole a b
    | @named a b _ h =>
      have u : a < z ∧ b < z := of_decide_eq_true s.1
      exact .named (by rw [le a u.1, le b u.2];exact h)
theorem Holds.kept (h : Holds n f e) (s : old e z) (le : keep f g z) :
    Holds n g e := by
  intro a b hab
  have v : a < z ∧ b < z := of_decide_eq_true (all_eq_true.mp s (a,b) hab)
  rw [le a v.1,le b v.2]
  exact h _ _ hab

@[simp] theorem weight_app (ts us : View) : weight (ts++us) = weight ts + weight us := by
  simp [weight]
@[simp] theorem weight_cons (t : Tok) (ts : View) : weight (t::ts) = t.val + weight ts := by
  simp [weight]
@[simp] theorem gapCost : gap.val = 0 := rfl
@[simp] theorem weight_nil : weight [] = 0 := rfl

theorem swapGap {more : Edges} (he : Holds n f e)
    (h1 : Fits n f anyVal ts p i) (h2 : Fits n f anyVal us r j)
    (s : small (ts++gap::us) z) (o : old e z)
    (pm : (p++(q++r)).Perm (range n))
    (ih : Below n B (weight (ts++gap::us)+(i+(w+j))))
    (agree : keep f g z) (extra : Holds n g more)
    (refined : Fits n g anyVal vs q k) (balance : weight vs+k = w)
    (done : Covered B ⟨ts++vs++us,more++e,z+2⟩) :
    Won n B (p++(q++r)) (weight (ts++gap::us)+(i+(w+j))) := by
  simp only [small,all_append,all_cons,Bool.and_eq_true,true_and] at s
  have hh : Holds n g (more++e) := by
    intro a b ab
    rcases mem_append.mp ab with h|h
    · exact extra a b h
    · exact he.kept o agree a b h
  have fit := ((h1.kept s.1 agree).cat refined).cat (h2.kept s.2 agree)
  rw [append_assoc p] at fit
  have eq : weight (ts++gap::us)+(i+(w+j)) = weight (ts++vs++us)+(i+k+j) := by
    simp only [weight_app,weight_cons,gapCost];omega
  rw [eq] at ih ⊢
  exact done n g _ _ hh fit pm ih

theorem showRun (f : Env) (z : Nat) (h : Arc n a b p) :
    ∃ t, (t = run z z ∧ a=b ∨ t = run z (z+1)) ∧
      Piece n (ext f z a b) anyVal t p 0 ∧ t.val = cost p := by
  by_cases eq : p.length = 1
  · have ab : a=b := by
      cases h with
      | one => rfl
      | cons _ u => obtain ⟨_,rfl⟩ := u.front; simp at eq
    exact ⟨run z z,.inl ⟨rfl,ab⟩,.named (by simpa [ext,ab] using h),by simp [cost,Tok.val,eq]⟩
  · exact ⟨run z (z+1),.inr rfl,.named (by simpa [ext] using h),by simp [cost,Tok.val,eq]⟩

theorem Stack.peek (h : Stack n q w) (bot : Bool) :
    (q=[] ∧ w=0) ∨ ∃ a b p r j, Arc n a b p ∧ Stack n r j ∧
        w=cost p+j ∧ q=(if bot then r++p else p++r) := by
  cases bot with
  | false =>
    cases h with
    | nil => exact .inl ⟨rfl,rfl⟩
    | cons h g => exact .inr ⟨_,_,_,_,_,h,g,rfl,rfl⟩
  | true =>
    have hv := h.rev
    generalize he : q.reverse = rev at hv
    have eq := congrArg List.reverse he
    rw [reverse_reverse] at eq
    cases hv with
    | nil => exact .inl ⟨eq,rfl⟩
    | cons ar g =>
      exact .inr ⟨_,_,_,_,_,arcRev ar,g.rev,by simp [cost],by simpa using eq⟩

def inspected (ts us : View) (e : Edges) (z : Nat) (bot : Bool) : List State :=
  let make := fun v => State.mk (ts++v++us) e (z+2)
  let new := fun t => make (if bot then [gap,t] else [t,gap])
  [make [],new (run z z),new (run z (z+1))]

theorem inspectSound (bot : Bool) (s : small (ts++gap::us) z) (o : old e z)
    (ok : ∀ t ∈ inspected ts us e z bot, Covered B t) :
    Covered B ⟨ts++gap::us,e,z⟩ := by
  intro n f p w he fit pm ih
  change Fits n f anyVal (ts++gap::us) p w at fit
  obtain ⟨p1,v,i,k,rfl,rfl,left,right⟩ := fit.split
  obtain ⟨p2,p3,l,j,rfl,rfl,a,last⟩ := right.uncons
  cases a with
  | hole h _ =>
    rcases h.peek bot with ⟨rfl,rfl⟩|⟨a,b,t,r,m,arc,stk,rfl,rfl⟩
    · exact swapGap (more:=[]) he left last s o pm ih (g:=f) (fun _ _ => rfl)
        (by simp [Holds]) Fits.nil rfl (ok _ (by simp [inspected]))
    · obtain ⟨token,ht,hp,bal⟩ := showRun f z arc
      have hh := Piece.hole (f:=ext f z a b) (P:=anyVal) stk (by simp [anyVal])
      let vs := if bot then [gap,token] else [token,gap]
      have hfit : Fits n (ext f z a b) anyVal vs (if bot then r++t else t++r) m := by
        cases bot
        · simpa [vs] using hp.fit.cat hh.fit
        · simpa [vs] using hh.fit.cat hp.fit
      apply swapGap (more:=[]) he left last s o pm ih (kept f z a b) (by simp [Holds]) hfit
      · cases bot <;> simp [vs,bal]
      · apply ok
        rcases ht with ⟨rfl,_⟩|rfl <;> simp [inspected,vs]
end Pancakes
