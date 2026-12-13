import Direct.Ruledata
import Direct.Menudata
import Direct.Recovery

/-!
Reusable rules for the final part of a paid episode. The lookup only
suggests where to stop and which suffix to try. The caller must check
both pieces' execution, the interface between them and the total cost.
-/
namespace Pancakes.Direct.Trio
open List Tok

structure Rule where
  price : Nat
  hidden : Nat
  charge : Nat
  form : Row
  suffix : Row
deriving Inhabited

def Rule.safe (r : Rule) : Bool :=
  protectedAt r.form r.suffix r.charge r.hidden ((r.price+2)/5)

def count := 7899

def rule (i : Nat) : Rule :=
  let v := Packed.ruledata.get i
  let m := (v >>> 24)%256
  let l := (v >>> 32)%256
  ⟨v%256,(v >>> 8)%256,(v >>> 16)%256,
    Packed.bytes m (v >>> 40),Packed.bytes l (v >>> (40+8*m))⟩

def choose (ts : View) (cmd : Row) (u w : Nat) : Nat × Nat :=
  let v := Packed.pickMenu (Packed.menuKey (u::w::ts.length::(flags ts++cmd)))
  (v%256,v >>> 8)

def frontGap : View → View
  | gap::ts => gap::ts
  | ts => gap::ts
def tight : View → View
  | [] => []
  | gap::ts => frontGap (tight ts)
  | run a b::ts => run a b :: tight ts
def squeeze (ts : View) (w : Nat) := if w=0 then strip ts else tight ts

def reserved (ts : View) (e : Edges) (cmd : Row) (k u w : Nat) : Bool :=
  let (j,i) := choose ts cmd u w
  let r := rule i
  match execute e ts (cmd.take j) with
  | none => false
  | some (vs,a) =>
    let z := squeeze vs w
    match execute e z r.suffix with
    | none => false
    | some (_,b) => decide (i < count ∧ r.price = u ∧ r.hidden = w ∧ r.form = flags z ∧
        r.charge = b ∧ a+b ≤ k)

def audit (base size : Nat) := (range size).all fun j => (rule (base+j)).safe

theorem combine {a b c : Nat} (l : audit a b) (r : audit (a+b) c) : audit a (b+c) := by
  apply all_eq_true.mpr
  intro i hi
  have lt := mem_range.mp hi
  if e : i < b then exact all_eq_true.mp l i (mem_range.mpr e)
  else
    have q := all_eq_true.mp r (i-b) (mem_range.mpr (by omega))
    rw [show a+b+(i-b) = a+i by omega] at q
    exact q

end Pancakes.Direct.Trio
