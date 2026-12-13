import Lean
import Pancakes
namespace Pancakes.Direct.Terms
open Lean

def truth (b : Bool) := mkConst (if b then `Bool.true else `Bool.false)
def zeroConst (n : Name) := mkConst n [.zero]
def nat := mkConst `Nat
def seqType (t : Expr) := mkApp (zeroConst `List) t
def nilE (t : Expr) := mkApp (zeroConst `List.nil) t
def push (t x xs : Expr) := mkApp3 (zeroConst `List.cons) t x xs
def items (t : Expr) (xs : List Expr) :=
  xs.foldr (fun x z => push t x z) (nilE t)
def pair (a b : Expr) := mkApp2 (mkConst `Prod [.zero,.zero]) a b
def tuple (a b x y : Expr) := mkApp4 (mkConst `Prod.mk [.zero,.zero]) a b x y
def refl (t x : Expr) := mkApp2 (mkConst `Eq.refl [.succ .zero]) t x
def wordE (cs : Row) := items nat (cs.map mkRawNatLit)
def token : Tok → Expr
  | .gap => mkConst `Pancakes.Tok.gap
  | .run a b => mkApp2 (mkConst `Pancakes.Tok.run) (mkRawNatLit a) (mkRawNatLit b)

end Pancakes.Direct.Terms
