import Direct.Ticket
import Direct.Cells
import Direct.Subtree

/-!
The certificate for an internal query includes a constant list of
numbers, checked by definitional equality in the kernel. A claim at
a leaf includes the actual prefix operations and the board on which
the operations must meet the budget.
-/
namespace Pancakes.Direct.Local.Guards
open Lean Terms Boost

def receipts := (include_str "../tickets.txt").toUTF8

def applyTo (d : Design) (name : Name) :=
  mkApp3 (mkConst name) (mkConst `Pancakes.Direct.Boost.Shield.atlas) (mkConst d.netName) (mkConst d.progName)

def verified (d : Design) (s i : Expr) :=
  mkApp2 (applyTo d `Pancakes.Direct.Boost.Shield.Licensed) s i

def finishProof (d : Design) (s i op ids kids route child : Expr) : Expr :=
  let row := seqType nat
  let ss := seqType shape
  let hc := refl (pair tag row) (tuple tag row op ids)
  let hk := refl (mkApp (zeroConst `Option) ss) (mkApp2 (zeroConst `Option.some) ss kids)
  mkAppN (applyTo d `Pancakes.Direct.Boost.Shield.link) #[s,i,op,ids,kids,hc,hk,route,refl (mkConst `Bool) (truth true),child]

def emptyProof (d : Design) (i : Expr) :=
  mkApp (applyTo d `Pancakes.Direct.Boost.Shield.done) i

def certifyTree (d : Design) (s : Board) (pc address pos : Nat) :
    CoreM (Expr × Nat × Nat) := do
  let name := proofName d address
  if (← getEnv).contains name then return (mkConst name,0,0)
  let (op,ids) := d.prog pc
  let some kids := branch d.initial d.net s op | throwError "bad parent {address}"
  if kids.length != ids.length || ids.length >= 256 then throwError "bad arity"
  let x := stateE s
  let p := mkRawNatLit pc
  let mut proofs := emptyProof d p
  let mut tail := nilE shape
  let mut js := nilE nat
  let mut parents := 1
  let mut leaves := 0
  let mut index := ids.length
  for (t,i) in (kids.zip ids).reverse do
    index := index-1
    let u := stateE t
    let m := mkRawNatLit i
    let (a,_) := d.prog i
    let (cert,more,cases) ←
      if interior a then
        if _h : i < pc then certifyTree d t i (address*256 + index) (Shield.child receipts pos index)
        else throwError "nondecreasing address"
      else
        pure (finishProof d u m (opE a) (nilE nat) (nilE shape) (nilE nat) (emptyProof d m),0,1)
    parents := parents+more
    leaves := leaves+cases
    proofs := mkAppN (applyTo d `Pancakes.Direct.Boost.Shield.cons)
      #[p,u,m,tail,js,refl (mkConst `Bool) (truth true),cert,proofs]
    tail := push shape u tail
    js := push nat m js
  let witness := wordE (Shield.ticket receipts d.net pos)
  let value := finishProof d x p (opE op) js tail witness proofs
  let type := verified d x p
  addDecl (.thmDecl {name,type,value,levelParams:=[]})
  return (mkConst name,parents,leaves)
termination_by pc

def forest (d : Design) (routes : List Row) : CoreM Unit := do
  let mut parents := 0
  let mut leaves := 0
  for route in routes do
    let (s,pc,address) ← location d route
    let pos := route.foldl (Shield.child receipts) 0
    let (_,m,n) ← certifyTree d s pc address pos
    parents := parents+m
    leaves := leaves+n
  logInfo m!"Checked {parents} decisions and {leaves} terminal sequences."

def closeTree (d : Design) (name : Name) : CoreM Unit := do
  let s := initialBoard d.initial
  let (value,m,n) ← certifyTree d s d.root 1 0
  let type := verified d (stateE s) (mkRawNatLit d.root)
  addDecl (.thmDecl {name,type,value,levelParams:=[]})
  logInfo m!"Checked {m} decisions and {n} terminal sequences."

end Pancakes.Direct.Local.Guards
