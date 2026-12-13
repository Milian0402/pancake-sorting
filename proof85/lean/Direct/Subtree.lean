import Direct.VerifyLocal

/-!
Each job starts at a specified path in the decision tree. A path is a
list of zero-based child indices. The table and the branching function
determine both the board and the instruction address there. Every child
proof has to match its parent in the kernel, including across files.
-/
namespace Pancakes.Direct.Local
open Lean Terms Boost

def location (d : Design) (route : Row) : CoreM (Board × Nat × Nat) := do
  let mut s := initialBoard d.initial
  let mut pc := d.root
  let mut address := 1
  for index in route do
    let (a,ids) := d.prog pc
    let some kids := branch d.initial d.net s a | throwError "bad route"
    let some next := kids[index]? | throwError "missing board"
    let some i := ids[index]? | throwError "missing address"
    unless index < 256 && i < pc do throwError "invalid index"
    s := next
    pc := i
    address := address*256 + index
  return (s,pc,address)

def proofName (d : Design) (j : Nat) := d.progName.appendAfter ("At" ++ toString j)

/-- Complete a subtree, reusing already proved subtrees when available.
The counts are diagnostics only. -/
def certifyTree (d : Design) (s : Board) (pc address : Nat) :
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
        if _h : i < pc then certifyTree d t i (address*256 + index)
        else throwError "nondecreasing address"
      else
        pure (finishProof d u m (opE a) (nilE nat) (nilE shape) (emptyProof d m),0,1)
    parents := parents+more
    leaves := leaves+cases
    proofs := mkAppN (applyTo d `Pancakes.Direct.Boost.cons)
      #[p,u,m,tail,js,refl (mkConst `Bool) (truth true),cert,proofs]
    tail := push shape u tail
    js := push nat m js
  let value := finishProof d x p (opE op) js tail proofs
  let type := verified d x p
  addDecl (.thmDecl {name,type,value,levelParams:=[]})
  return (mkConst name,parents,leaves)
termination_by pc

def forest (d : Design) (routes : List Row) : CoreM Unit := do
  let mut parents := 0
  let mut leaves := 0
  for route in routes do
    let (s,pc,address) ← location d route
    let (_,m,n) ← certifyTree d s pc address
    parents := parents+m
    leaves := leaves+n
  logInfo m!"Checked {parents} decisions and {leaves} terminal sequences."

def closeTree (d : Design) (name : Name) : CoreM Unit := do
  let s := initialBoard d.initial
  let (value,m,n) ← certifyTree d s d.root 1
  let type := verified d (stateE s) (mkRawNatLit d.root)
  addDecl (.thmDecl {name,type,value,levelParams:=[]})
  logInfo m!"Checked {m} decisions and {n} terminal sequences."

end Pancakes.Direct.Local
