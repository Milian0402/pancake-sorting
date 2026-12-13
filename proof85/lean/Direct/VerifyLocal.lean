import Direct.PackPlan
import Direct.Terms

/-!
Supply a proof for each decision by giving its exact list of children
to the kernel. A proof for an interior node takes proofs for its
interior successors as arguments. Leaves are discharged in the parent.
The final term applies these lemmas from the bottom up.
-/
namespace Pancakes.Direct.Local
open Lean Terms Boost

structure Design where
  initial : Bool
  net : Net
  prog : Plan
  root : Nat
  netName : Name
  progName : Name

structure Job where
  s : Board
  pc : Nat
  children : Array Nat

structure Tasks where
  jobs : Array Job := #[]
  leaves : Nat := 0

def interior : Move → Bool
  | .pay _ => false
  | _ => true

def collect (d : Design) (s : Board) (pc : Nat) (todo : Tasks) : Tasks := Id.run do
  let (op,ids) := d.prog pc
  let some kids := branch d.initial d.net s op | return todo
  let mut t := todo
  let mut indices := #[]
  for u in kids, i in ids do
    if i < pc then
      if interior (d.prog i).1 then
        t := collect d u i t
        indices := indices.push (t.jobs.size - 1)
      else
        t := {t with leaves := t.leaves+1}
  return {t with jobs := t.jobs.push ⟨s,pc,indices⟩}
termination_by pc

def inventory (d : Design) := collect d (initialBoard d.initial) d.root {}

def shape := mkConst `Pancakes.Direct.Boost.Board
def tag := mkConst `Pancakes.Direct.Boost.Move
def stateE (s : Board) :=
  let ts := items (mkConst `Pancakes.Tok) (s.ts.map token)
  let es := items (pair nat nat)
    (s.e.map (fun (x,y) => tuple nat nat (mkRawNatLit x) (mkRawNatLit y)))
  mkApp2 (mkConst `Pancakes.Direct.Boost.Board.mk) ts es
def opE : Move → Expr
  | .pay w => mkApp (mkConst `Pancakes.Direct.Boost.Move.pay) (wordE w)
  | .seek j => mkApp (mkConst `Pancakes.Direct.Boost.Move.seek) (mkRawNatLit j)
  | .see j k => mkApp2 (mkConst `Pancakes.Direct.Boost.Move.see) (mkRawNatLit j) (mkRawNatLit k)

def applyTo (d : Design) (name : Name) :=
  mkApp3 (mkConst name) (truth d.initial) (mkConst d.netName) (mkConst d.progName)

def verified (d : Design) (s i : Expr) :=
  mkApp2 (applyTo d `Pancakes.Direct.Boost.Licensed) s i

def finishProof (d : Design) (s i op ids kids child : Expr) : Expr :=
  let row := seqType nat
  let ss := seqType shape
  let hc := refl (pair tag row) (tuple tag row op ids)
  let hk := refl (mkApp (zeroConst `Option) ss) (mkApp2 (zeroConst `Option.some) ss kids)
  mkAppN (applyTo d `Pancakes.Direct.Boost.link) #[s,i,op,ids,kids,hc,hk,child]

def emptyProof (d : Design) (i : Expr) :=
  mkApp (applyTo d `Pancakes.Direct.Boost.done) i

def localName (d : Design) (j : Nat) := d.progName.appendAfter ("Node" ++ toString j)

def assemble (d : Design) (j : Nat) (job : Job) : CoreM Unit := do
  let (op,ids) := d.prog job.pc
  let some kids := branch d.initial d.net job.s op | throwError "bad parent {j}"
  if kids.length != ids.length then throwError "wrong subgoal count at {j}"
  let x := stateE job.s
  let p := mkRawNatLit job.pc
  let mut proofs := emptyProof d p
  let mut tail := nilE shape
  let mut js := nilE nat
  let mut assumptions := #[]
  for (t,i) in (kids.zip ids).reverse do
    let u := stateE t
    let m := mkRawNatLit i
    let (a,_) := d.prog i
    let leaf := finishProof d u m (opE a) (nilE nat) (nilE shape) (emptyProof d m)
    let cert := if interior a then mkBVar assumptions.size else leaf
    if interior a then assumptions := assumptions.push (verified d u m)
    proofs := mkAppN (applyTo d `Pancakes.Direct.Boost.cons)
      #[p,u,m,tail,js,refl (mkConst `Bool) (truth true),cert,proofs]
    tail := push shape u tail
    js := push nat m js
  let mut value := finishProof d x p (opE op) js tail proofs
  let mut type := verified d x p
  for h in assumptions do
    type := mkForall `child .default h type
    value := mkLambda `child .default h value
  addDecl (.thmDecl {name:=localName d j, type, value, levelParams:=[]})

def batch (d : Design) (offset stride limit : Nat) : CoreM Unit := do
  let t := inventory d
  let mut count := 0
  for i in [0:t.jobs.size] do
    if i % stride != offset then continue
    if count >= limit then break
    let some job := t.jobs[i]? | throwError "lost branch"
    assemble d i job
    count := count+1
  logInfo m!"Checked {count} of {t.jobs.size} branches covering {t.leaves} leaves in total."

def combine (d : Design) (name : Name) : CoreM Unit := do
  let t := inventory d
  let mut proofs := #[]
  for job in t.jobs do
    let mut args := #[]
    for i in job.children do
      let some pr := proofs[i]? | throwError "cyclic branch"
      args := args.push pr
    proofs := proofs.push (mkAppN (mkConst (localName d proofs.size)) args)
  let some value := proofs.back? | throwError "empty batch"
  let type := verified d (stateE (initialBoard d.initial)) (mkRawNatLit d.root)
  addDecl (.thmDecl {name,type,value,levelParams:=[]})

end Pancakes.Direct.Local
