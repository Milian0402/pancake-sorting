import Direct.Terms
import Direct.Evidence
import Direct.Bodydata

/-! Build proof terms out of equality reflexivity, link, cons and done.
The compiler reads the plan twice, first to collect work and then to assemble
proofs. All submitted declarations have type theorem and go through the kernel.
No evaluation axiom is used. -/
namespace Pancakes.Direct.Kernel
open Lean Packed Terms

abbrev Point := Pancakes.State × Nat
abbrev Work := Array Point
abbrev Index := Std.HashMap Point Nat

def atRoot : Point := (Pancakes.root,bodydataRoot)
def read := program bodydata

def branch : Op → Bool
  | .pay _ | .empty => false
  | _ => true

structure Tasks where
  jobs : Work := #[]
  idx : Index := {}
  leaves : Nat := 0

def inventory (prog : Program) (s : Pancakes.State) (pc : Nat)
    (todo : Tasks) : Tasks := Id.run do
  if todo.idx.contains (s,pc) then return todo
  let (op,ids) := prog pc
  let some kids := next s op | return todo
  let mut t := todo
  for u in kids, i in ids do
    if i < pc then
      if branch (prog i).1 then
        t := inventory prog u i t
      else
        t := {t with leaves := t.leaves+1}
  return {t with jobs := t.jobs.push (s,pc), idx := t.idx.insert (s,pc) t.jobs.size}
termination_by pc

def collectJobs : Tasks :=
  let (s,i) := atRoot
  inventory read s i {}

def shape := mkConst `Pancakes.State
def tag := mkConst `Pancakes.Op
def stateE (s : Pancakes.State) :=
  let ts := items (mkConst `Pancakes.Tok) (s.ts.map token)
  let es := items (pair nat nat)
    (s.e.map (fun (x,y) => tuple nat nat (mkRawNatLit x) (mkRawNatLit y)))
  mkApp3 (mkConst `Pancakes.State.mk) ts es (mkRawNatLit s.z)
def opE : Op → Expr
  | .pay w => mkApp (mkConst `Pancakes.Op.pay) (wordE w)
  | .empty => mkConst `Pancakes.Op.empty
  | .peek i b => mkApp2 (mkConst `Pancakes.Op.peek) (mkRawNatLit i) (truth b)
  | .ask a b => mkApp2 (mkConst `Pancakes.Op.ask) (wordE a) (wordE b)
  | .project a => mkApp (mkConst `Pancakes.Op.project) (wordE a)

def codeE := mkApp (mkConst `Pancakes.Packed.program) (mkConst `Pancakes.Packed.bodydata)

def verified (s i : Expr) :=
  mkApp3 (mkConst `Pancakes.Direct.Kernel.Verified) codeE s i

def finishProof (s i op ids kids child : Expr) : Expr :=
  let row := seqType nat
  let ss := seqType shape
  let hc := refl (pair tag row) (tuple tag row op ids)
  let hk := refl (mkApp (zeroConst `Option) ss) (mkApp2 (zeroConst `Option.some) ss kids)
  mkAppN (mkConst `Pancakes.Direct.Kernel.link) #[codeE,s,i,op,ids,kids,hc,hk,child]

def emptyProof (i : Expr) :=
  mkApp2 (mkConst `Pancakes.Direct.Kernel.done) codeE i

def localName (j : Nat) :=
  (`Pancakes.Direct.Kernel.mainRule).appendAfter (toString j)

def assemble (j : Nat) (point : Point) : CoreM Unit := do
  let prog := read
  let (s,pc) := point
  let (op,ids) := prog pc
  let some kids := next s op | throwError "bad parent {j}"
  let x := stateE s
  let p := mkRawNatLit pc
  let mut proofs := emptyProof p
  let mut tail := nilE shape
  let mut js := nilE nat
  let mut assumptions := #[]
  -- Last child is the innermost binder.
  for (t,i) in (kids.zip ids).reverse do
    let u := stateE t
    let m := mkRawNatLit i
    let (a,_) := prog i
    let leaf := finishProof u m (opE a) (nilE nat) (nilE shape) (emptyProof m)
    let cert := if branch a then mkBVar assumptions.size else leaf
    if branch a then assumptions := assumptions.push (verified u m)
    proofs := mkAppN (mkConst `Pancakes.Direct.Kernel.cons)
      #[codeE,p,u,m,tail,js,refl (mkConst `Bool) (truth true),cert,proofs]
    tail := push shape u tail
    js := push nat m js
  let mut value := finishProof x p (opE op) js tail proofs
  let mut type := verified x p
  for h in assumptions do
    type := mkForall `child .default h type
    value := mkLambda `child .default h value
  addDecl (.thmDecl {name:=localName j, type, value, levelParams:=[]})

def batch (offset stride limit : Nat) : CoreM Unit := do
  let t := collectJobs
  let mut count := 0
  for i in [0:t.jobs.size] do
    if i % stride != offset then continue
    if count >= limit then break
    let some point := t.jobs[i]? | throwError "lost branch"
    assemble i point
    count := count+1
  logInfo m!"Checked {count} of {t.jobs.size} branches covering {t.leaves} leaves in total."

def combine (name : Name) : CoreM Unit := do
  let t := collectJobs
  let prog := read
  let mut proofs := #[]
  for (s,pc) in t.jobs do
    let (op,ids) := prog pc
    let some kids := next s op | throwError "invalid step"
    let mut args := #[]
    for u in kids, i in ids do
      if branch (prog i).1 then
        let some idx := t.idx[(u,i)]? | throwError "missing branch"
        let some pr := proofs[idx]? | throwError "cyclic branch"
        args := args.push pr
    proofs := proofs.push (mkAppN (mkConst (localName proofs.size)) args)
  let (s,i) := atRoot
  let some value := proofs.back? | throwError "empty batch"
  let type := verified (stateE s) (mkRawNatLit i)
  addDecl (.thmDecl {name,type,value,levelParams:=[]})

end Pancakes.Direct.Kernel
