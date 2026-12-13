import Result
namespace Pancakes
open List

/-! Concrete execution. A named piece carries its physical labels. An opaque
gap holds a list of runs. A simulated query never commits the simulated flips. -/
namespace Machine

def next (n a b : Nat) : Bool := a+1 == b || (a+1 == n && b == 0)
def adj (n a b : Nat) := next n a b || next n b a

def groups (n : Nat) (p : Row) : List Row :=
  p.foldr (fun a gs => match gs with
    | [] => [[a]]
    | []::rs => [a]::rs
    | (b::bs)::rs =>
        if adj n a b then (a::b::bs)::rs else [a]::(b::bs)::rs) []

inductive Cell
| mark (piece : Row)
| hole (pieces : List Row)
deriving Repr
open Cell

def rev : Cell → Cell
| mark r => mark r.reverse
| hole rs => hole (rs.reverse.map List.reverse)
def size : Cell → Nat
| mark r => r.length
| hole rs => (rs.map List.length).sum

def translate : List Cell → List Nat → Option (List Cell × List Nat)
| cells, [] => some (cells,[])
| cells, k::ks => do
  let (l,r) := cells.splitAt (k/2)
  if k%2 == 0 then
    let (u,w) ← translate (l.reverse.map rev ++ r) ks
    let cut := (l.map size).sum
    return (u,if 2 ≤ cut then cut::w else w)
  else
    let mark a :: mark b :: tail := r | none
    translate (l ++ mark (a++b)::tail) ks

def ends (r : Row) := if r.length == 1 then r else [r.headD 0,r.getLast?.getD 0]

def peekAt (cells : List Cell) (i : Nat) (bot : Bool) : Option (List Cell × Nat) := do
  let (l,r) := cells.splitAt i
  let hole rs::rest := r | none
  let t::ts := (if bot then rs.reverse else rs) | return (l++rest,0)
  let m := if bot then [hole ts.reverse,mark t] else [mark t,hole ts]
  return (l++m++rest,if t.length == 1 then 1 else 2)

def gapChoice (n x : Nat) : List Cell → Nat → Option (List Cell × Nat)
| [], _ => none
| mark a::ts, i => do
  let (u,b) ← gapChoice n x ts i
  return (mark a::u,b)
| hole rs::ts, i => do
  if let some j := rs.findIdx? (fun r => (ends r).any (adj n x)) then
    let (left,right) := rs.splitAt j
    let a::rest := right | none
    let off := if a.length == 1 then 0 else if adj n x (a.headD 0) then 1 else 2
    return (hole left :: mark a :: hole rest :: ts, i+off)
  let (u,b) ← gapChoice n x ts (i+3)
  return (hole rs::u,b)

def project : List Nat → List Cell → Option (List Cell)
| [], ts => some ts
| 0::cs, [] => project cs []
| 0::cs, t::ts => do return t :: (← project cs ts)
| (k+1)::cs, ts => do
  let (a,b) := ts.splitAt k
  let u := a.flatMap fun t => match t with
    | mark r => [r]
    | hole rs => rs
  return hole u :: (← project cs b)

def episode (prog : Program) (n : Nat) :
    Nat → Nat → List Cell → Option (List Nat)
| 0, _, _ => none
| gas+1, pc, cells => do
  let (op,ids) := prog pc
  match op with
  | .pay w => return (← translate cells w).2
  | .empty => return []
  | .peek i bot =>
    let (u,k) ← peekAt cells i bot
    episode prog n gas (← ids[k]?) u
  | .project w =>
    episode prog n gas (← ids[0]?) (← project w cells)
  | .ask w last =>
    let (mark path :: more,_) ← translate cells w | none
    let x := path.headD 0
    let options := more.flatMap fun t => match t with
      | mark r => ends r
      | hole _ => []
    if let some j := options.findIdx? (adj n x) then
      episode prog n gas (← ids[j]?) cells
    else if let some (u,j) := gapChoice n x cells options.length then
      episode prog n gas (← ids[j]?) u
    else
      let stripped := cells.filter (fun t => match t with | mark _ => true | _ => false)
      return (← translate stripped last).2

def align (n : Nat) (p : Row) :=
  if p == range n then [] else
  let asc := next n (p.headD 0) (p[1]?.getD 0)
  let i := (if asc then p else p.reverse).idxOf 0
  ((if asc then [] else [n]) ++ (if i==0 then [] else [i,n,n-i])).filter (· ≥ 2)

def follow (prog : Program) (n : Nat) : Nat → Row → Option (List Nat)
| 0, _ => none
| gas+1, p => do
  let rs := groups n p
  if rs.length ≤ 1 then return align n p
  let seq ← episode prog n 34 48567674 [hole rs]
  if seq.isEmpty then failure
  let tail ← follow prog n gas (play p seq)
  return seq ++ tail

def candidate (p : Row) : List Nat :=
  (follow (readProgram certificate) p.length (p.length+1) p).getD []

end Machine

def verified (p : Row) (cap : Nat) (cs : List Nat) : Bool :=
  cs.length ≤ cap && cs.all (fun k => decide (2 ≤ k ∧ k ≤ p.length)) &&
    play p cs == range p.length

theorem verified_iff {p cs : Row} {cap : Nat} :
    verified p cap cs ↔ cs.length ≤ cap ∧ (∀ k ∈ cs, 2 ≤ k ∧ k ≤ p.length) ∧
        play p cs = range p.length := by
  simp [verified,and_assoc]

/-- Complete last resort. Try every legal first move within a finite budget. -/
def bounded (n : Nat) : Nat → Row → Option (List Nat)
| 0, p => if p == range n then some [] else none
| k+1, p =>
  if p == range n then some [] else
  (range (n+1)).findSome? (fun j =>
    if 2 ≤ j then (bounded n k (flip p j)).map (j::·) else none)

theorem boundedSpec {p : Row} {n cap : Nat} (h : ∃ cs : List Nat, cs.length ≤ cap ∧
    (∀ i ∈ cs, 2 ≤ i ∧ i ≤ n) ∧ play p cs = range n) :
    ∃ cs, bounded n cap p = some cs ∧ cs.length ≤ cap ∧
      (∀ i ∈ cs, 2 ≤ i ∧ i ≤ n) ∧ play p cs = range n := by
  have sufficient : ∀ (k : Nat) (q : Row) (w : List Nat), w.length ≤ k →
      (∀ i ∈ w, 2 ≤ i ∧ i ≤ n) → play q w = range n → bounded n k q ≠ none := by
    intro k
    induction k with
    | zero =>
      intro q w l _ eq
      have hw : w = [] := by simpa using l
      subst w
      change q = _ at eq
      simp [bounded,eq]
    | succ k ih =>
      intro q w l hv eq
      rw [bounded]
      split
      · simp
      · rename_i hq
        cases w with
        | nil =>
          change q = _ at eq
          simp [eq] at hq
        | cons i w =>
          intro no
          have ⟨le,hi⟩ := hv i (by simp)
          have v := ih (flip q i) w (by simpa using l) (fun _ m => hv _ (by simp [m])) eq
          have z := findSome?_eq_none_iff.mp no i (mem_range.mpr (by omega))
          simp [le,v] at z
  have correct : ∀ k q cs, bounded n k q = some cs → cs.length ≤ k ∧
      (∀ i ∈ cs, 2 ≤ i ∧ i ≤ n) ∧ play q cs = range n := by
    intro k
    induction k with
    | zero =>
      intro q cs e
      rw [bounded] at e
      split at e
      · rename_i hq
        cases e
        exact ⟨by simp,by simp,eq_of_beq hq⟩
      · contradiction
    | succ k ih =>
      intro q cs e
      rw [bounded] at e
      split at e
      · rename_i hq
        cases e
        exact ⟨by simp,by simp,eq_of_beq hq⟩
      · obtain ⟨l,i,r,he,f,_⟩ := findSome?_eq_some_iff.mp e
        have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp (by rw [he];simp))
        split at f
        · rename_i hge
          obtain ⟨w,ok,rfl⟩ := Option.map_eq_some_iff.mp f
          obtain ⟨len,val,sort⟩ := ih _ _ ok
          exact ⟨by simpa using len,forall_mem_cons.mpr ⟨⟨hge,hle⟩,val⟩,sort⟩
        · contradiction
  obtain ⟨w,l,v,e⟩ := h
  obtain ⟨cs,hcs⟩ := Option.ne_none_iff_exists'.mp (sufficient cap p w l v e)
  exact ⟨cs,hcs,correct _ _ _ hcs⟩

def cap (n : Nat) := (21*n+22)/13
def solveWith (p proposed : Row) : Row :=
  if verified p (cap p.length) proposed then proposed
  else (bounded p.length (cap p.length) p).getD []

def solve (p : Row) := solveWith p (Machine.candidate p)

theorem solveWith_correct (p proposed : Row) (hp : p.Perm (range p.length)) :
    let cs := solveWith p proposed
    cs.length ≤ cap p.length ∧ (∀ i ∈ cs, 2 ≤ i ∧ i ≤ p.length) ∧
      play p cs = range p.length := by
  have ⟨cs,hcs,h⟩ := boundedSpec (pancake_sort p hp)
  unfold solveWith
  split
  · rename_i ok;exact verified_iff.mp ok
  · simp [cap,hcs];exact h

theorem solve_correct (p : Row) (hp : p.Perm (range p.length)) :
    let cs := solve p
    cs.length ≤ cap p.length ∧ (∀ i ∈ cs, 2 ≤ i ∧ i ≤ p.length) ∧
      play p cs = range p.length := solveWith_correct p _ hp
#print axioms solve_correct
end Pancakes
