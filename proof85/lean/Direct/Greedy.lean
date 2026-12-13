import Pancakes

/-!
Cheap untrusted proposals for larger stacks. A contact is a pair of
consecutive labels in either order. The extra plate has label n.
Whenever possible we introduce a contact without breaking one.
If the top is stuck, we seek a cut that frees a direct join on the
following turn. All hints must pass the same replay as user input.
-/
namespace Pancakes.Direct.Greedy
abbrev Items := Array Nat

@[inline] def linked (x y : Nat) : Bool := x+1 == y || y+1 == x
@[inline] def turn (i k : Nat) := if i < k then k-1-i else i

/-- Can the label at the new top join a particular neighbour? -/
@[inline] def possible (stack index : Items) (k y : Nat) : Bool :=
  let j := turn (index.getD y 0) k
  j ≥ 2 && !linked (stack.getD (turn (j-1) k) y) y

@[inline] def ahead (stack index : Items) (k : Nat) :=
  let x := stack.getD (k-1) 0
  possible stack index k (x+1) || (x != 0 && possible stack index k (x-1))

@[inline] def rate (stack index : Items) (n k : Nat) :=
  let y := stack.getD k 0
  if k < 2 || k > n || linked (stack.getD (k-1) y) y then 0
  else (if ahead stack index k then 3 else 1) +
       (if k == n || linked y (stack.getD (k+1) y) then 1 else 0)

def nextCut (stack index : Items) (n seed prev : Nat) : Nat × Bool := Id.run do
  let x := stack.getD 0 0
  let a := if x=0 then 0 else index.getD (x-1) 0
  let b := index.getD (x+1) 0
  let sa := rate stack index n a
  let sb := rate stack index n b
  if sa>0 || sb>0 then
    return (if sa>sb || (sa==sb && seed%2==0) then a else b, true)
  let mut rescue := 0
  for i in [0:n-1] do
    let j := 2+(i+seed)%(n-1)
    if j != prev && !linked (stack.getD (j-1) 0) (stack.getD j 0) then
      if ahead stack index j then return (j,false)
      if rescue == 0 then rescue := j
  return (rescue,false)

/-- Every update is bounded, including for a malformed input. The output
is only a suggestion and can be discarded even if this search succeeds. -/
def propose (p : Row) (limit seed : Nat) : Row := Id.run do
  let n := p.length
  if n<2 then return []
  let mut stack := p.toArray.push n
  let mut index := Array.replicate (n+1) 0
  let mut gaps := 0
  for j in [0:n+1] do
    let y := stack.getD j 0
    index := index.setIfInBounds y j
    if j>0 && !linked (stack.getD (j-1) 0) y then gaps := gaps+1
  let mut out := []
  let mut state := seed
  let mut prev := 0
  for d in [0:limit] do
    if gaps == 0 then return out.reverse
    if gaps+d > limit then return []
    state := (state*48271)%2147483647
    let (k,join) := nextCut stack index n state prev
    if k < 2 || k > n then return []
    for i in [0:k/2] do
      let j := k-1-i
      index := index.setIfInBounds (stack.getD i 0) j
      index := index.setIfInBounds (stack.getD j 0) i
      stack := stack.swapIfInBounds i j
    if join then gaps := gaps-1
    prev := k
    out := k::out
  return if gaps == 0 then out.reverse else []

end Pancakes.Direct.Greedy
