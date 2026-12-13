import ExactPancake

/-!
Test whether the remaining budget can be ruled out. The slack is the
number of flips available beyond one per gap. At zero slack a move must
remove a gap. The relaxed scan also checks length one, which can only
make it harder to certify impossibility. Actual words use lengths 2..n.
-/

namespace ExactPancake.Limit
open List

def adj (x y : Nat) : Bool := (x+1 == y) || (y+1 == x)

def tight (test : Row → Nat → Bool) (x n : Nat) (rev : Row) : Row → Bool
  | [] => true
  | y::ys =>
    let z := ys.headD n
    let pass := if adj x z && !(adj y z) then test ((y::rev) ++ ys) 0 else true
    pass && tight test x n (y::rev) ys

def slack (test : Row → Nat → Bool) (x n s : Nat) (rev : Row) : Row → Bool
  | [] => true
  | y::ys =>
    let z := ys.headD n
    let pass := if 1 + edge x z ≤ s + edge y z then
      test ((y::rev) ++ ys) (s + edge y z - (1 + edge x z)) else true
    pass && slack test x n s (y::rev) ys

def blocked (n : Nat) : Nat → Row → Nat → Bool
  | 0, _, _ => false
  | d+1, p, s => if d < s then false else
    if s = 0 then tight (blocked n d) (p.headD n) n [] p
    else slack (blocked n d) (p.headD n) n s [] p

/-- A stack, remaining depth and slack. -/
abbrev Task := Row × Nat × Nat
def ok (n : Nat) (t : Task) := blocked n t.2.1 t.1 t.2.2
def all (n : Nat) (ts : List Task) := ts.all (ok n)
end ExactPancake.Limit
