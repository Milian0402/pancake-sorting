import Direct.Pack8
import Direct.Pack10

/-!
A table covers sizes through ten. Size eleven uses two additional
moves for its new maximum. Size twelve has its own certificate,
and each subsequent maximum costs at most two flips until the
uniform strategy takes over.
-/
namespace Pancakes.Direct.Seeds
open List
def target (n : Nat) :=
  if n ≤ 2 then n-1 else if n ≤ 5 then n else if n=11 then 13 else max (n+1) (2*n-10)

def initial {n : Nat} (p : Row) (h : n ≤ 10) (pm : p.Perm (range n)) :
    Script p (range n) (target n) := by
  match n with
  | 0 => exact Planes.sort0 p pm
  | 1 => exact Planes.sort1 p pm
  | 2 => exact Planes.sort2 p pm
  | 3 => exact Planes.sort3 p pm
  | 4 => exact Planes.sort4 p pm
  | 5 => exact Planes.sort5 p pm
  | 6 => exact Planes.sort6 p pm
  | 7 => exact Planes.sort7 p pm
  | 8 => exact Planes.sort8 p pm
  | 9 => exact Planes.sort9 p pm
  | 10 => exact Planes.sort10 p pm
  | _+11 => omega

#print axioms initial
end Pancakes.Direct.Seeds
