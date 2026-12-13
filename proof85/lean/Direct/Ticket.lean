import Pancakes.Decode
import Direct.Guarded

/-!
The ticket file follows the decision tree in preorder. Read a slot
number, the length of its trail, the trail of dictionary indices and
one new offset per child. A malformed suggestion can only be used
after both the local program and the proposed slot pass the checker.
-/
namespace Pancakes.Direct.Boost.Shield
open List

def ticket (data : ByteArray) (a : Net) (pos : Nat) : Row :=
  two data pos :: (range (digit data (pos+2))).map fun k =>
    a.key (two data (pos+3+2*k))

def child (data : ByteArray) (pos j : Nat) :=
  ptr data (pos + 3 + 2 * digit data (pos+2) + 5*j)

end Pancakes.Direct.Boost.Shield
