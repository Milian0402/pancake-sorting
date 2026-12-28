import Neighborhood

/-!
Physical adjacencies in a signed word. An occurrence of a followed by b
also realizes the directed adjacency (-b,-a) in the opposite display.
-/

namespace BurntLimit

def directed : List Int → List (Int × Int)
  | [] => []
  | [_] => []
  | a :: b :: xs => (a,b) :: directed (b :: xs)

def bonds (xs : List Int) := directed xs ++ directed (flip xs)

end BurntLimit
