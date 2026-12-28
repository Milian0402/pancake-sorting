import Diameter

namespace BurntMean

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def contacts : List Int → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if b = a+1 then 1 else 0) + contacts (b :: t)

end BurntMean
