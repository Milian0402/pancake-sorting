import Direct.Panel10At8
import Direct.Panel10At9

namespace Pancakes.Direct.Planes
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def series10 : Nat → Plan
  | 0 => pack10At0
  | 1 => pack10At1
  | 2 => pack10At2
  | 3 => pack10At3
  | 4 => pack10At4
  | 5 => pack10At5
  | 6 => pack10At6
  | 7 => pack10At7
  | 8 => pack10At8
  | 9 => pack10At9
  | _ => []

theorem gate10 : ∀ g < 10, testLayer 9 8 91081 81647 91081 shelf9 shelf10 mods10 g (series10 g) := by
  intro g h
  match g with
    | 0 => exact check10At0
    | 1 => exact check10At1
    | 2 => exact check10At2
    | 3 => exact check10At3
    | 4 => exact check10At4
    | 5 => exact check10At5
    | 6 => exact check10At6
    | 7 => exact check10At7
    | 8 => exact check10At8
    | 9 => exact check10At9
    | _+10 => omega

def layer10 : Layers 10 10 81647 shelf10 :=
  advance layer9 (by decide) series10 gate10

#print axioms layer10

end Pancakes.Direct.Planes
