import Direct.Panel11At9
import Direct.Panel11At10

namespace Pancakes.Direct.Planes
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def series11 : Nat → Plan
  | 0 => pack11At0
  | 1 => pack11At1
  | 2 => pack11At2
  | 3 => pack11At3
  | 4 => pack11At4
  | 5 => pack11At5
  | 6 => pack11At6
  | 7 => pack11At7
  | 8 => pack11At8
  | 9 => pack11At9
  | 10 => pack11At10
  | _ => []

theorem gate11 : ∀ g < 11, testLayer 10 10 81647 2003 157 shelf10 shelf11 mods11 g (series11 g) := by
  intro g h
  match g with
    | 0 => exact check11At0
    | 1 => exact check11At1
    | 2 => exact check11At2
    | 3 => exact check11At3
    | 4 => exact check11At4
    | 5 => exact check11At5
    | 6 => exact check11At6
    | 7 => exact check11At7
    | 8 => exact check11At8
    | 9 => exact check11At9
    | 10 => exact check11At10
    | _+11 => omega

def layer11 : Layers 11 12 2003 shelf11 :=
  advance layer10 (by decide) series11 gate11

#print axioms layer11

end Pancakes.Direct.Planes
