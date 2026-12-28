import Branches

/-! Oriented tiles carry a name for each end. Only their outward-facing
ends at a boundary can provide service to the intervening band. -/
namespace BurntLimit.Tiles.Orbit
open Centers.Projection Batching

abbrev Tile := Nat × Nat
abbrev Board := Nat → List Tile
def ends (ts : List Tile) := ts.flatMap (fun x => [x.1,x.2])
def paint (o : Nat → Nat) (x : Tile) : Tile := (o x.1,o x.2)
def first (ts : List Tile) := (ts.headD (0,0)).1
def last (ts : List Tile) := (ts.getLast?.getD (0,0)).2
def tip (g : Board) (p : Port) := if p.2 then first (g p.1) else last (g (p.1+1))
def ports : Nat → List Port
  | 0 => []
  | i+1 => (i,false) :: (i,true) :: ports i

structure Good (g : Board) (k : Nat) : Prop where
  full : ∀ i ≤ k, g i ≠ []
  unique : (ends (join g k)).Nodup

def insert (m : Nat → Bool) (x : Tile) : List Tile :=
  (if m x.1 then [(3*x.1+1,3*x.1+2)] else []) ++ [(3*x.1,3*x.2)] ++
  (if m x.2 then [(3*x.2+2,3*x.2+1)] else [])
def grow (g : Board) (m : Nat → Bool) : Board := fun i => (g i).flatMap (insert m)
def next (o : Nat → Nat) (x : Nat) := if x % 3 = 0 then o (x/3)+1 else 0
def layout (g : Board) (π : Word) : List Tile := π.flatMap (signed Prod.swap g)

end BurntLimit.Tiles.Orbit
