import Direct.DebutProof
import Direct.GainProof

namespace Pancakes.Direct.Boost
open Pancakes.Direct.Local Pancakes.Direct.Local.Guards

def pathCount := 360

def strategy : Shield.Strategy pathCount :=
  ⟨Shield.atlas, gainNet, gainCode, gainRoot, rfl, gainProof⟩

def firstStrategy : Strategy true 3616 :=
  ⟨debutNet, debutCode, debutRoot, rfl,
   Net.named (j:=0) (by decide +kernel), debutProof⟩

#print axioms firstStrategy
#print axioms strategy
end Pancakes.Direct.Boost
