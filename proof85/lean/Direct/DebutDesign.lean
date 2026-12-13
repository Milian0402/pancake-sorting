import Direct.Debutnames
import Direct.Debutplan
import Direct.Subtree

namespace Pancakes.Direct.Local
open Boost Packed

def debutNet : Net := ⟨3616, debutnames.get⟩
def debutCode : Plan := tablePlan debutplan
def debutRoot := 20228484
def debutDesign : Design :=
  ⟨true, debutNet, debutCode, debutRoot, `Pancakes.Direct.Local.debutNet, `Pancakes.Direct.Local.debutCode⟩
end Pancakes.Direct.Local
