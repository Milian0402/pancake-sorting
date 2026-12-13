import Direct.Gainnames
import Direct.Gainplan
import Direct.CertifyAtlas

namespace Pancakes.Direct.Local.Guards
open Boost Packed

def gainNet : Net := ⟨854, gainnames.get⟩
def gainCode : Plan := tablePlan gainplan
def gainRoot := 3400119
def gainDesign : Design :=
  ⟨false, gainNet, gainCode, gainRoot, `Pancakes.Direct.Local.Guards.gainNet, `Pancakes.Direct.Local.Guards.gainCode⟩
end Pancakes.Direct.Local.Guards
