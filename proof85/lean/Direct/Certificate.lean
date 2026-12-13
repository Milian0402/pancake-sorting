import Direct.Bodies
-- tree.txt SHA-256 473483d66628b4e285cbc61450db349af7150f0a714882f63433971a20e6bf22
namespace Pancakes.Direct

def graph : Program := Packed.program Packed.bodydata
def address := Packed.bodydataRoot

theorem license : Booked graph (entry graph root address) address :=
  Kernel.mainReady Kernel.graphProof

#print axioms license
end Pancakes.Direct
