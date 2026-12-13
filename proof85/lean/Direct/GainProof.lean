import Direct.GainPart0
open Pancakes.Direct.Local.Guards
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_elab closeTree gainDesign `Pancakes.Direct.Local.Guards.gainProof
#print axioms gainProof
