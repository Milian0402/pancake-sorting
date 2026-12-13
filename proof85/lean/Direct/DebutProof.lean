import Direct.DebutPart1
open Pancakes.Direct.Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_elab closeTree debutDesign `Pancakes.Direct.Local.debutProof
#print axioms debutProof
