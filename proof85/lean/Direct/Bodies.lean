import Direct.Checks.Bodies389
import Direct.Checks.Bodies390
import Direct.Checks.Bodies391

open Pancakes.Direct.Kernel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
run_elab combine `Pancakes.Direct.Kernel.graphProof

#print axioms graphProof
