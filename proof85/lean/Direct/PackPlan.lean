import Direct.Strategy
import Pancakes.Packed

/-!
Decode a decision instruction in a single packed page. The pages need
no well-formedness assumption. The proof checks the value read at every
address it uses and all possible continuations at that address.
-/
namespace Pancakes.Direct.Boost
open Packed

def tablePlan (data : Pages) : Plan := fun pc =>
  let r := data.get (pc/1024) >>> (8*(pc%1024))
  let m := (r >>> 8) % 256
  let j := (r >>> 16) % 65536
  match r % 256 with
  | 0 => (.pay (Packed.bytes m (r >>> 16)), [])
  | 1 => (.seek j, Packed.addresses m (r >>> 32))
  | _ => (.see j ((r >>> 32) % 256), Packed.addresses m (r >>> 40))

end Pancakes.Direct.Boost
