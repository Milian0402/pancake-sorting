import Lean
import Direct.Grid

/-!
Large hexadecimal masks are split into two halves before conversion to
numerals. This keeps parsing nearly linear. Only the resulting natural
numbers are used by the kernel. Any error in their construction would
still have to pass the same replay check.
-/
namespace Pancakes.Direct.Planes
open Lean Elab Term

private def parsePart (a : ByteArray) (start n : Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [start:start+n] do
    let x := a[i]!.toNat
    acc := 16 * acc + (if x < 97 then x-48 else x-87)
  return acc

private partial def number (a : ByteArray) (start n : Nat) : Nat :=
  if n ≤ 14 then parsePart a start n
  else
    let m := n / 2
    (number a start (n-m) <<< (4*m)) ||| number a (start+n-m) m

elab "mask% " t:str : term => do
  let buf := t.getString.toUTF8
  if buf.isEmpty || !buf.data.all (fun c => (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102)) then
    throwError "expected lowercase hexadecimal digits"
  return mkRawNatLit (number buf 0 buf.size)

def patternBits (w : Nat) : Row → Nat → Nat
  | [],_ => ones w
  | x::xs,k =>
    let head := if k%2=1 then x else x ^^^ ones w
    head &&& patternBits w xs (k/2)

def unpack (n w : Nat) (bits : Plan) : Plan :=
  bits.map fun ms => (List.range (n-1)).map fun k => patternBits w ms (k+1)

end Pancakes.Direct.Planes
