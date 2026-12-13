import Direct.Angledata
import Direct.Collapse

/-!
For each possible shape, enumerate every signed target order with the
split interval first. Most targets have a direct word in the collapsed
alphabet. Eight are explicitly delegated to the incoming episode.
-/
namespace Pancakes.Direct.Trio
open List Endgame Endgame.Mark

def keyCode : Mark → Nat
  | dot i => i*3
  | bar i b => i*3 + (if b then 2 else 1)

def word (s : Pattern) : Row :=
  let v := Packed.angledata.get (Packed.angleKey (s.map keyCode))
  Packed.bytes (v%256) (v >>> 8)

def special : Bits → List Pattern
  | [false,false] => [[bar 1 true, bar 0 false]]
  | [true,false,false] => [[bar 2 true, bar 1 false, dot 0]]
  | [false,false,false] => [[bar 2 true, bar 1 false, bar 0 false], [bar 2 true, bar 1 false, bar 0 true]]
  | [true,false,false,true] => [[bar 1 false, dot 0, bar 2 true, dot 3]]
  | [false,false,false,false] => [[bar 3 true, bar 2 false, bar 0 false, bar 1 true], [bar 3 true, bar 2 false, bar 1 false, bar 0 false]]
  | [true,false,false,false,true] => [[bar 1 false, dot 0, bar 2 true, bar 3 true, dot 4]]
  | _ => []

def structures : List Bits := [
  [false,false],
  [true,false,false],
  [false,true,false],
  [false,false,true],
  [false,false,false],
  [true,true,true,true],
  [true,true,false,false],
  [true,false,true,false],
  [true,false,false,true],
  [false,true,true,false],
  [false,true,false,true],
  [false,false,true,true],
  [false,false,false,false],
  [true,true,true,true,true],
  [true,true,true,true,false],
  [true,true,true,false,true],
  [true,true,false,true,true],
  [true,true,false,false,false],
  [true,false,true,true,true],
  [true,false,true,false,false],
  [true,false,false,true,false],
  [true,false,false,false,true],
  [false,true,true,true,true],
  [false,true,true,false,false],
  [false,true,false,true,false],
  [false,true,false,false,true],
  [false,false,true,true,false],
  [false,false,true,false,true],
  [false,false,false,true,true]]

def due (bs : Bits) : Nat := (debit bs+2)/5
def safeOrder (bs : Bits) : Pattern → Bool
  | [] => false
  | x::xs => decide (x::xs ∈ special bs) ||
      checkCut (due bs) (names 0 bs) [] x xs (word (x::xs))

def checkedShape (bs : Bits) :=
  let src := names 0 bs
  !src.isEmpty && (orders src.length src).all (safeOrder bs)

end Pancakes.Direct.Trio
