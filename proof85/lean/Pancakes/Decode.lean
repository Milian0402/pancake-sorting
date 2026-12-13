import Pancakes.Check
namespace Pancakes
open List
/-- Each digit is one printable ASCII byte. The decoder is untrusted data
  preparation. Soundness holds for every possible function of type Program. -/
def digit (data : ByteArray) (i : Nat) := (data[i]?.getD 33).toNat - 33

def two (data : ByteArray) (i : Nat) := digit data i + 94 * digit data (i+1)
def ptr (data : ByteArray) (i : Nat) :=
  two data i + 8836 * (two data (i+2) + 8836 * digit data (i+4))

def readWord (data : ByteArray) (i : Nat) : List Nat × Nat :=
  let m := digit data i
  if m < 93 then
    ((range m).map (fun j => digit data (i+1+j)), i+1+m)
  else
    let l := two data (i+1)
    ((range l).map (fun j => two data (i+3+2*j)), i+3+2*l)

def refs (data : ByteArray) (i : Nat) :=
  (range (two data i)).map (fun j => ptr data (i+2+5*j))

def readProgram (data : ByteArray) : Program := fun pc =>
  match digit data pc with
  | 0 => (.pay (readWord data (pc+1)).1,[])
  | 1 => (.empty,[])
  | 2 => (.peek (two data (pc+1)) (digit data (pc+3) == 1),refs data (pc+4))
  | 3 =>
    let (a,t) := readWord data (pc+1)
    let (b,u) := readWord data t
    (.ask a b,refs data u)
  | 4 =>
    let (a,t) := readWord data (pc+1)
    (.project a,refs data t)
  | _ => (.empty,[])
end Pancakes
