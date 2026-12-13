import Pancakes.Check
namespace Pancakes.Packed

/-- Pages of little-endian data in natural numbers. The proof checker
makes no assumptions about the page contents or the decoder. -/
inductive Pages where
| page (u : Nat)
| node (lo hi : Pages)

def Pages.get : Pages → Nat → Nat
 | .page u, _ => u
 | .node lo hi, k => if k % 2 = 0 then lo.get (k/2) else hi.get (k/2)

def unpack (bits mask : Nat) : Nat → Nat → Row
  | 0, _ => []
  | n+1, x => x % mask :: unpack bits mask n (x >>> bits)

def bytes := unpack 8 256
def addresses := unpack 32 4294967296

def read (r : Nat) : Op × Row :=
  let tag := r % 8
  let m := (r >>> 3) % 256
  let n := (r >>> 11) % 256
  let l := (r >>> 19) % 256
  let u := r >>> 32
  let v := u >>> (8*m)
  let a := bytes m u
  let b := bytes n v
  let ids := addresses l (v >>> (8*n))
  match tag with
  | 0 => (.pay a, [])
  | 1 => (.empty, [])
  | 2 => (.peek (u%256) ((u>>>8)%2 == 1), ids)
  | 3 => (.ask a b, ids)
  | _ => (.project a, ids)

def program (data : Pages) : Program := fun pc =>
  let page := data.get (pc/1024)
  read (page >>> (8*(pc%1024)))

def routes : Nat → Nat → List Row
  | 0, _ => []
  | k+1, u =>
    let n := u%256
    bytes n (u >>> 8) :: routes k (u >>> (8*(n+1)))

end Pancakes.Packed
