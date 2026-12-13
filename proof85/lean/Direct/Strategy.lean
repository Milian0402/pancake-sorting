import Direct.Protocol
namespace Pancakes.Direct.Boost

structure Strategy (initial : Bool) (count : Nat) where
  net : Net
  prog : Plan
  pc : Nat
  size : net.size = count
  one : 1 ∈ net.names
  ok : Licensed initial net prog (initialBoard initial) pc

end Pancakes.Direct.Boost
