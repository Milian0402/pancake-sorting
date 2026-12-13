import Direct.Seeds
import Direct.Twelve
namespace Pancakes.Direct.First
open List

variable {p q r u v : Row} {n k : Nat}

/-- Above the certified small table, place maxima two moves at a time
only while that is cheaper than the uniform bound. -/
def place (n : Nat) (p : Row) (pm : p.Perm (range n)) :
    Script p (range n) (Seeds.target n) := by
  cases n with
  | zero => exact Seeds.initial p (by decide) pm
  | succ n =>
    if small : n+1 ≤ 10 then exact Seeds.initial p small pm
    else if dozen : n+1 = 12 then
      have eq : n=11 := by omega
      subst n
      exact Planes.sort12 p pm
    else
      have m := pm.symm.subset (mem_range.mpr (Nat.lt_succ_self n))
      obtain ⟨l,r,⟨eq⟩⟩ := splitAtValue p n m
      subst p
      let step := lower n l r
      have prev := Planes.previous pm
      rw [range_succ]
      have tail := appendTail (place n _ prev) [n]
      exact (step.seq tail).loosen (by
        unfold Seeds.target
        (repeat' split) <;> omega)

#print axioms place
end Pancakes.Direct.First
