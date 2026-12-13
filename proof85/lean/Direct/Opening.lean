import Direct.Run

namespace Pancakes.Direct
open List

variable {n a b i j k l w z W x y : Nat} {p q r u v : Row}

/-- Locate an element that is known to occur, producing the split itself. -/
def splitAtValue (q : Row) (y : Nat) (h : y ∈ q) :
    (l : Row) × (r : Row) × PLift (q = l++y::r) := by
  let i := keyOf q y
  have lt : i < q.length := idxOf_lt_length_of_mem h
  have e : q[i] = y := by
    have e : q[i]? = some y := atKey h
    simpa [getElem?_eq_getElem lt] using e
  exact ⟨q.take i,q.drop (i+1),⟨by
    have s := take_append_drop i q
    rw [drop_eq_getElem_cons lt,e] at s
    exact s.symm⟩⟩

def other (n x y : Nat) (hn : 3 ≤ n) (hx : x < n) :
    {a : Nat // a < n ∧ Near n x a ∧ a ≠ x ∧ a ≠ y} := by
  if e : x + 1 = n then
    if g : y=0 then
      exact ⟨x-1, by omega, .inr (.inl (by omega)),by omega,by omega⟩
    else exact ⟨0,by omega,.inl (.inr ⟨e,rfl⟩),by omega,Ne.symm g⟩
  else
    if g : x+1=y then
      if i : x=0 then
        exact ⟨n-1,by omega,.inr (.inr ⟨by omega,i⟩),by omega,by omega⟩
      else exact ⟨x-1,by omega,.inr (.inl (by omega)),by omega,by omega⟩
    else exact ⟨x+1,by omega,.inl (.inl rfl),by omega,g⟩

end Pancakes.Direct
