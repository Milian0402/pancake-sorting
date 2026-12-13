import Direct.Suffix
import Direct.Witness

/-!
The two examples from the 13/8 optimality argument in PROOF.md section 6.
Both old complete words sort. Each new complete word is shortest,
and stays shortest when an arbitrary sorted suffix is appended.
The proofs require no large case certificate.
-/

namespace Pancakes.Direct.Examples
open List Stride

def first : Row := [2,3,9,11,10,0,1,7,5,6,12,8,13,14,4]
def second : Row := [9,10,4,11,2,5,6,1,3,7,8,0,12]
def oldFirst : Row := [5,2,7,2,15,11,7,4,3,2,8,5,8,10,15]
def oldSecond : Row := [7,11,4,8,2,6,13,8,4,2,6,7,13,6,13]
def newFirst : Row := [3,11,12,8,4,11,2,14,15,6,10]
def newSecond : Row := [2,3,8,11,4,8,10,4,9,12]

set_option maxRecDepth 8192 in
theorem old_sorts :
    Legal 15 oldFirst ∧ play first oldFirst = range 15 ∧
    Legal 13 oldSecond ∧ play second oldSecond = range 13 := by
  unfold Legal
  decide +kernel

theorem first_shortest : Shortest first newFirst 15 := by
  refine ⟨?_,?_,?_,fun ks h e => Witness.lower ?_ h e⟩
  · decide +kernel
  · unfold Legal
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem second_shortest : Shortest second newSecond 13 := by
  refine ⟨?_,?_,?_,fun ks h e => Witness.lower ?_ h e⟩
  · decide +kernel
  · unfold Legal
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem two_examples (m : Nat) :
    Shortest (first ++ suffix 15 m) newFirst (15+m) ∧
    Shortest (second ++ suffix 13 m) newSecond (13+m) ∧
    newFirst.length = 11 ∧ newSecond.length = 10 ∧
    oldFirst.length = 15 ∧ oldSecond.length = 15 :=
  ⟨extend first_shortest m, extend second_shortest m,rfl,rfl,rfl,rfl⟩

#print axioms old_sorts
#print axioms two_examples
end Pancakes.Direct.Examples
