import Direct.Residues
import Direct.Placing

/-!
Insert one new largest pancake. If the smaller column uses at most
d−1 moves, two extra flips suffice. Otherwise use the exception table,
which has a separate checked word for every position of the new maximum.
-/
namespace Pancakes.Direct.Planes
open List
variable {n i j k d b m : Nat} {p q l r ms : Row}

variable {w z g : Nat} {program : Plan} {u v : Matrix} {mods : Row} {bank : List Plan}

def raised (n w g : Nat) (v : Matrix) : Matrix := fun j =>
  insert (label w n j) (v j) g

theorem col_raised (hi : i < w) (addrOk : column (v j) i = image p j) :
    column (raised n w g v j) i = image (insert n p g) j := by
  apply matches_flip
  simp only [column,image,map_cons,label_bit n j hi,map_reverse] at addrOk ⊢
  rw [addrOk]

def extensions (n w d : Nat) (v : Matrix) (bank : List Plan) : Bool :=
  (range (n+1)).all fun g =>
    let plan := bank[g]?.getD []
    decide (plan.length ≤ d) && check (n+1) w (raised n w g v) plan

def useBank (pm : (l++n::r).Perm (range (n+1))) (limit : n+1 ≤ 16) (hi : i < w)
    (matchesInput : ∀ j < 4, column (v j) i = image (r.reverse++l) j)
    (ok : extensions n w d v bank) : Script (l++n::r) (range (n+1)) d := by
  have hg : l.length < n+1 := by
    have le := pm.length_eq
    simp only [length_append,length_cons,length_range] at le
    omega
  have h := (Bool.and_eq_true ..).mp (all_eq_true.mp ok _ (mem_range.mpr hg))
  refine (extract pm limit hi ?_ h.2).loosen (of_decide_eq_true h.1)
  intro j hj
  rw [col_raised hi (matchesInput j hj),insert_eq]

def extend (pm : p.Perm (range (n+1))) (limit : n+1 ≤ 16)
    (base : check n (width n) (grid n) program)
    (cover : covered (width n) z (grid n) v program mods)
    (ok : extensions n z (program.length+1) v bank) :
    Script p (range (n+1)) (program.length+1) := by
  have m := pm.symm.subset (mem_range.mpr (Nat.lt_succ_self n))
  obtain ⟨l,r,⟨eq⟩⟩ := splitAtValue p n m
  subst p
  let a := addr n _ (previous pm)
  if hard : program.length ≤ (word a.val program).length then
    let x := locate _ v a.val z a.property.1 (fun j _ => a.property.2 j) cover hard
    exact useBank pm limit x.property.1 x.property.2 ok
  else
    have e : Script (r.reverse++l) (range n) (program.length-1) :=
      ⟨word a.val program,by omega,by
        intro k mem
        rw [(previous pm).length_eq,length_range]
        exact legal_word ((Bool.and_eq_true ..).mp base).1 mem,
        correct (previous pm) (by omega) a.property.1 (fun j _ => a.property.2 j) base⟩
    rw [range_succ]
    exact ((First.lower n l r).seq (First.appendTail e [n])).loosen (by omega)

#print axioms extend
end Pancakes.Direct.Planes
