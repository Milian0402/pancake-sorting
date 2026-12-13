import Direct.Savedata
import Direct.Angles

/-!
For an exceptional cut, a shorter word may have to start before the last
merge. Each entry is tested from the original signed pieces of the suffix.
A split inside a piece is handled by two new letters of arbitrary length.
The table is only a source of candidate answers.
-/
namespace Pancakes.Direct.Trio
open List Endgame Endgame.Mark Tok

def repair (a b : Pattern) : List Row :=
  let v := Packed.savedata.get (Packed.saveKey (b.length :: (b++a).map keyCode))
  Packed.routes b.length v

def restore (src : Pattern) (k : Nat) (f : Registry) : Pattern → Bool
  | [] => false
  | x::xs =>
    let a := expand f xs
    let b := unpack f x
    cover k src a b (repair a b)

def possible (src : Pattern) (k d : Nat) (g : Group) : Bool :=
  let bs := g.map solo
  decide (due bs ≤ d ∧ bs ∈ structures) &&
      (special bs).all (restore src (k+d) (bank g))

def protectedAt (form cmd : Row) (k w d : Nat) : Bool :=
  decide (w ≤ 36) && (layouts form w).all fun plan =>
    let s := make 0 plan
    possible (line s) k d (motion s cmd).flatten

variable {n k w d : Nat} {p q : Row} {f : Env} {r : Rows}
    {ts us : View} {e : Edges} {u : Pattern} {g : Group}

def usePossible (ok : possible u k d g)
    (valid : ∀ t ∈ g, Sound n r t)
    (pm : (render r u).Perm (range n))
    (base : Script (render r u) (render r g.flatten) k) :
    Script (render r u) (range n) (k+d) := by
  let bs := g.map solo
  let src := names 0 bs
  let a := bank g
  let rows := physical r a
  have good : (due bs ≤ d ∧ bs ∈ structures) ∧
      (special bs).all (restore u (k+d) a) := by
    simpa only [possible,Bool.and_eq_true,decide_eq_true_eq] using ok
  have checked := all_eq_true.mp certifiedShapes bs good.1.2
  simp only [checkedShape,Bool.and_eq_true,Bool.not_eq_true'] at checked
  obtain ⟨eq,h,agree⟩ := collapse (i:=0) (f:=a) valid (by intro j; simp [a,bank])
  have steps : Script (render r u) (render rows src) k := by rw [eq]; exact base
  obtain ⟨x,t,l,v,mem,split,sorted⟩ := pinpoint h (by intro eq; have bad := checked.1; rw [show names 0 bs = [] from eq] at bad;contradiction) (steps.perm.symm.trans pm)
  if hard : x::t ∈ special bs then
    have covered := all_eq_true.mp good.2 _ hard
    rw [restore] at covered
    have hx : render r (unpack a x) = l++v :=
      (agree x (preserved mem (by simp))).symm.trans split.eq
    have ht : render rows t = render r (expand a t) :=
      expandReads agree (by intro y hy;exact preserved mem (by simp [hy]))
    rw [ht] at sorted
    exact sorted ▸ atBreak covered hx split.right
  else
    have cover := all_eq_true.mp checked.2 _ mem
    rw [safeOrder,Bool.or_eq_true,decide_eq_true_eq] at cover
    have plan := split.run _ (cover.resolve_left hard)
    simp only [render,flatMap_nil,append_nil] at plan
    rw [sorted] at plan
    exact (steps.seq plan).loosen (Nat.add_le_add_left good.1.1 _)

def recover (cmd : Row) (he : Holds n f e) (pack : Pack n f ts p w)
    (pm : p.Perm (range n)) (go : execute e ts cmd = some (us,k))
    (ok : protectedAt (flags ts) cmd k w d) : Script p (range n) (k+d) := by
  rw [protectedAt,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨plan,values,mem,valid⟩ := assign pack (pm.nodup_iff.mpr nodup_range) ok.1
  let r : Rows := fun j => values[j]?.getD []
  have bind : Binds r 0 values := bindRows _ _ _ (by intro j; simp [r])
  obtain ⟨m,eq⟩ := valid r 0 bind
  obtain ⟨step,⟨endPaint⟩⟩ := motionSound he cmd m go
  have h := all_eq_true.mp ok.2 plan mem
  rw [← eq] at pm ⊢
  exact usePossible h endPaint.sound pm step

#print axioms recover
end Pancakes.Direct.Trio
