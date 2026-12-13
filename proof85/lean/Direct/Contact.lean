import Direct.Board

/-!
Contacts are asked in either direction around the cycle of labels.
`d = true` requests the predecessor. An existing contact with the same
direction and source precludes the query. A contact in the other direction
precludes a candidate, since the cycle has size at least three.
-/
namespace Pancakes.Direct.Boost
open List Tok

variable {a : Net} {p q l r marks u v : Row} {n i j k x y z : Nat} {w : Tally}
    {ts us vs : View} {e : Edges}

variable {c : Base a n p} {s : Board} {d : Bool}

def edge (d : Bool) (x y : Nat) : Nat × Nat :=
  if d then (y,x) else (x,y)

def free (e : Edges) (d : Bool) (x : Nat) : Bool :=
  !e.any (fun ij => (if d then ij.2 else ij.1) == x)

theorem free_iff : free e d x ↔ ∀ z, edge d x z ∉ e := by
  cases d <;> simp [free,edge] <;> grind

def candidate (e : Edges) (d : Bool) (x y : Nat) : Bool :=
  x != y && !linked e x y && free e (!d) y

def Related (c : Base a n p) (d : Bool) (x y : Nat) : Prop :=
  Step n (c.val (edge d x y).1) (c.val (edge d x y).2)

theorem Related.fromChild (c : Base a n p) (big : 4 ≤ i) (dir : i%4 < 2) :
    Related c (i%4 == 1) (i/4) i := by
  rcases (show i%4=0 ∨ i%4=1 by omega) with eq|eq
  · simp only [eq,Related,edge,show (0 == 1) = false by rfl, Bool.false_eq_true,if_false]
    rw [c.child big,eq]
    exact inc_step _ _
  · simp only [eq,Related,edge,beq_self_eq_true,if_true]
    rw [c.child big,eq]
    exact dec_step (c.lt _)

theorem Related.eq (h : Related c d x y) (hy : c.val z = c.val y) :
    Related c d x z := by
  cases d <;> simp [Related,edge,hy] at h ⊢ <;> exact h

theorem Related.append (h : Related c d x y) (a : Arrows c s)
    (hx : x ∈ ports s.ts) (hy : y ∈ ports s.ts) : Arrows c ⟨s.ts,edge d x y::s.e⟩ := by
  cases d
  · exact a.add hx hy h
  · exact a.add hy hx h

theorem Related.possible (h : Related c d x y) (start : Ready c w s)
    (hx : x ∈ ports s.ts) (fr : free s.e d x) :
    candidate s.e d x y := by
  have hn := c.hn
  have fr' := free_iff.mp fr
  simp only [candidate, Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',free_iff]
  cases d <;> simp [Related,edge] at h fr' ⊢
  · have ne : x ≠ y := by intro eq;subst x;unfold Step at h;omega
    refine ⟨⟨ne,?_⟩,?_⟩
    · simp [linked,fr' y]
      intro e
      have z := (start.arrows _ _ e).2.2
      unfold Step at h z;omega
    intro z hz
    obtain ⟨mz,_,he⟩ := start.arrows _ _ hz
    have eq := start.tiles.inject c.nd mz hx ((dec_unique he).symm.trans (dec_unique h))
    exact fr' y (eq ▸ hz)
  · have ne : x ≠ y := by intro eq;subst x;unfold Step at h;omega
    refine ⟨⟨ne,?_⟩,?_⟩
    · simp [linked,fr' y]
      intro e
      have z := (start.arrows _ _ e).2.2
      unfold Step at h z;omega
    intro z hz
    obtain ⟨_,mz,he⟩ := start.arrows _ _ hz
    have eq := start.tiles.inject c.nd mz hx
      ((inc_unique he (c.lt _)).symm.trans (inc_unique h (c.lt _)))
    exact fr' y (eq ▸ hz)

end Pancakes.Direct.Boost
