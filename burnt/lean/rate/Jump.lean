import rate.Straight
import rate.LocalInput

/-!
Project the contacts of executed rows to the original block indices.
A jump starts at one side of a sender. No two selected senders share
that block, and a free sender starts away from both sides of any
pending cut.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Assembly Incidences Phases Dependencies

def Jump (b : Dependencies.Board) (dir : Nat → Bool) (keep : List Nat)
    (done : Nat → Prop) (m n : Nat) :=
  ∃ x i y, Dependencies.Edge b keep x i y ∧ done x ∧
    m = x + (dir x).toNat ∧ n = y + (!dir y).toNat

variable {xs ys : Word} {h m n j : Nat} {ps : List Piece} {keep : List Nat}
    {past : List Phase} {bad : Nat → Bool} {p : Pool xs.length h}
    {b : Dependencies.Board} {dir : Nat → Bool} {done remaining : Nat → Prop}

local notation "D" => Reassembly.readout xs ys past
local notation "A" => Dependencies.input xs ys past D

theorem sender_gap (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys (Reassembly.readout xs ys) h past bad ps p)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)
    {x : Nat} (left : sends A keep x) (right : sends A keep (x+1)) : False := by
  obtain ⟨i,sel,loc⟩ := left
  obtain ⟨j,sel',loc'⟩ := right
  have sound := sound_input vx vy labels ok (Reassembly.positioned vy _ _)
  have length : x+1 < (A).vs.length := by
    obtain ⟨_,eq,_⟩ := loc'
    exact (List.getElem?_eq_some_iff.mp eq).choose
  apply Dependencies.adjacent sound ⟨ok.partition.symm,ok.spacing⟩ sel sel' loc loc'
  apply across vx vy pre ok length
  · rw [IdealRows.changes_eq ok]
    intro hit
    exact Bool.noConfusion ((IdealRows.real ok loc sel).symm.trans (List.mem_filter.mp hit).2)
  · rw [IdealRows.changes_eq ok]
    intro hit
    exact Bool.noConfusion ((IdealRows.real ok loc' sel').symm.trans (List.mem_filter.mp hit).2)

theorem jump_functional (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys (Reassembly.readout xs ys) h past bad ps p)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)
    (m n k : Nat) (left : Jump A dir keep done m n) (right : Jump A dir keep done m k) :
    n = k := by
  obtain ⟨x,i,y,l,_,fromL,rfl⟩ := left
  obtain ⟨u,j,v,r,_,fromR,rfl⟩ := right
  have first : sends A keep x := ⟨_,l.1,l.2.1⟩
  have second : sends A keep u := ⟨_,r.1,r.2.1⟩
  have gap : u ≠ x+1 := fun eq => sender_gap vx vy labels pre ok first (eq ▸ second)
  have gap' : x ≠ u+1 := fun eq => sender_gap vx vy labels pre ok second (eq ▸ first)
  have eq : x = u := by
    cases a : dir x <;> cases b : dir u <;> simp [a,b] at fromL fromR <;> omega
  subst u
  rw [(forward (sound_input vx vy labels ok (Reassembly.positioned vy _ _)) l r).2]

theorem jump_outside (apart : ∀ x, done x → ¬remaining x)
    (clear : ∀ x, done x → sends b keep x → ∀ v, remaining v →
      ¬((dir x = true ∧ v = x+1) ∨ (dir x = false ∧ x = v+1)))
    (pending : remaining j) (jump : Jump b dir keep done m n) : m ≠ j ∧ m ≠ j+1 := by
  obtain ⟨x,i,y,edge,old,rfl,_⟩ := jump
  have same : x ≠ j := fun eq => apart x old (eq.symm ▸ pending)
  have away := clear x old ⟨_,edge.1,edge.2.1⟩ _ pending
  cases d : dir x <;> simp [d] at away ⊢ <;> omega

end BurntLimit.Rate.Input
