import rate.LocalTests

namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks
open scoped Classical

namespace Input
open Dependencies Reassembly

variable {b : Dependencies.Board} {ps : List Piece} {keep : List Nat}
    {dir : Nat → Bool} {lo hi z : Nat} {i : Int} {d : Centers.Dir}

/-- Mark exactly the senders that survive sampling and pruning. -/
def sends (b : Dependencies.Board) (keep : List Nat) (x : Nat) : Prop :=
  ∃ i ∈ keep, At b x (tailSlot b.d i)

noncomputable def board (b : Dependencies.Board) (dir : Nat → Bool) (keep : List Nat) :
    Centers.Board where
  tail i := if Has b i.toNat then some (if dir i.toNat then .right else .left) else none
  double i := Has b i.toNat ∧ Head b i.toNat
  marked i := decide (sends b keep i.toNat)

theorem has : Centers.Has (board b dir keep) i ↔ Has b i.toNat := by
  by_cases a : Has b i.toNat <;> simp [Centers.Has,board,a]

theorem to_left : (board b dir keep).tail i = some .left ↔
    Has b i.toNat ∧ dir i.toNat = false := by
  cases e : dir i.toNat <;> by_cases a : Has b i.toNat <;> simp [board,e,a]

theorem to_right : (board b dir keep).tail i = some .right ↔
    Has b i.toNat ∧ dir i.toNat = true := by
  cases e : dir i.toNat <;> by_cases a : Has b i.toNat <;> simp [board,e,a]

theorem marked : (board b dir keep).marked i = true ↔ sends b keep i.toNat := by
  simp [board]

theorem interval
    (aligned : Aligned b ps dir)
    (fits : ∀ z, lo ≤ z → z < hi → Fit ps z 2)
    (available : ∀ z, lo ≤ z → z ≤ hi → Late b z ∨ sends b keep z)
    (spacing : ∀ x y, lo ≤ x → x < y → y ≤ hi →
      (∀ z, x < z → z < y → ¬ Has b z) → sends b keep x → sends b keep y → False)
    (back : ∀ x y, lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi →
      Has b x → Head b x →
      ((dir x = true ∧ x = y+1) ∨ (dir x = false ∧ y = x+1)) →
      Has b y ∧ dir x = dir y) :
    Centers.Interval (board b dir keep) lo hi := by
  constructor
  · intro x y a c e _ _ gap m n
    apply spacing x.toNat y.toNat (by omega) (by omega) (by omega) _ (marked.mp m) (marked.mp n)
    intro z left right h
    exact gap z (by omega) (by omega) (has.mpr (by simpa))
  · intro x a c t m
    have h := has.mp t
    have late := (available x.toNat (by omega) (by omega)).resolve_right
      (fun v => Bool.false_ne_true (m.symm.trans (marked.mpr v)))
    exact ⟨h,late.resolve_left (fun g => g h)⟩

  · intro x a c dbl at_x
    have t := (to_left.mp at_x).2
    obtain ⟨hit,face⟩ := back x.toNat (x+1).toNat (by omega) (by omega) (by omega) (by omega)
      dbl.1 dbl.2 (.inr ⟨t,by omega⟩)
    exact to_left.mpr ⟨hit,face.symm.trans t⟩
  · intro x a c dbl at_x
    have t := (to_right.mp at_x).2
    obtain ⟨hit,face⟩ := back x.toNat (x-1).toNat (by omega) (by omega) (by omega) (by omega)
      dbl.1 dbl.2 (.inl ⟨t,by omega⟩)
    exact to_right.mpr ⟨hit,face.symm.trans t⟩
  · intro x a c dbl at_x at_y
    obtain ⟨m,r⟩ := to_right.mp at_y
    have l := (to_left.mp at_x).2
    have face := aligned (x-1).toNat x.toNat (.inl ⟨r,by omega,fits _ (by omega) (by omega)⟩)
      m dbl.1 dbl.2
    exact Bool.false_ne_true (l.symm.trans (face.symm.trans r))
  · intro x a c dbl at_x at_y
    obtain ⟨m,l⟩ := to_left.mp at_y
    have r := (to_right.mp at_x).2
    have face := aligned (x+1).toNat x.toNat (.inr ⟨l,by omega,fits _ (by omega) (by omega)⟩)
      m dbl.1 dbl.2
    exact Bool.false_ne_true (l.symm.trans (face.trans r))

end Input
end BurntLimit.Rate
