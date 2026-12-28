import rate.OnePair

/-!
Prescribed and reversible traversal of a row with one linked pair.
With at least two intervening visits even the order [-x,y] works:
put the pair in reverse display and use the two visits to turn the
remaining mark twice before reaching y.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection

theorem link_fits (a b c : Word) (x y p q : Int)
    (hp : p.natAbs = x.natAbs) (hq : q.natAbs = y.natAbs)
    (ok : if b = [] then q = y else p = x ∨ q = -y) :
    Fits (row a x b y c) [p,q] := by
  cases b with
  | nil =>
    rw [if_pos rfl] at ok
    rw [ok]
    rcases Int.natAbs_eq_natAbs_iff.mp hp with rfl|rfl
    · exact inputOutput ..
    · exact adjacentOutputs ..
  | cons z b =>
    rw [if_neg (List.cons_ne_nil z b)] at ok
    rcases ok with rfl | rfl
    · rcases Int.natAbs_eq_natAbs_iff.mp hq with rfl | rfl
      · exact inputOutput ..
      · exact inputsWithGap ..
    · rcases Int.natAbs_eq_natAbs_iff.mp hp with rfl | rfl
      · exact inputsWithGap ..
      · exact outputInputWithGap ..

theorem two_between (a v c : Word) (x z t y : Int) :
    Fits (row a x (z :: t :: v) y c) [-x,y] := by
  refine ⟨a,z :: (turn v ++ t :: c),.inr ?_⟩
  simp only [row,turn_cons,turn_nil,Int.neg_neg,List.append_assoc,List.cons_append,
    List.nil_append]
  apply prepend
  apply Plays.next [-y] _
  rw [show turn [-y] = [y] by simp]
  apply Plays.next [y] _
  change Plays (t :: (v ++ y :: c)) ((-y) :: (turn v ++ t :: c))
  apply Plays.next ((-y) :: turn v) c
  simpa using ready (v ++ y :: c)

theorem link_fits_full (a b c : Word) (x y p q : Int)
    (hp : p.natAbs = x.natAbs) (hq : q.natAbs = y.natAbs)
    (ok : if b = [] then q = y else p = x ∨ q = -y ∨ 2 ≤ b.length) :
    Fits (row a x b y c) [p,q] := by
  by_cases short : b.length < 2
  · apply link_fits a b c x y p q hp hq
    simpa [Nat.not_le_of_lt short] using ok
  obtain ⟨z,t,v,rfl⟩ : ∃ z t v, b = z::t::v := by
    cases b with
    | nil => contradiction
    | cons z b =>
      cases b with
      | nil => simp at short
      | cons t v => exact ⟨z,t,v,rfl⟩
  rcases Int.natAbs_eq_natAbs_iff.mp hp with rfl|rfl <;>
    rcases Int.natAbs_eq_natAbs_iff.mp hq with rfl|rfl
  · exact inputOutput ..
  · exact inputsWithGap ..
  · exact two_between ..
  · exact outputInputWithGap ..

theorem link_reverse (a b c : Word) (x y p q : Int)
    (hp : p.natAbs = x.natAbs) (hq : q.natAbs = y.natAbs)
    (ok : if b = [] then p = x else p = -x ∨ q = y ∨ 2 ≤ b.length) :
    Fits (turn (row a x b y c)) [p,q] := by
  rw [turnRow]
  have rev : Fits (row (turn c) (-y) (turn b) (-x) (turn a)) [-q,-p] := by
    apply link_fits_full _ _ _ _ _ _ _ (by simpa using hq) (by simpa using hp)
    by_cases empty : b = []
    · simp [empty] at ok ⊢
      exact ok
    · rw [if_neg empty] at ok
      rw [if_neg (by intro e; exact empty (by simpa using congrArg turn e))]
      simp [turn]
      omega
  simpa using rev.turnPiece

theorem link_either (a b c : Word) (x y p q : Int)
    (hp : p.natAbs = x.natAbs) (hq : q.natAbs = y.natAbs)
    (allowed : b = [] → p = -x → q = y) :
    Fits (row a x b y c) [p,q] ∨ Fits (turn (row a x b y c)) [p,q] := by
  rcases Int.natAbs_eq_natAbs_iff.mp hp with e | e
  · by_cases empty : b = []
    · exact .inr (link_reverse a b c x y p q hp hq (by rw [if_pos empty];exact e))
    exact .inl (link_fits a b c x y p q hp hq (by rw [if_neg empty];exact .inl e))
  · by_cases empty : b = []
    · exact .inl (link_fits a b c x y p q hp hq (by rw [if_pos empty];exact allowed empty e))
    exact .inr (link_reverse a b c x y p q hp hq (by rw [if_neg empty];exact .inl e))

end BurntLimit.Rate.Mounting
