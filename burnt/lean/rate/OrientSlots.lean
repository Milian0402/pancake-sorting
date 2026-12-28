import rate.NoClashes

/-!
Orient a partial matching of physical item ends. Moving along a paired
edge and then crossing the item gives a partial injection on signed
slots. A directed walk cannot carry a slot to its own reverse. Each
undirected component can therefore be oriented consistently.
-/
namespace BurntLimit.Rate.Freezing

def turn (s : Slot) : Slot := (s.1,!s.2)

@[simp] theorem turn_turn (s : Slot) : turn (turn s) = s := by simp [turn]
@[simp] theorem turn_ne (s : Slot) : turn s ≠ s := by cases s; simp [turn]

structure Pairing where
  bond : Slot → Slot → Prop
  symmetric : ∀ {i j}, bond i j → bond j i
  proper : ∀ {i}, ¬ bond i i
  unique : ∀ {i j k}, bond i j → bond i k → j = k

namespace Pairing
open scoped Classical
variable {A : Pairing} {x y z : Slot} {n m : Nat}

inductive Route (A : Pairing) : Nat → Slot → Slot → Prop
  | here (s : Slot) : Route A 0 s s
  | step {n : Nat} {s t u : Slot} (e : A.bond s (turn t)) (tail : Route A n t u) :
      Route A (n+1) s u

theorem Route.trans (p : A.Route n x y) (q : A.Route m y z) :
    A.Route (n+m) x z := by
  induction p with
  | here => rwa [Nat.zero_add]
  | step e _ ih => rw [Nat.succ_add]; exact .step e (ih q)

theorem Route.rev (p : A.Route n x y) : A.Route n (turn y) (turn x) := by
  induction p with
  | here => exact .here _
  | @step n s t u e _ ih =>
    have h : A.Route 1 (turn t) (turn s) :=
      .step (by rw [turn_turn];exact A.symmetric e) (.here _)
    exact ih.trans h

theorem next_unique (p : A.bond x (turn y)) (q : A.bond x (turn z)) : y = z := by
  simpa only [turn_turn] using congrArg turn (A.unique p q)

theorem untwisted (A : Pairing) (n : Nat) (x : Slot) : ¬ A.Route n x (turn x) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    intro route
    generalize eq : turn x = y at route
    cases route with
    | here => exact turn_ne _ eq
    | @step l _ b _ edge rest =>
      subst y
      have flip := rest.rev
      rw [turn_turn] at flip
      generalize h : turn b = z at flip
      cases flip with
      | here =>
        rw [h] at edge
        exact A.proper edge
      | @step k _ c _ e q =>
        have same := next_unique edge e
        subst c z
        exact ih k (by omega) b q

def Aligned (A : Pairing) (x y : Slot) :=
  (∃ n, A.Route n x y) ∨ ∃ n, A.Route n y x

theorem Aligned.symm (p : A.Aligned x y) : A.Aligned y x := Or.symm p

theorem Aligned.refl (A : Pairing) (x : Slot) : A.Aligned x x := .inl ⟨0,.here _⟩

theorem Aligned.rev (p : A.Aligned x y) : A.Aligned (turn x) (turn y) := by
  rcases p with ⟨n,h⟩|⟨n,h⟩
  · exact .inr ⟨_,h.rev⟩
  · exact .inl ⟨_,h.rev⟩

theorem comparable (p : A.Route n x y) (q : A.Route m x z) : A.Aligned y z := by
  induction p generalizing m with
  | here => exact .inl ⟨_,q⟩
  | @step n s t u e path ih =>
    cases q with
    | here => exact .inr ⟨_,.step e path⟩
    | @step _ _ a _ h rest =>
      have same := next_unique e h
      subst a
      exact ih rest

theorem Aligned.trans (p : A.Aligned x y) (q : A.Aligned y z) : A.Aligned x z := by
  rcases p with ⟨n,l⟩|⟨n,l⟩ <;> rcases q with ⟨m,r⟩|⟨m,r⟩
  · exact .inl ⟨_,l.trans r⟩
  · simpa only [turn_turn] using (comparable l.rev r.rev).rev
  · exact comparable l r
  · exact .inr ⟨_,r.trans l⟩

theorem Aligned.ne (p : A.Aligned x (turn x)) : False := by
  rcases p with ⟨n,h⟩|⟨n,h⟩
  · exact A.untwisted n x h
  · exact A.untwisted n (turn x) (by rwa [turn_turn])

def contains (A : Pairing) (x : Slot) (i : Nat) := ∃ b, A.Aligned x (i,b)

theorem has (A : Pairing) (x : Slot) : ∃ i, A.contains x i :=
  ⟨x.1,x.2,Aligned.refl _ _⟩

noncomputable def root (A : Pairing) (x : Slot) := (A.has x).choose

private theorem root_eq (eq : A.contains x = A.contains y) : A.root x = A.root y := by
  unfold root
  have move (f g : Nat → Prop) (h : ∃ i, f i) (k : ∃ i, g i) (e : f = g) :
      h.choose = k.choose := by subst g; rfl
  exact move _ _ _ _ eq

theorem Aligned.same (p : A.Aligned x y) : A.root x = A.root y := by
  apply root_eq
  funext i
  apply propext
  constructor
  · rintro ⟨b,h⟩; exact ⟨b,p.symm.trans h⟩
  · rintro ⟨b,h⟩; exact ⟨b,p.trans h⟩

theorem root_turn (A : Pairing) (x : Slot) : A.root (turn x) = A.root x := by
  apply root_eq
  funext i
  apply propext
  constructor
  · rintro ⟨b,h⟩
    exact ⟨!b,by simpa only [turn_turn] using h.rev⟩
  · rintro ⟨b,h⟩; exact ⟨!b,h.rev⟩

def Chosen (A : Pairing) (x : Slot) := A.Aligned x (A.root x,true)

theorem Aligned.choose (p : A.Aligned x y) : A.Chosen x ↔ A.Chosen y := by
  unfold Chosen
  rw [p.same]
  exact ⟨p.symm.trans,p.trans⟩

theorem chosen_turn (A : Pairing) (x : Slot) : A.Chosen (turn x) ↔ ¬A.Chosen x := by
  unfold Chosen
  rw [root_turn]
  constructor
  · intro l r
    exact Aligned.ne (r.trans l.symm)
  · intro no
    obtain ⟨b,hit⟩ := (A.has x).choose_spec
    cases b
    · exact hit.rev
    · exact False.elim (no hit)

noncomputable def side (A : Pairing) (i : Nat) := decide (A.Chosen (i,true))

noncomputable def outgoing (A : Pairing) (i : Nat) : Slot := (i,A.side i)

theorem chosen (A : Pairing) (x : Slot) : A.Chosen x ↔ x = A.outgoing x.1 := by
  obtain ⟨i,b⟩ := x
  cases b with
  | true => simp [outgoing,side]
  | false =>
    change A.Chosen (turn (i,true)) ↔ (i,false) = A.outgoing i
    rw [chosen_turn]
    simp [outgoing,side]

theorem opposite (p : A.bond x y) : A.Chosen x ↔ ¬ A.Chosen y := by
  have same : A.Aligned x (turn y) :=
    .inl ⟨1,.step (by rwa [turn_turn]) (.here _)⟩
  rw [same.choose,chosen_turn]

noncomputable def track (A : Pairing) : Track where
  step i j := A.bond (A.outgoing i) (turn (A.outgoing j))
  forward p q := congrArg Prod.fst (next_unique p q)
  backward p q := congrArg Prod.fst (A.unique (A.symmetric p) (A.symmetric q))

theorem follows (p : A.bond x y) (hit : A.Chosen x) : A.track.step x.1 y.1 := by
  have h := (A.chosen x).mp hit
  have other := (A.chosen (turn y)).mp ((A.chosen_turn y).mpr ((opposite p).mp hit))
  change turn y = A.outgoing y.1 at other
  change A.bond _ _
  rw [← h,← other,turn_turn]
  exact p

theorem directed (p : A.bond x y) :
    A.track.step x.1 y.1 ∨ A.track.step y.1 x.1 := by
  by_cases hit : A.Chosen x
  · exact .inl (follows p hit)
  · exact .inr (follows (A.symmetric p) ((opposite (A.symmetric p)).mpr hit))

end Pairing
end BurntLimit.Rate.Freezing
