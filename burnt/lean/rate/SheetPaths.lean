import rate.SlotSheets

/-!
Pass from directed intervals to the physical connected components.
A walk that uses each item in transit always continues in the same
orientation. Connectivity alone suffices for separation of the marks.
-/
namespace BurntLimit.Rate.Freezing
open Clocks Scan

variable {n h k r L t : Nat} {D : Data h L k r} {v : State} {S : Signals}
    {x y z : Nat} {xs : List Nat} {A : Track}
    {M : Roads n D S v} {G : Diagram n (D.instrument S) v}

namespace Track

theorem Path.append (p : A.Path x xs y) (e : A.step y z) : A.Path x (xs ++ [y]) z := by
  induction p with
  | halt => exact .next e (.halt _) (by simp)
  | next q _ _ ih => exact .next q (ih e) (by simp)

theorem Path.dropLast (p : A.Path x xs y) (e : A.step z y) (ne : xs ≠ []) :
    ∃ ys, A.Path x ys z := by
  induction p with
  | halt => contradiction
  | @next a b c l edge rest _ ih =>
    by_cases empty : l = []
    · subst l; cases rest
      rw [A.backward edge e]
      exact ⟨_,.halt _⟩
    obtain ⟨ys,path⟩ := ih e empty
    exact ⟨_,.next edge path (by simp)⟩

def Comparable (A : Track) (x y : Nat) := (∃ l, A.Path x l y) ∨ ∃ l, A.Path y l x

theorem Comparable.next (p : A.Comparable x y) (q : A.step y z ∨ A.step z y) :
    A.Comparable x z := by
  rcases p with ⟨l,u⟩|⟨l,u⟩ <;> rcases q with e|e
  · exact .inl ⟨_,Path.append u e⟩
  · by_cases empty : l = []
    · subst l; cases u; exact .inr ⟨_,.next e (.halt _) (by simp)⟩
    exact .inl (Path.dropLast u e empty)
  · cases u with
    | halt => exact .inl ⟨_,.next e (.halt _) (by simp)⟩
    | next h rest _ => rw [A.forward e h]; exact .inr ⟨_,rest⟩
  · exact .inr ⟨_,.next e u (by simp)⟩

end Track

namespace Sheet
variable {P : Sheet n D S v t} {frozen : Links} {a b : Slot}

/-- Connectivity of physical items, permitting arbitrary changes of
direction and backtracking. -/
inductive Connected (P : Sheet n D S v t) (frozen : Links) (i : Nat) : Nat → Prop
  | root : Connected P frozen i i
  | cross {a b : Slot} : Connected P frozen i a.1 → P.Joined frozen a b →
      Connected P frozen i b.1

theorem Connected.directed (p : P.Connected frozen x y)
    (live : ∀ e ∈ frozen, D.unmarked v e) :
    (P.road.retain frozen).Comparable x y := by
  induction p with
  | root => exact .inl ⟨_,.halt _⟩
  | cross _ q ih => exact ih.next (q.directed live)

/-- A traversal leaves through the other end of the item just entered. -/
inductive Through (P : Sheet n D S v t) (frozen : Links) : Nat → Slot → Slot → Prop
  | here (a : Slot) : Through P frozen 0 a a
  | step {a b c : Slot} {d : Nat} (e : P.Joined frozen a (turn b))
      (rest : Through P frozen d b c) : Through P frozen (d+1) a c

theorem Through.directed {d : Nat} (path : P.Through frozen d a b)
    (live : ∀ e ∈ frozen, D.unmarked v e) :
    let A := P.road.retain frozen
    (P.combined.Chosen a → ∃ xs, xs.length = d ∧ A.Path a.1 xs b.1) ∧
    (¬P.combined.Chosen a → ∃ xs, xs.length = d ∧ A.Path b.1 xs a.1) := by
  induction path with
  | here => exact ⟨fun _ => ⟨[],rfl,.halt _⟩,fun _ => ⟨[],rfl,.halt _⟩⟩
  | @step a b c d e _ ih =>
    have joined : P.combined.bond a (turn b) := by
      rcases e with old|⟨l,m,q⟩
      · exact .inl old
      · exact .inr ⟨l,live l m,q⟩
    have same := Pairing.opposite joined
    rw [Pairing.chosen_turn,Classical.not_not] at same
    constructor
    · intro yes
      obtain ⟨xs,len,old⟩ := ih.1 (same.mp yes)
      exact ⟨a.1::xs,by rw [List.length_cons,len],.next (e.forward live yes) old (by simp)⟩
    · intro no
      have off : ¬ P.combined.Chosen b := fun u => no (same.mpr u)
      obtain ⟨xs,len,old⟩ := ih.2 off
      have backward := e.symm.forward live ((P.combined.chosen_turn b).mpr off)
      exact ⟨xs ++ [b.1],by simp [len],Track.Path.append old backward⟩

theorem Through.no_cycle {d : Nat} (path : P.Through frozen d a b)
    (live : ∀ e ∈ frozen, D.unmarked v e)
    (clean : (P.road.retain frozen).Acyclic) (same : a.1 = b.1) : d = 0 := by
  obtain ⟨f,g⟩ := path.directed live
  by_cases yes : P.combined.Chosen a
  · obtain ⟨xs,len,p⟩ := f yes
    rw [same] at p
    rw [← len,clean.open_path p]; rfl
  · obtain ⟨xs,len,p⟩ := g yes
    rw [same] at p
    rw [← len,clean.open_path p]; rfl

end Sheet

/-- At every time the remaining physical graph has only open components.
In a subround each such component contains at most one active band. -/
structure Clear (sheets : ∀ t, Sheet n D S v t) (frozen : Links) : Prop where
  forest : ∀ j ≤ rounds h, ∀ {d : Nat} {a b : Slot},
    (sheets j).Through frozen d a b → a.1 = b.1 → d = 0
  isolated : ∀ j < rounds h, ∀ a ∈ D.bands, ∀ b ∈ D.bands,
    v a.row = j → v b.row = j → (sheets j).Connected frozen a.item b.item → a = b

theorem clear (sheets : ∀ t, Sheet n D S v t)
    (cover : Roads.Covers (fun t => (sheets t).road) G) : Clear sheets G.frozen := by
  constructor
  · intro j time d a b path
    exact path.no_cycle G.avoids_marks (cover.opened time)
  · intro j time a ma b mb ta tb path
    rcases path.directed G.avoids_marks with ⟨xs,p⟩|⟨xs,p⟩
    · exact cover.separated time a ma b mb ta tb xs p
    · exact (cover.separated time b mb a ma tb ta xs p).symm

end BurntLimit.Rate.Freezing
