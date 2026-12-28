import rate.Composition

/-!
A coloring of the physical ends determines a direction on every row.
Each cut and each prescribed contact crosses from one color to the
other. Two successive crossings preserve the output color seen at a
visit. The same choice works for every possible set of deletions.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

namespace Polarity
open Thinning

variable {red blue : Edges} {out : Int → Int} {row : Word} {h : Nat}
    {a : Roster red blue h} {c : Int → Bool}

def Crosses (c : Int → Bool) (es : Edges) :=
  ∀ e ∈ es, c (-e.1) ≠ c e.2

theorem Crosses.both {es : Edges} (hc : Crosses c es) : Crosses c (Tally.both es) := by
  intro e m
  obtain ⟨p,hp,u⟩ := List.mem_flatMap.mp m
  rcases List.mem_cons.mp u with rfl|u
  · exact hc _ hp
  · rw [List.mem_singleton.mp u]
    simpa using (hc _ hp).symm

theorem endpoints (ne : row ≠ []) (cuts : Crosses c (openings out row))
    (made : Crosses c (internal out row)) :
    c (entry out row) ≠ c (exitSlot out row) := by
  induction row with
  | nil => contradiction
  | cons x xs ih =>
    have head : c (-out x) ≠ c (-out (-x)) :=
      cuts (out x,-out (-x)) (by simp [openings,bond])
    cases xs with
    | nil =>
      simpa [entry,exitSlot] using head.symm
    | cons y ys =>
      have join : c (-out x) ≠ c (-out (-y)) :=
        made (out x,-out (-y)) (by simp [internal,joins,bond])
      have cutTail : Crosses c (openings out (y::ys)) := by
        intro e he
        exact cuts _ (List.mem_append_right (bond (out x) (-out (-x))) he)
      have madeTail : Crosses c (internal out (y::ys)) := by
        intro e he
        apply made
        rw [internal,joins]
        exact List.mem_append_right _ he
      have tail := ih (by simp) cutTail madeTail
      have first : c (entry out (x::y::ys)) = c (entry out (y::ys)) := by
        change c (-out (-x)) = c (-out (-y))
        cases f : c (-out x) <;> simp [f] at head join <;> simp [head,join]
      rw [first]
      exact tail

theorem crosses_row (color : Crosses c (red ++ blue)) (m : row ∈ a.rows) :
    c (entry a.out row) ≠ c (exitSlot a.out row) := by
  apply endpoints (a.short _ m).1
  · intro e me
    apply color.both
    rw [both_append]
    apply List.mem_append_left
    exact a.cuts.subset (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,me⟩))
  · intro e me
    apply color.both
    rw [both_append]
    apply List.mem_append_right
    exact a.installed.subset (List.mem_flatMap.mpr ⟨_,m,me⟩)

def direction (out : Int → Int) (c : Int → Bool) (row : Word) : Bool :=
  c (exitSlot out row)

theorem aligned (color : Crosses c (red ++ blue)) {offset : Nat} {fired : List Nat}
    (m : row ∈ (trim a offset fired (direction a.out c)).live) :
    c (entry a.out row) = false ∧ c (exitSlot a.out row) = true := by
  obtain ⟨w,mw,_,rfl⟩ := live_iff.mp m
  have neq := crosses_row color mw
  have e : entry a.out (flip w) = exitSlot a.out w := by
    rw [entry,exitSlot,Scan.first_turn,Int.neg_neg]
  have f : exitSlot a.out (flip w) = entry a.out w := by
    rw [entry,exitSlot,show (flip w).getLastD 0 = -w.headD 0 by
      have := Scan.turn_last w; omega]
  cases t : c (exitSlot a.out w) <;> simp [t] at neq <;>
    simp [orient,direction,t,e,f,neq]

/-- Any surviving role has the color of its physical slot. -/
theorem role (color : Crosses c (red ++ blue)) {offset : Nat} {fired : List Nat}
    {z : Int} {side : Bool} (stamp : c z = side)
    (m : z ∈ tips a.out (trim a offset fired (direction a.out c)).live) :
    z ∈ (trim a offset fired (direction a.out c)).live.map (Arrows.endAt a.out side) := by
  obtain ⟨w,mem,h⟩ := List.mem_flatMap.mp m
  have oriented := aligned color mem
  apply List.mem_map.mpr
  refine ⟨w,mem,?_⟩
  rw [← stamp]
  rcases List.mem_cons.mp h with rfl|u
  · rw [oriented.1]; rfl
  · rw [List.mem_singleton.mp u,oriented.2]; rfl

theorem monochrome (color : Crosses c (red ++ blue)) {offset : Nat} {fired : List Nat}
    (m : row ∈ (trim a offset fired (direction a.out c)).live) :
    ∀ x ∈ row, c (-a.out x) = true ∧ c (-a.out (-x)) = false := by
  let t := trim a offset fired (direction a.out c)
  have cut : Crosses c (openings a.out row) := by
    intro e me
    have old := (t.inventory []).subset (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨row,m,me⟩))
    rw [List.append_nil] at old
    exact color.both _ (by rw [both_append];exact List.mem_append_left _ old)
  have made : Crosses c (internal a.out row) := by
    intro e me
    have inside : e ∈ both t.saved := by
      rw [Trim.saved,(made_all _ _).1]
      exact List.mem_flatMap.mpr ⟨row,m,me⟩
    exact color.both _ (by rw [both_append];exact List.mem_append_right _ (t.stock.subset
      (List.mem_append_left _ inside)))
  have head := (aligned color m).1
  clear m
  induction row with
  | nil => simp
  | cons x xs ih =>
    change c (-a.out (-x)) = false at head
    have left := cut (a.out x,-a.out (-x)) (by simp [openings,bond])
    have first : c (-a.out x) = true := by simpa [head] using left
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨first,head⟩
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have join := made (a.out x,-a.out (-y)) (by simp [internal,joins,bond])
      have next : c (entry a.out (y::ys)) = false := by
        change c (-a.out (-y)) = false
        simpa [first] using join
      exact ih (fun _ me => cut _ (List.mem_append_right (bond (a.out x) (-a.out (-x))) me))
        (fun _ me => made _ (by rw [internal,joins];exact List.mem_append_right _ me)) next i hi

end Polarity
end BurntLimit.Rate
