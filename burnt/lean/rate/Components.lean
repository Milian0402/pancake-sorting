import rate.Isolate

/-!
The contraction does not identify slots of different pieces.
Consequently any item predicate preserved by physical bonds descends
to a predicate on the contracted vertices.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Splices Incidences

variable {ps : Chain} {u v : Int}

theorem shared_piece (mu : u ∈ boundary ps) (mv : v ∈ boundary ps)
    (eq : vertex (boundary ps) u = vertex (boundary ps) v) :
    ∃ w ∈ ps, u ∈ outside w ∧ v ∈ outside w := by
  induction ps with
  | nil => contradiction
  | cons w ps ih =>
    change u ∈ outside w ++ boundary ps at mu
    change v ∈ outside w ++ boundary ps at mv
    change vertex (outside w ++ boundary ps) u = vertex (outside w ++ boundary ps) v at eq
    unfold vertex at eq
    rw [List.idxOf_append,List.idxOf_append] at eq
    have size : (outside w).length = 0 ∨ (outside w).length = 2 := by
      cases w <;> simp [outside]
    by_cases left : u ∈ outside w
    · by_cases right : v ∈ outside w
      · exact ⟨_,.head _,left,right⟩
      rw [if_pos left,if_neg right] at eq
      have := List.idxOf_lt_length_iff.mpr left
      omega
    by_cases right : v ∈ outside w
    · rw [if_neg left,if_pos right] at eq
      have := List.idxOf_lt_length_iff.mpr right
      omega
    rw [if_neg left,if_neg right] at eq
    obtain ⟨z,mz,l,r⟩ := ih ((List.mem_append.mp mu).resolve_left left)
      ((List.mem_append.mp mv).resolve_left right) (by unfold vertex;omega)
    exact ⟨z,.tail _ mz,l,r⟩

private theorem slot_item {w : Word} (m : u ∈ outside w) :
    u.natAbs ∈ w.map Int.natAbs := by
  cases w with
  | nil => contradiction
  | cons i ws =>
    rcases List.mem_cons.mp m with rfl|m
    · exact .head _
    rw [List.mem_singleton.mp m,Int.natAbs_neg]
    exact List.mem_map_of_mem (List.getLast_mem (List.cons_ne_nil i ws))

theorem descend (real : Scan.Pieces ps) (P : Nat → Prop)
    (step : ∀ a b, (a,b) ∈ ps.flatMap bonds → P a.natAbs → P b.natAbs)
    {u v : Int} (mu : u ∈ boundary ps) (mv : v ∈ boundary ps)
    (eq : vertex (boundary ps) u = vertex (boundary ps) v)
    (hu : P u.natAbs) : P v.natAbs := by
  obtain ⟨w,mw,l,r⟩ := shared_piece mu mv eq
  exact spread real step mw (slot_item l) (slot_item r) hu

end BurntLimit.Rate.Mounting
