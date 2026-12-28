import rate.Unjoined
import rate.Components

/-!
A link between two live slots at a fixed time is witnessed by a single
physical target piece. Its exposed ends span the piece in one direction
or the other, so phase stability applies to them.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Ledger Splices Phases Incidences Reassembly

variable {blue base : Edges} {out : Int → Int} {ws ds ts : Chain} {τ : Word → Nat}
    {n : Nat} {p q : Int} {s t : Slot} {w : Phases.Setting} {k : Phases.Kind}

private theorem span_slots {u : Word} {a b : Int}
    (l : a ∈ outside u) (r : b ∈ outside u) (ne : a ≠ b) :
    PhaseRows.Span u a (-b) ∨ PhaseRows.Span u b (-a) := by
  cases u with
  | nil => contradiction
  | cons i u =>
    have whole : PhaseRows.Span (i::u) i (-(-(i::u).getLastD 0)) := by
      rw [Int.neg_neg]
      exact ⟨[],u,rfl,List.getLast_mem (List.cons_ne_nil i u)⟩
    simp [outside] at l r
    rcases l with rfl|rfl <;> rcases r with rfl|rfl
    · exact (ne rfl).elim
    · exact .inl whole
    · exact .inr whole
    · exact (ne rfl).elim

theorem linked_transit (path : LinkedAt base out ws τ n p q)
    (stable : PhaseRows.Stable blue ds w k ts) (real : Scan.Pieces ts)
    (inside : ∀ a b, EdgeAt base out ws τ n (a,b) → (a,b) ∈ ts.flatMap bonds)
    (left : Live blue ds s) (right : Live blue ds t)
    (u : endpoint blue s = -out (-p)) (v : endpoint blue t = -out q)
    (ne : s.1 ≠ t.1) (nd : (blue.flatMap ports).Nodup)
    (bound1 : endpoint blue s ∈ boundary ts) (bound2 : endpoint blue t ∈ boundary ts) :
    PhaseRows.Transit (Orientation.display blue ds) w k s t := by
  obtain ⟨node,vertexAt,contract⟩ := contracted real
  have reached := path (fun i => node (out (-p)).natAbs = node i)
    (fun a b hit => by simp only [contract _ _ (inside a b hit)]) rfl
  have same : vertex (boundary ts) (endpoint blue s) = vertex (boundary ts) (endpoint blue t) := by
    rw [← vertexAt _ bound1,← vertexAt _ bound2,u,v,Int.natAbs_neg,Int.natAbs_neg]
    exact reached
  obtain ⟨z,mz,l,r⟩ := shared_piece bound1 bound2 same
  have diff : endpoint blue s ≠ endpoint blue t := fun eq => ne (congrArg Prod.fst
    (endpoint_inj nd (mem_names.mpr left.1) (mem_names.mpr right.1) eq))
  rcases span_slots l r diff with forward|backward
  · exact stable z mz s t left right forward
  · exact (stable z mz t s right left backward).symm

end BurntLimit.Rate.Mounting
