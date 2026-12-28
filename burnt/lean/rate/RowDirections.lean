import rate.LocalInput

/-!
The forward row contains its terminal. Every other visit on it is a
sender, and its physical tail faces in the direction recorded on the
input board.
-/
namespace BurntLimit.Rate.Input
open Assembly Wiring Phases Incidences Dependencies Payment

variable {xs ys : List Int} {h : Nat} (sys : Schedule.System xs ys h)
local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "R" => Dependencies.direction xs ys sys.past D

private theorem next_of_path {b : Dependencies.Board} {keep : List Nat} {x k z : Nat}
    {qs : List Timing.Link} (path : StringOf b keep x z qs)
    (m : k ∈ Wiring.red qs z) (ne : k ≠ z) : ∃ i y, Edge b keep k i y := by
  obtain ⟨_,_,p⟩ := path.visits m
  cases p with
  | done => contradiction
  | step edge _ => exact ⟨_,_,edge⟩

theorem directions {d : ComponentOrder.View} {z x : Nat} {keep : List Nat}
    {qs : List Timing.Link} (sub : keep ⊆ available sys.pool)
    (whole : Whole A keep ⟨x,z,qs⟩) (eq : d = ComponentOrder.view A sys.pool keep z) :
    z ∈ (forwardWord sys d z).map visitIndex ∧
    (∀ k ∈ (forwardWord sys d z).map visitIndex, k ≠ z →
      Dependencies.Has A k ∧ R k = (facing sys.wire.ok).choose k) := by
  have lt := Nat.lt_of_lt_of_le whole.inside sys.wire.inside
  rw [eq,forwardWord,canonical_eq sys.wire.pos (sys.wire.ok.sub sub) _ lt _ whole]
  simp only [List.map_map,Function.comp_def,sender_index]
  rw [show (fun x : Nat => x) = id from rfl,List.map_id]
  refine ⟨List.mem_append_right _ (.head _),?_⟩
  intro k m ne
  obtain ⟨i,y,e⟩ := next_of_path whole.walk m ne
  have seen := (facing sys.wire.ok).choose_spec.out k i y ⟨sub e.1,e.2⟩
  apply tail_direction _ seen
  · simp [tailSlot,onRight]
  · obtain ⟨site,hit,mem⟩ := e.2.1
    rw [siteAt,hit]
    exact sys.wire.ok.normal site (List.mem_of_getElem? hit) _ mem (sub e.1)

end BurntLimit.Rate.Input
