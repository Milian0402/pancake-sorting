import rate.BetweenCuts
import rate.SeamTags
import rate.OutsideBare
import rate.StackRows

/-! An outside return between distinct original rows would also have a short inside route with nonempty, unrepeated history. Separation rules it out. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Supports
namespace Schedule
variable {xs : Word} {h : Nat} {red E base more kept : Edges}
    {a : Roster red E h} {x : Trim a} {ds : Word}
    {hs : History} {c : Int → Nat}
    {l : Displayed xs x more base kept} {g : Graph x (boundary l.pieces) ds}
    {bounds : ∀ e ∈ hs, e.1 < ds.length ∧ e.2 < ds.length}
    {d : x.Routing (connections (label ds) hs)}

open BandCode Runs
namespace Sheet.Display
variable {s : Sheet l g bounds d c} {p : Display s}
    {fixed : Permanent.Plan s.layout.before a.out (s.retained.map Prod.fst)}
    {rows : List Row} {done todo : List (List Row)} {q : Point} {bnd : Nat}
    (z : Checkpoint p fixed done (rows::todo) q bnd)
open Register Freezing Clocks

open Mounting
variable {r : Nat} {code : List BandEntry}

variable {y : Row} {w u v : Word} {j k : Int}

theorem included_slot (mw : w ∈ y.1) (hit : j ∈ labelsOf (openings a.out w)) :
    j ∈ slotsOf a.out y.1 := by
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp hit
  apply List.mem_map_of_mem
  obtain ⟨z,mz,p⟩ := List.mem_flatMap.mp me
  exact List.mem_flatMap.mpr ⟨z,List.mem_flatten.mpr ⟨w,mw,mz⟩,p⟩

theorem isolate (m : y ∈ s.retained) (mu : u ∈ y.1) (mv : v ∈ y.1)
    (mj : j ∈ labelsOf (openings a.out u)) (mk : k ∈ labelsOf (openings a.out v))
    (path : Outside a.out (boundary l.pieces) s.blocks s.color s.skip (s.color y.2)
      (vertex (boundary l.pieces) j) (vertex (boundary l.pieces) k)) : u = v := by
  obtain ⟨hi,alive,eq⟩ := index_of_row m
  let pack := packed l s.split s.short
  let pos := place g pack bounds (opening s.split).subset (included s.split s.short)
  have mb : y.1 ∈ s.blocks := eq ▸ List.getElem_mem hi
  have nd : (slotsOf a.out y.1).Nodup := (List.pairwise_flatMap.mp pack.clean).1 _ mb
  have live : ∀ w ∈ y.1, w ≠ [] := fun w mw => (x.short w (block_live m mw)).1
  obtain ⟨t,lt,js,walk,once,usedHere,finish⟩ :=
    in_block (node := vertex (boundary l.pieces)) (f := g.frame) (decode := label ds) (hs := hs)
      live nd (fun _ mw _ _ => row_old m mw) (fun _ _ => seam_route m) mu mv mj mk
  obtain ⟨steps,track,valid⟩ := path.walk pack
  have hit {j : Int} (h : j ∈ slotsOf a.out y.1) :=
    used pack hi (x := j) (eq.symm ▸ h)
  have close := (s.separated y.2 hi y.2 hi rfl alive _ (hit (included_slot mu mj))
    _ (hit (included_slot mv mk)) steps track valid).2
  have own : ∀ e ∈ js, pack.model.owner (pos.name e) = y.2 := by
    intro e mem
    obtain ⟨_,m1,m2⟩ := usedHere _ mem
    rw [Slots.Placement.name,Slots.owner,Slots.key_code]
    rcases Nat.le_total (pos.position e.1) (pos.position e.2) with h|h
    · rw [Nat.min_eq_left h]
      exact pack.model.localSlot _ _ (hit m1)
    rw [Nat.min_eq_right h]
    exact pack.model.localSlot _ _ (hit m2)
  exact finish (close t js walk (Nat.le_trans (Nat.le_of_lt lt)
    (Nat.mul_le_mul_left 2 (s.short _ mb).2.2)) own once (fun _ m => (usedHere _ m).1)).1

def RowPlay (s : Sheet l g bounds d c) : Prop :=
  ∀ y ∈ s.retained, ∀ ps, Reference s y ps → ∀ w ∈ y.1, ∃ bs, Shows a.out w ps bs

theorem RowPlay.playable (act : RowPlay s) : Playable s := by
  intro y m ps ref
  exact stack_rows ref.1 (s.data m).2.1 (s.data m).2.2.1 (act y m ps ref)
    (separate_rows m ref (fun _ mu _ mv _ mj _ mk => isolate m mu mv mj mk))

end Sheet.Display
end Schedule
end BurntLimit.Rate
