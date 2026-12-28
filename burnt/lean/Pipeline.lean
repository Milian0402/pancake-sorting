import StartPieces
import LocalSteps
import InitialOrders
import SlotGraphs

/-!
Derive execution of a lane from its local data. The separation
of supports, choice of colors, and splitting of the starting stack
are performed before invoking the presentations of successive batches.
-/
namespace BurntLimit.Payment
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing

variable {src : Word} {h W n R L g : Nat} {free goal links kept base : Edges}
    {frame : Frame} {hs : History} {keep drop : Group} {out : Int → Int}
    {splits : Edges}

/-- Start with all signed piece orders. Each stage supplies its
presentation and local state change. The final layer has no unpaid
visits or contacts. No successful trajectory is specified. -/
def Stages (before : List Word) (out : Int → Int) (keep : Group) (n h R L : Nat) : Prop :=
  let P := Runs.initial before keep.flatten.flatten.length
    (openings out keep.flatten.flatten) (built out keep)
  Runs.Invariant n h R L P keep.length

theorem Stages.play (l : Layout src out splits drop)
    (hp : 0 < h) (big : Runs.start h R L (Runs.recordSize h R) ≤ n)
    (stages : Stages l.before out keep n h R L) :
    ∃ lay : Layout src out splits drop, Staged lay.after.flatten out keep n h R L := by
  obtain ⟨packets,bill,_,s,ms,dst,walk⟩ := (Runs.Invariant.iterate stages hp).walk hp big
    (by rw [Runs.initial_size,Runs.initial_count]; exact Nat.le_refl _)
  obtain ⟨after,perm,eq⟩ := Runs.initial_state ms
  rw [eq] at walk
  exact ⟨{l with after := after, order := perm},_,packets,bill,walk⟩

/-- Required local data at the block level. The split and the
surviving pieces are constructed independently. The classes may
be refined in any order respecting their original comparisons. -/
def Present (src : Word) (p : Lane free goal links h W) (base kept : Edges)
    (frame : Frame) (hs : History) (n R L : Nat) : Prop :=
  ∀ gs : List Group, gs.map List.flatten = p.paths ++ p.cycles →
    (∀ x ∈ gs.flatten, x ≠ [] ∧ x.length ≤ h ∧ x.flatten.length ≤ h*W) →
    ∃ (f : Slots gs.flatten.length (h*W)) (pos : f.Placement frame hs) (cls : Nat → Nat)
      (C : Nat), (∀ i < gs.flatten.length, cls i < C) ∧
      ∀ color skip, Scene.Refines cls color gs.flatten.length →
        (∀ i < gs.flatten.length, color i < C * palette (horizon h (h*W)) (h*W)) →
        f.Separate pos h color skip →
        let k := Blocks.kept gs.flatten skip
        ∀ l : Layout src p.out p.splits (dropped gs.flatten skip), l.after = l.before →
          (l.before.flatMap bonds).Perm (base ++ both kept ++ openings p.out k.flatten.flatten) →
          Stages l.before p.out k n h R L

theorem Lane.realize (p : Lane free goal links h W)
    (inv : (bonds src).Perm (base ++ both kept ++ both free))
    (hp : 0 < h) (wp : 0 < W) (big : Runs.start h R L (Runs.recordSize h R) ≤ n)
    (safe : Sparse frame g hs) (room : horizon h (h*W) + 2*(h*W) ≤ g)
    (plan : Present src p base kept frame hs n R L) :
    CanRun src p n R L := by
  intro gs split short
  obtain ⟨f,pos,cls,C,bound,stage⟩ := plan gs split short
  obtain ⟨color,tests,refines,small,ok,clear⟩ :=
    f.isolate hp (Nat.mul_pos hp wp) cls bound pos safe room
  refine ⟨tests,ok,?_⟩
  intro skip hits
  let d := dropped gs.flatten skip
  let k := Blocks.kept gs.flatten skip
  have part : (d ++ k).Perm gs.flatten := Blocks.partition _ _
  have flat := part.flatten.flatten
  have eq : gs.flatten.flatten = (p.paths ++ p.cycles).flatten := by
    rw [List.flatten_flatten,split]
  rw [eq] at flat
  obtain ⟨l,order,stock⟩ := p.layout inv flat
  have stages := stage color skip refines small (clear skip hits) l order stock
  exact Stages.play l hp big stages

end BurntLimit.Payment
