import rate.OrderedBlocks

/-!
Derive two layouts with bounded loss from the same clock trial and
join history. For the implication to Geometry the layouts can be
arbitrary, subject to the separation and time invariants.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Assembly Phases Wiring Timing FinalSteps Readings Clocks
namespace Schedule
variable {xs ys : Word} {h i W : Nat} {ps : List Piece} {keep fired : List Nat}
    {past : List Phase} {display : Display} {ws : List Wheel} {es : List End} {marks : Word}

namespace Sequence
variable {s : Sequence xs ys past keep display h ws es i marks}
    (b : s.Bound fired)
    (l : Displayed xs (s.x fired) (s.y fired).lost (common xs ys) (s.y fired).saved)
    (r : Displayed ys (s.y fired) (s.x fired).lost (common xs ys) (s.x fired).saved)
    (gear : Hardware xs ys (s.x fired) (s.y fired) (Incidences.size xs ys)
      (boundary l.pieces) (boundary r.pieces) (s.names fired))

noncomputable def leftRoute :=
  (b.data.input gear (clocks h).unique).routing
    (both_safe (b.data.table gear (clocks h).unique)).1 (Rate.reach h)
noncomputable def rightRoute :=
  (b.data.goal gear (clocks h).unique).routing
    (both_safe (b.data.table gear (clocks h).unique)).2 (Rate.reach h)

abbrev LeftSheet :=
  Sheet l gear.redGraph (b.data.joined gear (clocks h).unique) (leftRoute b l r gear) s.left.time
abbrev RightSheet :=
  Sheet r gear.blueGraph (b.data.joined gear (clocks h).unique) (rightRoute b l r gear) s.right.time

def Paired : Prop :=
  (∃ t : LeftSheet b l r gear,
    t.blocks.length ≤ (leftRoute b l r gear).paths.length + 2*(xs.length/h)) ∧
  (∃ t : RightSheet b l r gear,
    t.blocks.length ≤ (rightRoute b l r gear).paths.length + 2*(ys.length/h))

private theorem amount {w : Word} {base kept red : Edges}
    (inv : (bonds w).Perm (base ++ both kept ++ both red)) : red.length ≤ w.length := by
  have eq := inv.length_eq
  rw [bond_length,List.length_append,both_length] at eq
  omega

theorem pair (hp : 0 < h)
    (red : (bonds xs).Perm (common xs ys ++ both (Incidences.installed xs ys past) ++
      both (active xs ys past)))
    (blue : (bonds ys).Perm (common xs ys ++ both (picked xs ys keep) ++
      both (unpicked xs ys keep))) : Paired b l r gear := by
  have joint := both_safe (b.data.table gear (clocks h).unique)
  have cut := (s.y fired).supply red
  have make := (s.x fired).supply blue
  exact ⟨Sheet.construct l _ _ _ hp cut (amount cut) s.left.same
      (Classes.links _ _ gear b.red) s.left.bound joint.1,
    Sheet.construct r _ _ _ hp make (amount make) s.right.same
      (Classes.links _ _ gear b.blue) s.right.bound joint.2⟩

def Play : Prop :=
  (∀ t : LeftSheet b l r gear, Stages s.a.out xs.length h t.retained t.color t.layout.before) ∧
  (∀ t : RightSheet b l r gear, Stages s.b.out ys.length h t.retained t.color t.layout.before)

theorem directions
    (play : ∀ l r gear, Play b l r gear) :
    Directions b.data (clocks h).unique xs ys (common xs ys) (Incidences.size xs ys) := by
  intro l r gear
  obtain ⟨left,right⟩ := play l r gear
  exact ⟨Sheet.work s.left.same (Classes.links _ _ gear b.red) s.left.bound left,
    Sheet.work s.right.same (Classes.links _ _ gear b.blue) s.right.bound right⟩

end Sequence

end Schedule
end BurntLimit.Rate
