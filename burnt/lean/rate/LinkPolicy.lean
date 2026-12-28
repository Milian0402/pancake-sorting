import rate.InputOverlap
import rate.UniqueLink
import rate.LocalInput

/-!
One contact exclusion and uniqueness up to signed reversal suffice
for the input policy. The target argument and all trial choices are
internal to the implication.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks
open scoped Classical

namespace Input
open Dependencies Mounting

variable {xs ys : Word} {h i x y z lo hi : Nat} {u a : Word} {τ : Word → Nat} {fired : List Nat}
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length)
    (sys : Schedule.System xs ys h)

def Compatible : Prop :=
  ∀ d : ComponentOrder.View, ∀ rows z,
    let R := Possible vx vy labels ne hh hn sys d rows z
    let v := forwardWord sys d z
    (∀ i j p q, R i j → R p q → (p = i ∧ q = j) ∨ (p = -j ∧ q = -i)) ∧
    (∀ i j, R i j → (-i,-j) ∉ directed v ∧ (j,i) ∉ directed v)

theorem policy (condition : ∀ sys, Compatible vx vy labels ne hh hn sys) :
    Schedule.RedPolicy vx vy labels ne hh hn := by
  intro sys
  let m := model vx vy labels ne hh hn sys
  refine ⟨m.test,?_⟩
  intro plan w i good small
  obtain ⟨t,hf⟩ := Schedule.compile_exact vx vy labels ne hh hn sys.pre sys.wire sys.part
    (Reassembly.positioned vy xs sys.past) plan i good
  refine ⟨t,hf,accept vx vy labels ne hh hn sys ?_ i good small t⟩
  intro d rows z
  obtain ⟨one,safe⟩ := condition sys d rows z
  exact single_of_unique (fun _ _ hit => inside vx vy labels ne hh hn sys hit) one safe

end Input

def InputLinks : Prop :=
    ∀ h : Nat, ∀ hh : 4 ≤ h, ∀ n : Nat, ∀ xs : List Int,
      ∀ perm : (xs.map Int.natAbs).Perm (List.range' 1 n),
      let N := n - commonCount xs (sorted n)
      n ≤ 4*N → 20000*h^3*(h.log2+1) ≤ N.log2.log2 →
        ∀ le : h ≤ xs.length, ∀ vy : Valid (sorted n),
        ∀ labels : (xs.map Int.natAbs).Perm ((sorted n).map Int.natAbs),
        ∀ ne : sorted n ≠ [],
          ∀ sys, Input.Compatible (valid_of_labels perm) vy labels ne hh le sys

theorem red_of_links (h : InputLinks) : RedSchedules := by
  intro k hk n xs perm N cap bound le vy labels ne
  exact Input.policy _ _ _ _ _ _ (h k hk n xs perm cap bound le vy labels ne)

theorem geometry_of_links (h : InputLinks) : Geometry :=
  geometry_of_red (red_of_links h)

theorem rate_of_links (h : InputLinks) : Cubic :=
  rate_of_geometry (geometry_of_links h)

theorem limit_of_links (h : InputLinks) : TendsToThreeHalves diameter :=
  limit_of_geometry (geometry_of_links h)

end BurntLimit.Rate
