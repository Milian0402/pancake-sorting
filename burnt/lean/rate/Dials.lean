import rate.Place
import rate.Clockwork

/-!
Expose the very same list of timed ends used by the trial selection
theorem. The frame and its two matchings can be built before asking
for any local block presentations.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

variable {xs ys : Word} {h i N A W : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

variable {x : Trim a} {y : Trim b} {ds la lb : Word}
    {J K : Nat} {keys : List Balance.Key} {es : List Clocks.End} {ws : List Clocks.Wheel}

open Assembly Phases Wiring Timing FinalSteps
variable {ps : List Piece} {keep : List Nat} {past : List Phase}
    {bad : Nat → Bool} {disp : List Phase → Display}
    {p : Pool xs.length h} {board : Dependencies.Board}
    {right : Nat → Bool} {r : Wiring.Local board p ps right} {us : List Interval}
    {part : Partition board (available p) us} {q : Parameters h}

noncomputable def eventsFor (w : Work r part q W) :=
  let ss := (us.map (w.f.segment board)).map (localize board q.R)
  Windows.install (cables r.guide r.distinct ss)
    (extra p ++ Clocks.axes p) (corrections r.guide r.distinct ss)

theorem dial_eq (w : Work r part q W) (budget : 10 ≤ W) (le : h ≤ xs.length) :
    (w.clock budget le).cells =
      columns q.ticks q.K q.keys (w.wheels ++ w.prior) (eventsFor w) := by
  rfl

theorem setup (x : Trim a) (y : Trim b) (v : Valid xs) (u : Valid ys)
    (ne : xs ≠ []) (ny : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (p : (bonds xs).Perm (base ++ both F ++ both red))
    (q : (bonds ys).Perm (base ++ both E ++ both blue))
    (len : base.length + 2*N = 2*xs.length) :
    ∃ (l : Displayed xs x y.lost base y.saved) (r : Displayed ys y x.lost base x.saved),
      Hardware xs ys x y N (boundary l.pieces) (boundary r.pieces) (exposedEnds xs x y.lost) := by
  obtain ⟨l⟩ := contract x y v p
  obtain ⟨r⟩ := contract y x u q
  obtain ⟨nd,pm,count⟩ := common_ends x y v u labels p q len
  exact ⟨l,r,ne,ny,.refl _,pm,nd,count,graph_of_display l (.refl _),graph_of_display r pm⟩

namespace Records

variable (data : Records x y ds J K keys ws es i)
    (gear : Hardware xs ys x y N la lb ds) (unique : keys.Nodup)

theorem joined (gear : Hardware xs ys x y N la lb ds) (unique : keys.Nodup) :
    ∀ e ∈ (data.table gear unique).joins, e.1 < ds.length ∧ e.2 < ds.length := by
  intro e m
  have supported := (data.support gear unique).1
  have l := supported.occupied _ (Arrows.member (fun _ => true) true m)
  have r := supported.occupied _ (Arrows.member (fun _ => true) false m)
  exact ⟨l.1,r.1⟩

end Records
end BurntLimit.Rate
