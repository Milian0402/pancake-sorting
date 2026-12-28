import rate.LinkTest

/-! Check connections on the original timed rows, before any common joins. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet BandCode Runs Boxes Register Clocks
namespace Mounting
variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {r h n k t : Nat} {code : List BandEntry}
    {bands : Row → List Batching.Band} {rows : List Row} {y z : Row} {b c : Batching.Band}
    {u w : Word} {x a : Int} {i j : Nat}

/-- Edges present at the chosen time in an unjoined execution. -/
def EdgeAt (base : Edges) (out : Int → Int) (ws : Chain) (τ : Word → Nat)
    (t : Nat) (e : Int × Int) : Prop :=
  e ∈ base ∨ ∃ w ∈ ws, (τ w < t ∧ e ∈ internal out w) ∨ (t < τ w ∧ e ∈ openings out w)

/-- Connectivity of the signed slots facing one another, after erasing
the openings of the current time. Use the invariant characterization of
connectivity so that contracting an initial piece costs no edges. -/
def LinkedAt (base : Edges) (out : Int → Int) (ws : Chain) (τ : Word → Nat)
    (t : Nat) (i j : Int) : Prop :=
  ∀ P : Nat → Prop,
    (∀ a b, EdgeAt base out ws τ t (a,b) → (P a.natAbs ↔ P b.natAbs)) →
    P (out (-i)).natAbs → P (out j).natAbs

def Refined (out : Int → Int) (ws : Chain) (c : Int → Nat) (τ : Word → Nat) : Prop :=
  ∀ u ∈ ws, ∀ v ∈ ws, c (entry out u) < c (entry out v) → τ u < τ v

theorem reverse_link {base : Edges} {ws : Chain} {τ : Word → Nat} {t : Nat} {i j : Int}
    (path : LinkedAt base out ws τ t i j) : LinkedAt base out ws τ t (-j) (-i) := by
  intro P step start
  rw [Int.neg_neg] at start
  apply Classical.byContradiction
  intro h
  exact path (fun x => ¬ P x) (fun u v m => not_congr (step u v m)) h start

/-- A test on the trimmed rosters and their fixed bonds, independent
of display, grouping, history, restarts or seam assignments. -/
def RosterTest (base : Edges) (out : Int → Int) (ws : Chain) (c : Int → Nat) : Prop :=
  ∀ τ, Refined out ws c τ → ∀ w ∈ ws, LinkTest w (LinkedAt base out ws τ (τ w))

end Mounting
end BurntLimit.Rate
