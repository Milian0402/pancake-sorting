import rate.Access
import rate.Linked

/-!
Test the real bonds at each subround without reference to which
temporary seams are retained. The sheet supplies both endpoint slots.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open BandCode Runs Boxes Register Schedule.Sheet Clocks Freezing
namespace Mounting

variable {ps qs : Chain} {fixed other : Edges} {out : Int → Int} {n k r j h L t : Nat}
    {bands : Row → List Batching.Band} {rows : List Row} {code : List BandEntry}
    {D : Freezing.Data h L k r} {S : Signals} {v : State}
    {P : ∀ t, Freezing.Sheet n D S v t} {seed : Scan.Links} {clock : Row → Nat}

def before (clock : Row → Nat) (rows : List Row) (t : Nat) :=
  rows.filter (fun y => decide (clock y < t))

def pending (clock : Row → Nat) (rows : List Row) (t : Nat) :=
  rows.filter (fun y => decide (t ≤ clock y))

def Models (P : ∀ t, Freezing.Sheet n D S v t) (clock : Row → Nat)
    (out : Int → Int) (fixed : Edges) (rows : List Row) :=
  ∀ t < rounds h, ∀ a b,
    (a,b) ∈ fixed ++ joins out (before clock rows t) ++ cuts out (pending clock rows t) →
    (P t).real.bond (decode (-a)) (decode b)

theorem fused (real : Scan.Pieces ps) (sub : seed.Sublist (Scan.seams ps.reverse))
    (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out rows))
    (inv : ((fuse seed ps).flatMap bonds).Perm (other ++ cuts out rows)) :
    other.Perm (Scan.bondsAt seed ++ fixed) := by
  have pm := (Scan.fused_inventory real sub).trans List.perm_append_comm
  have akin := inv.symm.trans (pm.trans (stock.append_left _))
  rw [← List.append_assoc] at akin
  exact (List.perm_append_right_iff _).mp akin

theorem modeled (matchings : Models P clock out fixed rows)
    (time : t < rounds h) (extra : other.Perm (Scan.bondsAt seed ++ fixed))
    {done rest : List Row}
    (finished : done.Perm (before clock rows t))
    (due : rest.Perm (pending clock rows t))
    (stock : (qs.flatMap bonds).Perm (other ++ joins out done ++ cuts out rest)) :
    ∀ a b, (a,b) ∈ qs.flatMap bonds → (P t).Joined seed (decode (-a)) (decode b) := by
  have whole := stock.trans ((extra.append ((finished.map visit).flatMap_right _)).append
    ((due.map visit).flatMap_right _))
  rw [List.append_assoc (Scan.bondsAt seed),List.append_assoc (Scan.bondsAt seed)] at whole
  intro a b m
  rcases List.mem_append.mp (whole.subset m) with seam|old
  · exact Freezing.Sheet.seed_joined seam
  · exact .inl (matchings t time a b old)

end Mounting
end BurntLimit.Rate
