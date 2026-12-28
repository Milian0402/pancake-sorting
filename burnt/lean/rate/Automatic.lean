import rate.Isolated
import rate.ByTime
import rate.ModelBonds
import rate.GuardedBands

/-!
Derive the locations after freezing from one placement before the
group, using the matching and anchor marks of each provisional sheet.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open BandCode Runs Boxes Register Schedule.Sheet Clocks Freezing
namespace Mounting

variable {ps qs : Chain} {fixed other : Edges} {out : Int → Int} {n k r j h L t : Nat}
    {bands : Row → List Batching.Band} {rows : List Row} {code : List BandEntry}
    {D : Freezing.Data h L k r} {S : Signals} {v : State}
    {P : ∀ t, Freezing.Sheet n D S v t} {seed : Scan.Links} {clock : Row → Nat}

def Anchored (P : ∀ t, Freezing.Sheet n D S v t) (out : Int → Int)
    (fixed : Edges) (bands : Row → List Batching.Band) (rows : List Row) :=
  ∃ clock : Row → Nat, (∀ y ∈ rows, clock y < rounds h) ∧
    Models P clock out fixed rows ∧ ∀ t < rounds h,
    Marks bands (rows.filter (fun y => decide (clock y = t))) D v t

theorem automatic (real : Scan.Pieces ps) (sub : seed.Sublist (Scan.seams ps.reverse))
    (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out rows))
    (common : Same bands out r code rows) (place : Located bands ps rows)
    (plan : Anchored P out fixed bands rows) (clear : Freezing.Clear P seed)
    (inv : ((fuse seed ps).flatMap bonds).Perm (other ++ cuts out rows)) :
    ∃ parts : List (List Row), parts.flatten.Perm rows ∧ parts.length ≤ rounds h ∧
      Pictures bands out ((fuse seed ps).flatten.map Int.natAbs) other parts := by
  obtain ⟨clock,cap,coverage,marks⟩ := plan
  obtain ⟨parts,perm,size,times⟩ := by_time clock rows cap
  have extra := fused real sub stock inv
  have first := (fuse_spec seed real).2.1
  refine ⟨parts,perm,size,pictures (r := r) (code := code) ?_
    (fun z m => common z (perm.subset m)) first (.refl _)
    (inv.trans (((perm.map visit).symm.flatMap_right _).append_left _))⟩
  intro prior now later split
  obtain ⟨active,t,time,hit,done,rest⟩ := times prior now later split
  refine ⟨active,?_⟩
  intro us live bill
  have anch := marks t time
  rw [← hit] at anch
  apply isolated clear time (modeled coverage time extra done rest bill) anch live
  intro y my b mb
  have member : y ∈ rows := (List.mem_filter.mp (hit ▸ my)).1
  refine ⟨long common member mb,?_⟩
  intro e m
  apply bill.symm.subset
  rcases List.mem_append.mp (guarded real stock common place member mb m) with old|cut
  · exact List.mem_append_left _ (List.mem_append_left _
      (extra.symm.subset (List.mem_append_right _ old)))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,
      List.mem_map_of_mem (List.mem_append_left _ my),cut⟩)

end Mounting
end BurntLimit.Rate
