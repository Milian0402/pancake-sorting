import rate.NoSharing
import rate.SingleBand
import rate.ProvedBoards

/-! It suffices to realize each row separately at a group checkpoint. -/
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

variable {y : Row}

include z in
theorem distinct : rows.Nodup := by
  have indexed : (s.blocks.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have nd : s.retained.Nodup :=
    List.filter_sublist.nodup (indexed.of_map _ (fun a b ne eq => ne (by rw [eq])))
  have perm : p.groups.flatten.Perm s.retained := byType_perm p.tag s.retained
  rw [z.split,List.flatten_append,List.flatten_cons] at perm
  exact (List.nodup_append.mp (List.nodup_append.mp (perm.symm.nodup nd)).2.1).1

theorem marked_slot (my : y ∈ rows) (place : Located p.bands z.pieces [y])
    {b : Batching.Band} (mb : b ∈ p.bands y) {w : Word} (mw : w ∈ z.pieces)
    {i : Nat} (mi : i ∈ b.word.map Int.natAbs) (wi : i ∈ w.map Int.natAbs) :
    ∃ j ∈ slotsOf a.out y.1, j.natAbs ∈ w.map Int.natAbs := by
  obtain ⟨H⟩ := holders place
  have m : (y,b) ∈ Mounting.pairs p.bands [y] := Mounting.pair.mpr ⟨.head _,mb⟩
  have eq := key_of_item z.real (H.whole _ m) (List.mem_map_of_mem mw) (H.point m mi) wi
  obtain ⟨⟨j,k⟩,cut,hit⟩ := (p.work y ((at_class z).used my)).touched _ mb
  exact ⟨-j,List.mem_map_of_mem cut,by
    rw [Int.natAbs_neg]
    exact (same_key eq).1.subset (H.point m (Holders.ends hit).1)⟩

theorem combine (each : ∀ y ∈ rows, Located p.bands z.pieces [y]) :
    Located p.bands z.pieces rows := by
  apply Mounting.assemble z.real rows p.bands (distinct z) each
  · intro y my u mu b mb e me w mw i mi j mj wi wj
    obtain ⟨l,ml,one⟩ := marked_slot z my (each y my) mb mw mi wi
    obtain ⟨r,mr,two⟩ := marked_slot z mu (each u mu) me mw mj wj
    exact no_sharing z my mu mw ml mr one two
  · intro y my b mb empty
    obtain ⟨_,_,hit⟩ := (p.work y ((at_class z).used my)).touched _ mb
    rw [empty] at hit
    contradiction

end Sheet.Display
end Schedule
end BurntLimit.Rate
