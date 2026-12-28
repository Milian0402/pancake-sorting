import rate.TagIndex
import rate.Anchors
import rate.UsedPorts
import rate.Eligible

/-! Build the marked items and the list of boundary coins from the actual group. -/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet BandCode Runs Boxes Register Clocks
namespace Mounting
variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {r h n k t : Nat} {code : List BandEntry}
    {bands : Row → List Batching.Band} {rows : List Row} {y z : Row} {b c : Batching.Band}
    {u w : Word} {x a : Int} {i j : Nat}

open Freezing
variable {L : Nat} {F : Scan.Ground} {good : Scan.Links}

theorem indexed (real : Scan.Pieces ps) (H : Holders bands rows ps)
    (common : Same bands out r code rows) (len : ∀ y ∈ rows, (visit y).length ≤ 2*h)
    (graph : ∀ x y, (x,y) ∈ fixed ++ Mounting.joins out rows ++ cuts out rows →
      F.Route x.natAbs y.natAbs 1 [])
    (sub : good.Sublist (Scan.seams ps.reverse))
    (ports : (Scan.ports good).Nodup) (safe : F.Safe (girth h L) good) :
    ∃ D : Freezing.Data h L rows.length r,
      D.ground = F ∧ D.good = good ∧ Nonempty (Indexing H D) := by
  obtain ⟨f,tag,clean,size,close⟩ := anchors (F := F) real H common len (by
    intro y my a b hit
    apply graph
    rcases List.mem_append.mp hit with cut|join
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem my,cut⟩)
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem my,join⟩)))
  obtain ⟨used,cap,touch⟩ := used_ports real H good sub
  obtain ⟨links,adj,nd,inside,touches,cover⟩ :=
    Freezing.eligible _ clean good H.owner ports used (by rw [List.length_map];exact cap) (by
      intro a m j own
      obtain ⟨p,hp,u,_⟩ := H.find own
      exact touch _ m _ hp u)
  have idx : ∀ b ∈ (pairs bands rows).map f, b.row < rows.length := by
    intro b m
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    rw [(tag _ hp).1]
    exact List.idxOf_lt_length_iff.mpr (pair.mp hp).1
  let D : Freezing.Data h L rows.length r :=
    ⟨F,good,nodup_links ports,safe,_,by simp only [List.length_map,size,Nat.le_refl],idx,close,
      adj,links,nd,inside,touches,fun _ _ => none⟩
  exact ⟨D,rfl,rfl,⟨⟨f,fun p hp => (tag _ hp).1,fun p hp => (tag _ hp).2,rfl,clean,cover⟩⟩⟩

end Mounting
end BurntLimit.Rate
