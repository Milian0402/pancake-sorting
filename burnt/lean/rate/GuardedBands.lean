import rate.ProjectionSites

/-!
Physical pieces have disjoint bonds, and each piece that carries a band
belongs to just one row. Thus no other row may cut a band in this row.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet

namespace Mounting
variable {ps : Chain} {fixed : Edges} {out : Int → Int} {r : Nat} {code : List BandEntry}
    {bands : Row → List Band} {rows : List Row} {y : Row} {b : Band}

private theorem unique_owner {α β : Type} {xs : List α} {f : α → List β}
    (nd : (xs.flatMap f).Nodup) {x y : α} (mx : x ∈ xs) (my : y ∈ xs)
    {z : β} (zx : z ∈ f x) (zy : z ∈ f y) : x = y := by
  have apart := (List.pairwise_flatMap.mp nd).2
  exact List.Pairwise.forall_of_forall_of_flip
    (R := fun a b => z ∈ f a → z ∈ f b → a = b)
    (fun _ _ _ _ => rfl)
    (apart.imp (fun d ma mb => (d z ma z mb rfl).elim))
    (apart.imp (fun d mb ma => (d z ma z mb rfl).elim)) mx my zx zy

theorem guarded (real : Scan.Pieces ps) (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out rows))
    (common : Same bands out r code rows) (place : Located bands ps rows)
    (my : y ∈ rows) (mb : b ∈ bands y) : bonds b.word ⊆ fixed ++ openings out (visit y) := by
  intro e me
  rcases List.mem_append.mp (stock.subset (placed_bonds place my mb me)) with f | cut
  · exact List.mem_append_left _ f
  obtain ⟨v,mv,openAt⟩ := List.mem_flatMap.mp cut
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mv
  obtain ⟨u,mu,hit⟩ := List.mem_flatMap.mp ((common z mz).1.cuts openAt)
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mu
  obtain ⟨full,loc,nd,sub⟩ := place
  have site {a : Row} {d : Band} (ma : a ∈ rows) (md : d ∈ bands a)
      (edge : e ∈ bonds d.word) :
      ∃ w ∈ ps, e ∈ bonds w ∧ blockKey w ∈ ((bands a).map (full a)).map blockKey := by
    obtain ⟨w,mw,eq⟩ := List.mem_map.mp
      (sub (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨a,ma,List.mem_map_of_mem md⟩)))
    refine ⟨w,mw,?_,List.mem_map.mpr ⟨_,List.mem_map_of_mem md,eq.symm⟩⟩
    have alone : Located (fun _ => [d]) [w] [a] := by
      refine ⟨full,?_,?_⟩
      · intro j mj q mq
        rw [List.mem_singleton.mp mj,List.mem_singleton.mp mq]
        exact loc a ma d md
      · simp [eq]
    simpa using placed_bonds alone (.head _) (.head _) edge
  obtain ⟨w,mw,ew,kw⟩ := site my mb me
  obtain ⟨t,mt,et,kt⟩ := site mz mc hit
  have faces := (List.nodup_append.mp ((boundary_perm ps).nodup (distinct_faces real.valid))).1
  have clean : (ps.flatMap bonds).Nodup := faces.of_map _ (fun a b ne eq => ne (by rw [eq]))
  obtain rfl := unique_owner clean mw mt ew et
  rw [List.map_flatMap] at nd
  obtain rfl := unique_owner nd my mz kw kt
  exact List.mem_append_right _ openAt

end Mounting
end BurntLimit.Rate
