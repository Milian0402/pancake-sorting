import rate.Holders

/-!
Run just the rows that precede one clock reading. The remaining
openings count as fixed stock during this run. Every currently
marked whole piece survives because only its own row can cut it.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet BandCode Runs Boxes Register
namespace Mounting

variable {ps qs : Chain} {fixed : Edges} {out : Int → Int} {r : Nat} {code : List BandEntry}
    {bands : Row → List Band} {rows earlier : List Row} {p : Row × Band} {u : Word}

private theorem restricted (H : Holders bands rows ps) (sub : earlier.Sublist rows) :
    Located bands ps earlier := by
  let f := fun y b => H.full (y,b)
  have incl : (pairs bands earlier).Sublist (pairs bands rows) := by
    clear f H
    induction sub with
    | slnil => exact .slnil
    | cons _ _ ih => exact List.sublist_append_of_sublist_right ih
    | cons_cons _ _ ih => exact ih.append_left _
  have eq : (pairs bands earlier).map (blockKey ∘ H.full) =
      (earlier.flatMap (fun y => (bands y).map (f y))).map blockKey := by
    simp [pairs,List.map_flatMap,List.map_map,Function.comp_def,f]
  refine ⟨f,fun y my b mb => H.span (y,b) (pair.mpr ⟨sub.subset my,mb⟩),?_⟩
  rw [← eq]
  refine ⟨(incl.map _).nodup H.distinct,?_⟩
  intro k m
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  exact H.whole _ (incl.subset hp)

private theorem held (real : Scan.Pieces ps)
    (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out rows))
    (common : Same bands out r code rows) (H : Holders bands rows ps)
    (m : p ∈ pairs bands rows) (mu : u ∈ ps) (key : blockKey u = blockKey (H.full p)) :
    bonds u ⊆ fixed ++ openings out (visit p.1) := by
  intro e me
  rcases List.mem_append.mp (stock.subset (List.mem_flatMap.mpr ⟨u,mu,me⟩)) with old|cut
  · exact List.mem_append_left _ old
  obtain ⟨v,mv,hit⟩ := List.mem_flatMap.mp cut
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mv
  obtain ⟨cs,ext,words⟩ := Extension.locate (bs := bands y) (full := fun b => H.full (y,b))
    (fun b mb => H.span (y,b) (pair.mpr ⟨my,mb⟩))
  have covered := ((common y my).1.extend ext).1.cuts
  rw [words] at covered
  obtain ⟨w,mw,hw⟩ := List.mem_flatMap.mp (covered hit)
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mw
  have act : (y,b) ∈ pairs bands rows := pair.mpr ⟨my,mb⟩
  obtain ⟨piece,mp,eq⟩ := List.mem_map.mp (H.whole _ act)
  have faces := (List.nodup_append.mp ((boundary_perm ps).nodup (distinct_faces real.valid))).1
  have clean : (ps.flatMap bonds).Nodup := faces.of_map _ (fun a b ne eq => ne (by rw [eq]))
  have same := unique_part clean mu mp me ((same_key eq).2.symm.subset hw)
  subst piece
  have owner := H.unique m act (key.symm.trans eq)
  rw [owner]
  exact List.mem_append_right _ hit

private theorem play_before (real : Scan.Pieces ps)
    (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out earlier))
    (common : Same bands out r code earlier)
    (place : Located bands ps earlier) :
    ∃ qs : Chain, Scan.Pieces qs ∧ (qs.flatten.map Int.natAbs).Perm (ps.flatten.map Int.natAbs) ∧
      (qs.flatMap bonds).Perm (fixed ++ joins out earlier) ∧
      labelsOf (qs.flatMap bonds) ⊆ labelsOf (ps.flatMap bonds) := by
  by_cases empty : earlier = []
  · subst earlier
    exact ⟨ps,real,.refl _,stock,fun _ m => m⟩
  obtain ⟨row,name,ready⟩ := start real (Nat.le_refl _) stock empty
    (show 0 + earlier.length ≤ earlier.length by omega) common place
  obtain ⟨B,_,_,_,_,_,_,_,_,endState⟩ := ready.compile 0 [] []
  obtain ⟨valid,_,items,inv⟩ := endState
  rw [name] at inv
  refine ⟨_,valid,items,inv,?_⟩
  intro x mx
  have inside := (inv.map (fun e => -e.1)).subset mx
  apply (stock.symm.map (fun e => -e.1)).subset
  rw [List.map_append] at inside ⊢
  rcases List.mem_append.mp inside with old|new
  · exact List.mem_append_left _ old
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp new
  obtain ⟨w,mw,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mw
  have label : -e.1 ∈ labelsOf (internal out (visit y)) := List.mem_map_of_mem hit
  have cut := (row_ports out (visit y) (common _ my).1.live).symm.subset
    (List.mem_append_left _ label)
  obtain ⟨f,mf,eq⟩ := List.mem_map.mp cut
  exact List.mem_append_right _ (List.mem_map.mpr ⟨f,
    List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem my,mf⟩,eq⟩)

theorem real_time (real : Scan.Pieces ps)
    (stock : (ps.flatMap bonds).Perm (fixed ++ cuts out rows))
    (common : Same bands out r code rows) (H : Holders bands rows ps)
    (clock : Row → Nat) (t : Nat) :
    ∃ qs : Chain, Scan.Pieces qs ∧ (qs.flatten.map Int.natAbs).Perm (ps.flatten.map Int.natAbs) ∧
      (qs.flatMap bonds).Perm
        (fixed ++ joins out (before clock rows t) ++ cuts out (pending clock rows t)) ∧
      (labelsOf (qs.flatMap bonds) ⊆ labelsOf (ps.flatMap bonds)) ∧
      ∀ p ∈ pairs bands rows, clock p.1 = t → blockKey (H.full p) ∈ qs.map blockKey := by
  let done := before clock rows t
  let rest := pending clock rows t
  have split : (done ++ rest).Perm rows := by
    simpa only [done,rest,before,pending,← decide_not,Nat.not_lt] using
      List.filter_append_perm (fun y => decide (clock y < t)) rows
  have input : (ps.flatMap bonds).Perm (fixed ++ cuts out rest ++ cuts out done) := by
    have order := (((split.symm.trans List.perm_append_comm).map visit).flatMap_right
      (openings out))
    rw [List.map_append,List.flatMap_append] at order
    rw [List.append_assoc]
    exact stock.trans (order.append_left _)
  have incl : done.Sublist rows := List.filter_sublist
  obtain ⟨qs,valid,items,inv,sub⟩ := play_before real input
    (fun y m => common y (incl.subset m)) (restricted H incl)
  have bill : (qs.flatMap bonds).Perm (fixed ++ joins out done ++ cuts out rest) := by
    rw [List.append_assoc] at inv ⊢
    exact inv.trans (List.perm_append_comm.append_left _)
  refine ⟨qs,valid,items,bill,sub,?_⟩
  intro p m active
  have live : p.1 ∈ rest := List.mem_filter.mpr ⟨(pair.mp m).1,decide_eq_true (by omega)⟩
  obtain ⟨u,mu,key⟩ := List.mem_map.mp (H.whole _ m)
  rw [← key]
  apply Register.intact real valid items.symm sub mu
  intro e me
  apply bill.symm.subset
  rcases List.mem_append.mp (held real stock common H m mu key me) with old|cut
  · exact List.mem_append_left _ (List.mem_append_left _ old)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem live,cut⟩)

end Mounting
end BurntLimit.Rate
