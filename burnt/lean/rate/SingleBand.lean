import rate.Holders

/-!
Test placement one row at a time. Two distinct rows cannot claim
the same physical piece, even if they read it in opposite directions.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Schedule.Sheet
namespace Mounting

variable {ps : Chain}

theorem located_iff (real : Scan.Pieces ps) (rows : List Row) (bands : Row → List Band)
    (nd : rows.Nodup) (ne : ∀ y ∈ rows, ∀ b ∈ bands y, b.word ≠ []) :
    Located bands ps rows ↔ (∀ y ∈ rows, Located bands ps [y]) ∧
      (∀ y ∈ rows, ∀ z ∈ rows, ∀ b ∈ bands y, ∀ c ∈ bands z, ∀ w ∈ ps,
        ∀ i ∈ b.word.map Int.natAbs, ∀ j ∈ c.word.map Int.natAbs,
        i ∈ w.map Int.natAbs → j ∈ w.map Int.natAbs → y = z) := by
  constructor
  · intro place
    constructor
    · intro y my
      obtain ⟨full,span,clean,whole⟩ := place
      rw [List.map_flatMap] at clean whole
      refine ⟨full,fun z m => span z (List.mem_singleton.mp m ▸ my),?_⟩
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact ⟨(List.pairwise_flatMap.mp clean).1 y my,
        fun _ m => whole (List.mem_flatMap.mpr ⟨y,my,m⟩)⟩
    intro y my z mz b mb c mc w mw i mi j mj wi wj
    obtain ⟨H⟩ := holders place
    have left : (y,b) ∈ pairs bands rows := pair.mpr ⟨my,mb⟩
    have right : (z,c) ∈ pairs bands rows := pair.mpr ⟨mz,mc⟩
    have ky := key_of_item real (H.whole _ left) (List.mem_map_of_mem mw) (H.point left mi) wi
    have kz := key_of_item real (H.whole _ right) (List.mem_map_of_mem mw) (H.point right mj) wj
    exact congrArg Prod.fst (H.unique left right (ky.trans kz.symm))
  rintro ⟨each,apart⟩
  have pick : ∀ y, ∃ f : Band → Word, y ∈ rows →
      (∀ b ∈ bands y, ∃ l r, f b = l ++ b.word ++ r) ∧
      (((bands y).map f).map blockKey).Nodup ∧
      ((bands y).map f).map blockKey ⊆ ps.map blockKey := by
    intro y
    by_cases m : y ∈ rows
    · obtain ⟨f,span,clean,whole⟩ := each y m
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at clean whole
      exact ⟨f y,fun _ => ⟨span y (.head _),clean,whole⟩⟩
    · exact ⟨Band.word,fun h => (m h).elim⟩
  obtain ⟨full,sites⟩ := Classical.axiomOfChoice pick
  have contact {y : Row} (my : y ∈ rows) {k : Word}
      (mk : k ∈ ((bands y).map (full y)).map blockKey)
      {w : Word} (eq : blockKey w = k) :
      ∃ b ∈ bands y, ∃ i ∈ b.word.map Int.natAbs, i ∈ w.map Int.natAbs := by
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mk
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mu
    obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil _ (ne y my b mb)
    obtain ⟨l,r,span⟩ := (sites y my).1 b mb
    refine ⟨b,mb,_,List.mem_map_of_mem mi,(same_key eq).1.symm.subset ?_⟩
    rw [span,List.map_append,List.map_append]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mi))
  refine ⟨full,fun y my => (sites y my).1,?_,?_⟩
  · rw [List.map_flatMap]
    apply List.pairwise_flatMap.mpr
    refine ⟨fun y my => (sites y my).2.1,nd.imp_of_mem ?_⟩
    intro y z my mz diff k mk k' mk' eq
    subst k'
    obtain ⟨w,mw,key⟩ := List.mem_map.mp ((sites y my).2.2 mk)
    obtain ⟨b,mb,i,mi,wi⟩ := contact my mk key
    obtain ⟨c,mc,j,mj,wj⟩ := contact mz mk' key
    exact diff (apart y my z mz b mb c mc w mw i mi j mj wi wj)
  · rw [List.map_flatMap]
    intro k mk
    obtain ⟨y,my,m⟩ := List.mem_flatMap.mp mk
    exact (sites y my).2.2 m

theorem assemble (real : Scan.Pieces ps) (rows : List Row) (bands : Row → List Batching.Band)
    (nd : rows.Nodup) (each : ∀ y ∈ rows, Located bands ps [y])
    (apart : ∀ y ∈ rows, ∀ z ∈ rows, ∀ b ∈ bands y, ∀ c ∈ bands z, ∀ w ∈ ps,
      ∀ i ∈ b.word.map Int.natAbs, ∀ j ∈ c.word.map Int.natAbs,
      i ∈ w.map Int.natAbs → j ∈ w.map Int.natAbs → y = z)
    (ne : ∀ y ∈ rows, ∀ b ∈ bands y, b.word ≠ []) : Located bands ps rows :=
  (located_iff real rows bands nd ne).mpr ⟨each,apart⟩

end Mounting
end BurntLimit.Rate
