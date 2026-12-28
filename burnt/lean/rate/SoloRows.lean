import rate.BlockPlay

/-!
When a row meets each piece at most once, present the pieces in visit
order. Read each piece in the orientation that exhibits its signed cut.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open BandCode

namespace Mounting

private theorem locate_pair {w : Word} {x y : Int} (m : (x,y) ∈ directed w) :
    ∃ l r, w = l ++ x :: y :: r := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases w with
    | nil => contradiction
    | cons b w =>
      rcases List.mem_cons.mp m with e | m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨[],w,rfl⟩
      obtain ⟨l,r,eq⟩ := ih m
      exact ⟨a :: l,r,by rw [eq];rfl⟩

private theorem signed_piece {x y : Int} {ps : Chain} (real : Scan.Pieces ps)
    (cut : (x,y) ∈ ps.flatMap bonds) :
    ∃ w, blockKey w ∈ ps.map blockKey ∧ (∃ l r, w = l ++ x :: y :: r) ∧
      ∀ p ∈ ps, x.natAbs ∈ p.map Int.natAbs ↔ blockKey p = blockKey w := by
  obtain ⟨u,mu,hit⟩ := List.mem_flatMap.mp cut
  obtain ⟨w,key,seen⟩ : ∃ w, blockKey w = blockKey u ∧ (x,y) ∈ directed w := by
    rcases List.mem_append.mp hit with forward | backward
    · exact ⟨u,rfl,forward⟩
    · exact ⟨flip u,blockKey_flip u,backward⟩
  have kw := List.mem_map.mpr ⟨_,mu,key.symm⟩
  have inside := (same_key key).1.symm.subset (Holders.ends hit).1
  refine ⟨w,kw,locate_pair seen,fun p mp => ⟨?_,?_⟩⟩
  · intro m
    exact key_of_item real (List.mem_map_of_mem mp) kw m inside
  · intro eq
    exact (same_key eq).1.symm.subset inside

theorem solo_pieces {out : Int → Int} {row : Word} {ps : Chain} (real : Scan.Pieces ps)
    (clean : (row.map Int.natAbs).Nodup)
    (cover : ∀ i ∈ row, (out i,-out (-i)) ∈ ps.flatMap bonds)
    (apart : ∀ i ∈ row, ∀ j ∈ row, ∀ w ∈ ps, (out i).natAbs ∈ w.map Int.natAbs →
      (out j).natAbs ∈ w.map Int.natAbs → i = j) :
    ∃ piece : Int → Word,
      (∀ i ∈ row, ∃ l r, piece i = l ++ out i :: -out (-i) :: r) ∧
      ((row.map piece).map blockKey).Nodup ∧ (row.map piece).map blockKey ⊆ ps.map blockKey := by
  have pick : ∀ i, ∃ w, i ∈ row → blockKey w ∈ ps.map blockKey ∧
      (∃ l r, w = l ++ out i :: -out (-i) :: r) ∧
      ∀ p ∈ ps, (out i).natAbs ∈ p.map Int.natAbs ↔ blockKey p = blockKey w := by
    intro i
    by_cases m : i ∈ row
    · obtain ⟨w,mw⟩ := signed_piece real (cover i m)
      exact ⟨w,fun _ => mw⟩
    · exact ⟨[],fun mi => (m mi).elim⟩
  obtain ⟨piece,site⟩ := Classical.axiomOfChoice pick
  refine ⟨piece,fun i m => (site i m).2.1,?_,?_⟩
  · rw [List.map_map]
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp clean).imp_of_mem
    intro i j mi mj diff eq
    obtain ⟨w,mw,ki⟩ := List.mem_map.mp (site i mi).1
    have same := apart i mi j mj w mw (((site i mi).2.2 w mw).mpr ki)
      (((site j mj).2.2 w mw).mpr (ki.trans eq))
    exact diff (congrArg Int.natAbs same)
  · rw [List.map_map]
    intro k m
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    exact (site i mi).1

theorem solo_row {out : Int → Int} {row : Word} {ps : Chain} (real : Scan.Pieces ps)
    (ne : row ≠ []) (clean : (row.map Int.natAbs).Nodup)
    (cover : openings out row ⊆ ps.flatMap bonds)
    (apart : ∀ i ∈ row, ∀ j ∈ row, ∀ w ∈ ps, (out i).natAbs ∈ w.map Int.natAbs →
      (out j).natAbs ∈ w.map Int.natAbs → i = j) :
    ∃ bs, Shows out row ps bs := by
  obtain ⟨piece,site,nd,sub⟩ := solo_pieces real clean
    (fun _ m => cover (List.mem_flatMap.mpr ⟨_,m,.head _⟩)) apart
  let full (b : Band) := piece ((marks b.tokens).headD 0)
  have read : (row.map (single out)).map full = row.map piece := by
    rw [List.map_map]
    rfl
  refine ⟨_,single_working out row ne clean,full,?_,?_,?_⟩
  · intro b m
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,r,eq⟩ := site i mi
    exact ⟨l,r,by rw [List.append_assoc]; exact eq⟩
  · rw [read]; exact nd
  · rw [read]; exact sub

end Mounting
end BurntLimit.Rate
