import rate.SoloRows

/-!
Insert one two-mark band into an arbitrary playable projection. Each
other mark retains its own piece, in the orientation indicated by the
projection rather than necessarily that of the visit.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Batching Splices Incidences BandCode

private theorem solo_marks (out : Int → Int) (xs : Word) (rest : List Band) :
    marks (display (xs.map (single out) ++ rest)) = xs ++ marks (display rest) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg (List.cons i) ih

theorem insert_pair {out : Int → Int} {row w a b : Word} {bs : Band} {p q : Int} {ps : Chain}
    (real : Scan.Pieces ps) (ne : row ≠ []) (clean : (row.map Int.natAbs).Nodup)
    (cover : openings out row ⊆ ps.flatMap bonds) (has : blockKey w ∈ ps.map blockKey)
    (word : bs.word = w) (safe : Flanked out bs.tokens) (marks_eq : marks bs.tokens = [p,q])
    (play : Plays row (a ++ [p,q] ++ b))
    (apart : ∀ i ∈ a ++ b, ∀ j ∈ a ++ b, ∀ u ∈ ps, (out i).natAbs ∈ u.map Int.natAbs →
      (out j).natAbs ∈ u.map Int.natAbs → i = j)
    (avoid : ∀ i ∈ a ++ b, (out i).natAbs ∉ w.map Int.natAbs) :
    ∃ cs, Shows out row ps cs := by
  have sub : (a ++ b).Sublist (a ++ [p,q] ++ b) :=
    (List.sublist_append_left a [p,q]).append_right b
  have distinct := (sub.map Int.natAbs).nodup (play.marks.symm.nodup clean)
  have cut : ∀ i ∈ a ++ b, (out i,-out (-i)) ∈ ps.flatMap bonds := by
    intro i mi
    obtain ⟨j,mj,eq⟩ := List.mem_map.mp (play.marks.subset (List.mem_map_of_mem (sub.subset mi)))
    apply cover
    refine List.mem_flatMap.mpr ⟨j,mj,?_⟩
    rcases Int.natAbs_eq_natAbs_iff.mp eq with rfl | rfl <;> simp [bond]
  obtain ⟨piece,site,nd,stock⟩ := solo_pieces real distinct cut apart
  have fresh : blockKey w ∉ ((a ++ b).map piece).map blockKey := by
    intro used
    obtain ⟨u,mu,key⟩ := List.mem_map.mp used
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mu
    apply avoid i mi
    apply (same_key key).1.subset
    obtain ⟨l,r,eq⟩ := site i mi
    rw [eq,List.map_append]
    exact List.mem_append_right _ (.head _)
  let cs := a.map (single out) ++ bs :: b.map (single out)
  let full (c : Band) := match marks c.tokens with
    | [i] => piece i
    | _ => w
  have middle : full bs = w := by simp [full,marks_eq]
  have line (xs : Word) : (xs.map (single out)).map full = xs.map piece := by
    rw [List.map_map];rfl
  have pieces : (cs.map full).Perm (w :: (a ++ b).map piece) := by
    simp only [cs,List.map_append,List.map_cons,middle,line]
    exact List.perm_middle
  have elements {c : Band} (mc : c ∈ cs) : c = bs ∨ ∃ i ∈ a ++ b, c = single out i := by
    rcases List.mem_append.mp mc with left | right
    · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp left
      exact .inr ⟨_,List.mem_append_left _ mi,rfl⟩
    rcases List.mem_cons.mp right with rfl | tail
    · exact .inl rfl
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp tail
    exact .inr ⟨_,List.mem_append_right _ mi,rfl⟩
  refine ⟨cs,⟨ne,clean,?_,flanked_display.mpr ?_,?_⟩,full,?_,?_,?_⟩
  · intro c mc
    rcases elements mc with rfl | ⟨i,_,rfl⟩
    · rw [marks_eq];simp
    exact List.cons_ne_nil i []
  · intro c mc
    rcases elements mc with rfl | ⟨i,_,rfl⟩
    · exact safe
    exact flanked_display.mp (single_working out [i] (by simp) (by simp)).safe _ (.head _)
  · unfold cs
    rw [solo_marks]
    change Plays row (a ++ marks (bs.tokens ++ display (b.map (single out))))
    have rest : marks (display (b.map (single out))) = b := by
      simpa only [List.append_nil,show marks (display []) = [] from rfl] using solo_marks out b []
    rw [marks_append,marks_eq,rest,← List.append_assoc]
    exact play
  · intro c mc
    rcases elements mc with rfl | ⟨i,m,rfl⟩
    · exact ⟨[],[],by simp [middle,word]⟩
    obtain ⟨l,r,eq⟩ := site _ m
    exact ⟨l,r,by rw [List.append_assoc];exact eq⟩
  · exact (pieces.map blockKey).symm.nodup (List.nodup_cons.mpr ⟨fresh,nd⟩)
  · intro k mk
    rcases List.mem_cons.mp ((pieces.map blockKey).subset mk) with rfl | m
    · exact has
    · exact stock m

end BurntLimit.Rate.Mounting
