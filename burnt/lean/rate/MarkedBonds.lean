import rate.BandGroups
import rate.Extension

/-!
Each visit cuts a bond internal to its own band. A gap at either end
of the band prevents a mark from borrowing a flank from another band.
Every active band also contains at least one such cut.
-/
namespace BurntLimit.Rate.BandCode
open Centers.Projection Batching Batching.Token

variable {row : Word} {bs : List Band} {out : Int → Int} {t : Tape} {x : Int}

private theorem adjacent (p s : Word) (x y : Int) :
    (x,y) ∈ directed (p ++ x :: y :: s) := by
  induction p with
  | nil => exact .head _
  | cons i p ih =>
    cases p <;> exact .tail _ ih

private theorem flank_cut (safe : Flanked out t) (m : x ∈ marks t) :
    bond (out x) (-out (-x)) ⊆ bonds (read (fun _ => []) t) := by
  obtain ⟨i,mi,hit⟩ := List.mem_flatMap.mp m
  have eq : i = mark x := by
    cases i <;> simp_all only [List.not_mem_nil,List.mem_singleton] <;> subst x <;> rfl
  subst i
  obtain ⟨p,s,rfl⟩ := List.append_of_mem mi
  have right := safe.1 p x s rfl
  have left := safe.2 (over s) (-x) (over p) (by simp [invert])
  rw [Int.neg_neg] at left
  obtain ⟨u,first⟩ := List.head?_eq_some_iff.mp left
  obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp right
  have last : p = over u ++ [item (out x)] := by
    rw [← over_over p,first]
    simp [invert]
  have present : (out x,-out (-x)) ∈ bonds (read (fun _ => []) (p ++ mark x :: item (-out (-x)) :: v)) := by
    rw [last,List.append_assoc,read_append]
    exact List.mem_append_left _ (adjacent _ (read (fun _ => []) v) _ _)
  intro e me
  rcases List.mem_cons.mp me with rfl | m
  · exact present
  · rw [List.mem_singleton.mp m]
    exact Fragments.swap present

private theorem in_bands : x ∈ marks (display bs) ↔ ∃ b ∈ bs, x ∈ marks b.tokens := by
  induction bs with
  | nil => simp [display,marks]
  | cons b bs ih =>
    change x ∈ marks (b.tokens ++ display bs) ↔ _
    rw [marks_append,List.mem_append,ih]
    simp

private theorem signed_cut {y : Int} (eq : x.natAbs = y.natAbs) (out : Int → Int) :
    bond (out x) (-out (-x)) ⊆ bond (out y) (-out (-y)) := by
  rcases Int.natAbs_eq_natAbs_iff.mp eq with rfl | rfl
  · exact List.Subset.refl _
  · intro e me
    simpa [bond,or_comm] using me

theorem Working.cuts (w : Working out row bs) :
    openings out row ⊆ (bs.map Band.word).flatMap bonds := by
  intro e m
  obtain ⟨i,mi,hit⟩ := List.mem_flatMap.mp m
  obtain ⟨j,mj,eq⟩ := List.mem_map.mp (w.play.marks.symm.subset (List.mem_map_of_mem mi))
  obtain ⟨b,mb,mark⟩ := in_bands.mp mj
  exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem mb,
    flank_cut (flanked_display.mp w.safe b mb) mark (signed_cut eq.symm out hit)⟩

theorem Working.touched (w : Working out row bs) (b : Band) (m : b ∈ bs) :
    ∃ e ∈ openings out row, e ∈ bonds b.word := by
  obtain ⟨j,mj⟩ := List.exists_mem_of_ne_nil _ (w.used b m)
  have mark := in_bands.mpr ⟨b,m,mj⟩
  obtain ⟨i,mi,eq⟩ := List.mem_map.mp (w.play.marks.subset (List.mem_map_of_mem mark))
  exact ⟨(out i,-out (-i)),List.mem_flatMap.mpr ⟨_,mi,.head _⟩,
    flank_cut (flanked_display.mp w.safe b m) mj (signed_cut eq out (.head _))⟩

end BurntLimit.Rate.BandCode
