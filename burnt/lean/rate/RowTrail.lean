import rate.Realization

/-!
Choose as an anchor in each band the outgoing item of an actual
opening. Consecutive anchors in visit order are joined by one new
contact followed by one old cut in reverse. This bounds distances
between marked items in the fixed graph, without temporary seams.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Batching

variable {out : Int → Int} {row : Word} {h : Nat} {F : Scan.Ground}
    {bands : List Batching.Band} {a b : Int}

private theorem first_item (e : (a,b) ∈ directed row) : a ∈ row := by
  induction row with
  | nil => contradiction
  | cons i row ih =>
    cases row with
    | nil => contradiction
    | cons j row =>
      rcases List.mem_cons.mp e with m|m
      · exact List.mem_cons.mpr (.inl (Prod.mk.inj m).1)
      · exact .tail _ (ih m)

private theorem outgoing (work : BandCode.Working out row bands)
    (u : Batching.Band) (mu : u ∈ bands) :
    ∃ i ∈ row, (out i).natAbs ∈ u.word.map Int.natAbs := by
  obtain ⟨e,op,inBand⟩ := work.touched u mu
  obtain ⟨i,mi,hit⟩ := List.mem_flatMap.mp op
  have edge : (out i,-out (-i)) ∈ bonds u.word := by
    rcases List.mem_cons.mp hit with rfl|other
    · exact inBand
    · rw [List.mem_singleton.mp other] at inBand
      simpa only [Int.neg_neg] using Fragments.swap inBand
  refine ⟨i,mi,?_⟩
  rcases List.mem_append.mp edge with m|m
  · exact List.mem_map_of_mem (first_item m)
  · have right : (out i).natAbs ∈ (flip u.word).map Int.natAbs :=
      List.mem_map_of_mem (first_item m)
    simpa [flip,List.map_reverse,Function.comp_def] using right

theorem row_route
    (graph : ∀ x y, (x,y) ∈ openings out row ++ internal out row →
      F.Route x.natAbs y.natAbs 1 [])
    (ma : a ∈ row) (mb : b ∈ row) :
    ∃ d ≤ 2*row.length, F.Route (out a).natAbs (out b).natAbs d [] := by
  induction row generalizing a b with
  | nil => contradiction
  | cons i row ih =>
    cases row with
    | nil =>
      rw [List.mem_singleton.mp ma,List.mem_singleton.mp mb]
      exact ⟨0,Nat.zero_le _,.here _⟩
    | cons j rest =>
      have link : internal out (i::j::rest) =
          bond (out i) (-out (-j)) ++ internal out (j::rest) := by
        simp [internal,Batching.joins]
      rw [link,openings,List.flatMap_cons] at graph
      have tail : ∀ x y, (x,y) ∈ openings out (j::rest) ++ internal out (j::rest) →
          F.Route x.natAbs y.natAbs 1 [] := by
        intro x y m
        apply graph
        exact List.mem_append.mpr ((List.mem_append.mp m).imp
          (List.mem_append_right _) (List.mem_append_right _))
      have hop := graph (out i) (-out (-j))
        (List.mem_append_right _ (List.mem_append_left _ (.head _)))
      have cut := tail (out j) (-out (-j))
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,.head _,.head _⟩))
      have step : F.Route (out i).natAbs (out j).natAbs 2 [] := .seq hop cut.rev
      rw [List.length_cons]
      rcases List.mem_cons.mp ma with rfl|u <;> rcases List.mem_cons.mp mb with rfl|v
      · exact ⟨0,Nat.zero_le _,.here _⟩
      · obtain ⟨d,hd,path⟩ := ih tail (.head _) v
        exact ⟨2+d,by omega,.seq step path⟩
      · obtain ⟨d,hd,path⟩ := ih tail u (.head _)
        exact ⟨d+2,by omega,.seq path step.rev⟩
      · obtain ⟨d,hd,path⟩ := ih tail u v
        exact ⟨d,by omega,path⟩

theorem near_marks (len : row.length ≤ 2*h) (work : BandCode.Working out row bands)
    (graph : ∀ x y, (x,y) ∈ openings out row ++ internal out row →
      F.Route x.natAbs y.natAbs 1 []) :
    ∃ item : Batching.Band → Nat, (∀ b ∈ bands, item b ∈ b.word.map Int.natAbs) ∧
      (∀ b ∈ bands, ∀ c ∈ bands, ∃ d ≤ 4*h, F.Route (item b) (item c) d []) := by
  let visit := fun u : Batching.Band => Classical.epsilon (fun i =>
    i ∈ row ∧ (out i).natAbs ∈ u.word.map Int.natAbs)
  have pick (u) (m : u ∈ bands) :
      visit u ∈ row ∧ (out (visit u)).natAbs ∈ u.word.map Int.natAbs :=
    Classical.epsilon_spec (outgoing work u m)
  refine ⟨fun u => (out (visit u)).natAbs,fun u m => (pick u m).2,?_⟩
  intro b mb c mc
  obtain ⟨d,bound,p⟩ := row_route graph (pick b mb).1 (pick c mc).1
  exact ⟨d,by omega,p⟩

end BurntLimit.Rate.Mounting
