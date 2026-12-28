import rate.OnePair

/-!
Orient the piece from a specified cut toward a second cut and stop at
the first row cut on that side. The interval may consist of a single
item. Validity rules out revisiting the starting cut in either direction.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Batching Splices Incidences

variable {out : Int → Int} {row w : Word} {x y p q : Int}

private theorem two_labels (nd : (labelsOf (openings out row)).Nodup)
    (mx : x ∈ row) (my : y ∈ row) (diff : x.natAbs ≠ y.natAbs) :
    (labelsOf (openings out [x,y])).Nodup := by
  rw [labelsOf,openings,List.map_flatMap] at nd
  have one := (List.pairwise_flatMap.mp nd).1
  rw [labelsOf,openings,List.map_flatMap,List.flatMap_cons,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  apply List.nodup_append.mpr
  refine ⟨one x mx,one y my,?_⟩
  rintro a ma b mb rfl
  exact diff (congrArg Int.natAbs (unique_part nd mx my ma mb))

private theorem oriented {a b : Int} (cut : (a,b) ∈ openings out row) :
    ∃ z ∈ row, ∃ t : Int, t.natAbs = z.natAbs ∧ a = out t ∧ b = -out (-t) := by
  obtain ⟨z,mz,mem⟩ := List.mem_flatMap.mp cut
  simp [bond] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨z,mz,z,rfl,rfl,rfl⟩
  · exact ⟨z,mz,-z,by simp⟩

private theorem left_head (a b : Int) (u : Word) :
    (flip (a :: b :: u)).head? = (flip (b :: u)).head? := by
  simp [flip,List.head?_append]

private theorem scan_to_cut (my : y ∈ row) (hq : q.natAbs = y.natAbs)
    (a : Int) (u r : Word) (last : (flip (a :: u)).head? = some (-out q))
    (right : r.head? = some (-out (-q))) :
    ∃ z ∈ row, ∃ t : Int, t.natAbs = z.natAbs ∧ ∃ v s : Word,
      u ++ r = v ++ s ∧ (flip (a :: v)).head? = some (-out t) ∧
      s.head? = some (-out (-t)) ∧ ∀ e ∈ directed (a :: v), e ∉ openings out row := by
  induction u generalizing a with
  | nil => exact ⟨y,my,q,hq,[],r,rfl,last,right,by simp [directed]⟩
  | cons b u ih =>
    by_cases cut : (a,b) ∈ openings out row
    · obtain ⟨z,mz,t,ht,rfl,rfl⟩ := oriented cut
      exact ⟨z,mz,t,ht,[],-out (-t) :: (u ++ r),rfl,rfl,rfl,by simp [directed]⟩
    rw [left_head] at last
    obtain ⟨z,mz,t,ht,v,s,eq,edge,head,free⟩ := ih b last
    refine ⟨z,mz,t,ht,b :: v,s,congrArg (List.cons b) eq,(left_head ..).trans edge,head,?_⟩
    intro e me
    rcases List.mem_cons.mp me with rfl | m
    · exact cut
    · exact free _ m

private theorem last_item {u : Word} {i : Int} (hit : (flip u).head? = some (-i)) :
    i.natAbs ∈ u.map Int.natAbs := by
  obtain ⟨s,e⟩ := List.head?_eq_some_iff.mp hit
  rw [← flip_flip u,e]
  simp [flip]

private theorem different {l mid r : Word} (ok : Valid (l ++ mid ++ r))
    (left : (flip l).head? = some (-out p)) (last : (flip mid).head? = some (-out q))
    (right : r.head? = some (-out (-q))) : q.natAbs ≠ p.natAbs := by
  have clean := ok.1
  rw [List.append_assoc,List.map_append,List.map_append,List.nodup_append] at clean
  intro eq
  apply clean.2.2 _ (last_item left) _ _ rfl
  rcases Int.natAbs_eq_natAbs_iff.mp eq with rfl | e
  · exact List.mem_append_left _ (last_item last)
  obtain ⟨s,rs⟩ := List.head?_eq_some_iff.mp right
  apply List.mem_append_right
  simp [rs,e]

theorem next_cut (valid : Valid w) (mx : x ∈ row) (my : y ∈ row)
    (diff : x.natAbs ≠ y.natAbs) (nd : (labelsOf (openings out row)).Nodup)
    (first : (out x,-out (-x)) ∈ bonds w) (second : (out y,-out (-y)) ∈ bonds w) :
    ∃ z ∈ row, z.natAbs ≠ x.natAbs ∧ ∃ p q : Int,
      p.natAbs = x.natAbs ∧ q.natAbs = z.natAbs ∧ ∃ l mid r : Word,
        (w = l ++ mid ++ r ∨ flip w = l ++ mid ++ r) ∧
        (flip l).head? = some (-out p) ∧ mid.head? = some (-out (-p)) ∧
        (flip mid).head? = some (-out q) ∧ r.head? = some (-out (-q)) ∧
        (∀ e ∈ directed mid, e ∉ openings out row) := by
  obtain ⟨p,q,hp,hq,order⟩ := pair_on_bonds (two_labels nd mx my diff) first second
  obtain ⟨v,side,good,ord⟩ : ∃ v, (w = v ∨ flip w = v) ∧ Valid v ∧ PairOn out v p q := by
    rcases order with f | b
    · exact ⟨w,.inl rfl,valid,f⟩
    have rev := valid_flip (p := w) (s := []) (by simpa using valid)
    exact ⟨flip w,.inr rfl,by simpa using rev,b⟩
  obtain ⟨l,mid,r,rfl,left,start,last,right⟩ := ord
  obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp start
  obtain ⟨z,mz,t,ht,v,s,eq,edge,head,free⟩ := scan_to_cut my hq _ u r last right
  have shift : l ++ (-out (-p) :: u) ++ r = l ++ (-out (-p) :: v) ++ s := by
    simp only [List.append_assoc,List.cons_append,eq]
  rw [shift] at side good
  refine ⟨z,mz,?_,p,t,hp,ht,_,_,_,side,left,rfl,edge,head,free⟩
  rw [← hp,← ht]
  exact different good left edge head

end BurntLimit.Rate.Mounting
