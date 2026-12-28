import rate.Mounting

/-!
A physical cut locates the start of a band and chooses the orientation
of its piece. Uniqueness of each occupied slot forces the remaining
visits in order. A requested next bond prevents a premature endpoint.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open BandCode Runs Boxes Register Schedule.Sheet

variable {ps : Chain} {es : Edges} {a b c : Int} {w : Word}

private theorem next (nd : (labelsOf es).Nodup)
    (l : (a,b) ∈ es) (r : (a,c) ∈ es) : b = c := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨avoid,d⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp l with h|m <;> rcases List.mem_cons.mp r with k|n
    · exact (Prod.mk.inj (h.trans k.symm)).2
    · subst e; exact (avoid (List.mem_map.mpr ⟨_,n,rfl⟩)).elim
    · subst e; exact (avoid (List.mem_map.mpr ⟨_,m,rfl⟩)).elim
    · exact ih d m n

private theorem first (hit : (a,b) ∈ directed w) : a ∈ w := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    cases w with
    | nil => contradiction
    | cons y w =>
      rcases List.mem_cons.mp hit with e|m
      · exact List.mem_cons.mpr (.inl (Prod.mk.inj e).1)
      · exact .tail _ (ih m)

private theorem follow {full l tail : Word} (nd : (labelsOf es).Nodup)
    (inside : directed full ⊆ es) (stop : -full.getLastD 0 ∉ labelsOf es)
    (fromHere : full = l ++ a::tail) (sub : directed (a::w) ⊆ es) :
    ∃ r, tail = w ++ r := by
  induction w generalizing a l tail with
  | nil => exact ⟨tail,rfl⟩
  | cons b w ih =>
    have step : (a,b) ∈ es := sub (.head _)
    cases tail with
    | nil =>
      apply False.elim
      apply stop
      rw [fromHere,List.getLastD_concat]
      exact List.mem_map_of_mem step
    | cons c tail =>
      have here (u : Word) : (a,c) ∈ directed (u ++ a::c::tail) := by
        induction u with
        | nil => exact .head _
        | cons h t ih =>
          cases t <;> exact .tail _ ih
      have eq := next nd step (inside (fromHere.symm ▸ here l))
      subst c
      have loc : full = (l ++ [a]) ++ b::tail := by rw [fromHere,List.append_assoc]; rfl
      obtain ⟨r,e⟩ := ih loc (fun _ m => sub (.tail _ m))
      exact ⟨r,by rw [e]; rfl⟩

theorem interval {w : Word} {ps : Chain} (real : Scan.Pieces ps) (len : 2 ≤ w.length)
    (sub : bonds w ⊆ ps.flatMap bonds) :
    ∃ full : Word, blockKey full ∈ ps.map blockKey ∧ ∃ l r, full = l ++ w ++ r := by
  cases w with
  | nil => simp at len
  | cons a w =>
    cases w with
    | nil => simp at len
    | cons b w =>
      have step : (a,b) ∈ ps.flatMap bonds := sub (List.mem_append_left _ (.head _))
      obtain ⟨u,mu,hit⟩ := List.mem_flatMap.mp step
      have oriented : ∃ full, blockKey full = blockKey u ∧ a ∈ full ∧
          directed full ⊆ bonds u ∧ outside full ⊆ outside u := by
        rcases List.mem_append.mp hit with pos|neg
        · exact ⟨u,rfl,first pos,fun _ m => List.mem_append_left _ m,fun _ m => m⟩
        · exact ⟨flip u,blockKey_flip u,first neg,fun _ m => List.mem_append_right _ m,
            fun _ m => outside_flip _ _ m⟩
      obtain ⟨full,key,found,inside,ends⟩ := oriented
      obtain ⟨l,tail,loc⟩ := List.mem_iff_append.mp found
      obtain ⟨nd,_,apart⟩ := List.nodup_append.mp
        ((boundary_perm ps).nodup (distinct_faces real.valid))
      have stop : -full.getLastD 0 ∉ labelsOf (ps.flatMap bonds) := by
        have tip : -full.getLastD 0 ∈ outside full := by
          cases full with
          | nil => contradiction
          | cons => exact .tail _ (.head _)
        exact fun m => apart _ m _ (List.mem_flatMap.mpr ⟨_,mu,ends tip⟩) rfl
      have follows : directed full ⊆ ps.flatMap bonds :=
        fun _ m => List.mem_flatMap.mpr ⟨u,mu,inside m⟩
      obtain ⟨r,e⟩ := follow (w := b::w) nd follows stop loc
        (fun _ m => sub (List.mem_append_left _ m))
      exact ⟨full,List.mem_map.mpr ⟨u,mu,key.symm⟩,l,r,by rw [loc,e,List.append_assoc]; rfl⟩

end BurntLimit.Rate.Mounting
