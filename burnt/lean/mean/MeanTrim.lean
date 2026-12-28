import mean.MeanCooling

/-!
# Removing rows from a fair partition

A fair cell saturates the cardinality bound for its free bits. Splitting
on any varying bit therefore leaves two fair cells of half the size.
To remove a row, keep the opposite half at each split and recurse only
on the half containing the row.
-/

namespace BurntMean.Coins
variable {c : Cell} {parts : List Cell} {k n : Nat} {u : Row}

/-- A subset of a cube with at most `n` free bits. -/
private structure Box (c : Cell) (n : Nat) : Prop where
  distinct : c.Nodup
  fresh : ∀ u ∈ c, (u.map Prod.fst).Nodup
  same : ∀ u ∈ c, ∀ v ∈ c, u.map Prod.fst = v.map Prod.fst
  fixed : ∃ z : Row, (z.map Prod.fst).Nodup ∧ ∀ u ∈ c, z ⊆ u ∧ u.length ≤ z.length + n

private theorem Box.full (h : Box c n) (size : c.length = 2^n) : Fair c n :=
  ⟨size,h.distinct,h.fresh,h.same,h.fixed⟩

private theorem unique_mark {x y : Mark} (nd : (u.map Prod.fst).Nodup)
    (hx : x ∈ u) (hy : y ∈ u) (e : x.1 = y.1) : x = y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have sep : u.Pairwise (fun x y => x.1 ≠ y.1) := List.pairwise_map.mp nd
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact False.elim (List.pairwise_iff_getElem.mp sep i j hi hj lt e)
  · subst j
    rfl
  · exact False.elim (List.pairwise_iff_getElem.mp sep j i hj hi gt e.symm)

private theorem row_eq {v : Row} (nd : (v.map Prod.fst).Nodup)
    (ranks : u.map Prod.fst = v.map Prod.fst) (sub : u ⊆ v) : u = v := by
  apply List.ext_getElem (by simpa using congrArg List.length ranks)
  intro i hi hj
  apply unique_mark nd (sub (List.getElem_mem hi)) (List.getElem_mem hj)
  have eq : (u.map Prod.fst)[i]'(by simpa) = (v.map Prod.fst)[i]'(by simpa) := by
    simp [ranks]
  simpa only [List.getElem_map] using eq

private theorem varying_bit (h : Box c n) (big : 1 < c.length) (hu : u ∈ c) :
    ∃ x ∈ u, ∃ v ∈ c, x ∉ v := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (show 0 < (c.erase u).length by
    rw [List.length_erase_of_mem hu]
    omega)
  have hv' := List.mem_of_mem_erase hv
  apply Classical.byContradiction
  intro no
  have eq : u = v := by
    apply row_eq (h.fresh _ hv') (h.same _ hu _ hv')
    intro x hx
    exact Classical.byContradiction (fun miss => no ⟨x,hx,v,hv',miss⟩)
  exact h.distinct.not_mem_erase (eq.symm ▸ hv)

private theorem Box.bisect (h : Box c n) (big : 1 < c.length) (hu : u ∈ c) :
    ∃ A B : Cell, 0 < n ∧ u ∈ A ∧ c.Perm (A ++ B) ∧ Box A (n-1) ∧ Box B (n-1) := by
  obtain ⟨⟨i,s⟩,mem,v,hv,miss⟩ := varying_bit h big hu
  obtain ⟨z,nd,fixed⟩ := h.fixed
  have free : i ∉ z.map Prod.fst := by
    intro present
    obtain ⟨mark,hm,rank⟩ := List.mem_map.mp present
    have same : mark = (i,s) := unique_mark (h.fresh _ hu) ((fixed u hu).1 hm) mem rank
    subst mark
    exact miss ((fixed v hv).1 hm)
  have pos : 0 < n := by
    have sub : i :: z.map Prod.fst ⊆ u.map Prod.fst := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact List.mem_map.mpr ⟨_,mem,rfl⟩
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp hj
      exact List.mem_map.mpr ⟨x,(fixed _ hu).1 hx,eq⟩
    have le := mass_subset (List.nodup_cons.mpr ⟨free,nd⟩) sub (fun _ => 1)
    simp only [mass_const,Nat.mul_one,List.length_cons,List.length_map] at le
    have := (fixed _ hu).2
    omega
  have branch (p : Row → Bool) (t : Bool) (hold : ∀ w ∈ c.filter p, (i,t) ∈ w) :
      Box (c.filter p) (n-1) := by
    have sub : c.filter p ⊆ c := fun _ hx => (List.mem_filter.mp hx).1
    refine ⟨h.distinct.filter _,fun _ hw => h.fresh _ (sub hw),
      fun _ hw _ hx => h.same _ (sub hw) _ (sub hx),(i,t)::z,?_,?_⟩
    · rw [List.map_cons]
      exact List.nodup_cons.mpr ⟨free,nd⟩
    intro w hw
    obtain ⟨inc,lim⟩ := fixed _ (sub hw)
    refine ⟨?_,by rw [List.length_cons]; omega⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hold w hw
    exact inc hx
  let p := fun w : Row => decide ((i,s) ∈ w)
  refine ⟨_,_,pos,List.mem_filter.mpr ⟨hu,show p u = true by simp [p,mem]⟩,
    (List.filter_append_perm p c).symm, branch _ s ?_,branch _ (!s) ?_⟩
  · intro w mw
    exact of_decide_eq_true (List.mem_filter.mp mw).2
  intro w mw
  have hw := (List.mem_filter.mp mw).1
  have occ : i ∈ w.map Prod.fst := by
    rw [← h.same _ hu _ hw]
    exact List.mem_map.mpr ⟨_,mem,rfl⟩
  obtain ⟨⟨j,t⟩,mt,eq⟩ := List.mem_map.mp occ
  change j = i at eq
  subst j
  have no : (i,s) ∉ w := by simpa [p] using (List.mem_filter.mp mw).2
  have ne : t ≠ s := by rintro rfl; exact no mt
  have other : t = !s := by cases t <;> cases s <;> first | rfl | contradiction
  rwa [← other]

private theorem Box.cap (h : Box c n) : c.length ≤ 2^n := by
  induction n generalizing c with
  | zero =>
    apply Nat.le_of_not_gt
    intro gt
    obtain ⟨u,hu⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt gt)
    obtain ⟨_,_,absurd,_⟩ := h.bisect gt hu
    exact Nat.lt_irrefl 0 absurd
  | succ n ih =>
    by_cases small : c.length ≤ 1
    · exact Nat.le_trans small (Nat.pow_pos (by decide : 0 < 2))
    have gt := Nat.lt_of_not_ge small
    obtain ⟨u,hu⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt gt)
    obtain ⟨A,B,_,_,pm,hA,hB⟩ := h.bisect gt hu
    rw [pm.length_eq,List.length_append,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add (ih hA) (ih hB)

private theorem Fair.dimension (h : Fair c n) (hu : u ∈ c) : n ≤ u.length := by
  have all : Box c u.length := by
    refine ⟨h.distinct,h.fresh,h.same,[],by simp,?_⟩
    intro w hw
    have eq := congrArg List.length (h.same _ hw _ hu)
    simp only [List.length_map] at eq
    simp [eq]
  have le := all.cap
  rw [h.size] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

private theorem Fair.peel (h : Fair c n) (hu : u ∈ c) :
    ∃ ps : List Cell, c.Perm (u :: ps.flatten) ∧
      (∀ z ∈ ps, ∃ j, Fair z j) ∧ ps.length ≤ n := by
  induction n generalizing c with
  | zero =>
    have empty : c.erase u = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_erase_of_mem hu,h.size]
    have pm := List.perm_cons_erase hu
    rw [empty] at pm
    exact ⟨[],pm,by simp,by simp⟩
  | succ n ih =>
    have pos : 0 < 2^n := Nat.pow_pos (by decide)
    have total : c.length = 2^n * 2 := h.size.trans (Nat.pow_succ _ _)
    have box : Box c (n+1) := ⟨h.distinct,h.fresh,h.same,h.fixed⟩
    obtain ⟨A,B,_,ua,pm,hA,hB⟩ := box.bisect (by omega) hu
    have len := pm.length_eq
    rw [List.length_append] at len
    have a : A.length ≤ 2^n := hA.cap
    have b : B.length ≤ 2^n := hB.cap
    have fA : Fair A n := hA.full (show A.length = 2^n by omega)
    have fB : Fair B n := hB.full (show B.length = 2^n by omega)
    obtain ⟨ps,pA,good,bound⟩ := ih fA ua
    refine ⟨ps ++ [B],?_,?_,by simp [bound]⟩
    · simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
      exact pm.trans (pA.append_right B)
    intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact good w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨n,fB⟩

private theorem Partition.peel (h : Partition c parts) (hu : u ∈ c) :
    ∃ ps : List Cell, c.Perm (u :: ps.flatten) ∧
      (∀ z ∈ ps, ∃ j, Fair z j) ∧ ps.length ≤ parts.length + u.length := by
  obtain ⟨a,ha,ma⟩ := List.mem_flatten.mp (h.1.subset hu)
  obtain ⟨n,F⟩ := h.2 _ ha
  obtain ⟨qs,pq,fairs,bound⟩ := F.peel ma
  have pm := h.1.trans (List.perm_cons_erase ha).flatten
  rw [List.flatten_cons] at pm
  refine ⟨qs ++ parts.erase a,?_,?_,?_⟩
  · rw [List.flatten_append]
    exact pm.trans (pq.append_right _)
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact fairs _ hz
    exact h.2 _ (List.mem_of_mem_erase hz)
  rw [List.length_append,List.length_erase_of_mem ha]
  have := F.dimension ma
  omega

/-- Each discarded row costs at most one new cell per bit. -/
theorem Partition.trim (h : Partition c parts) (size : ∀ u ∈ c, u.length = k)
    {d extra : Cell} (pm : c.Perm (d ++ extra)) :
    ∃ ps, Partition d ps ∧ ps.length ≤ parts.length + k*extra.length := by
  induction extra generalizing c parts with
  | nil =>
    rw [List.append_nil] at pm
    exact ⟨parts,⟨pm.symm.trans h.1,h.2⟩,by simp⟩
  | cons u extra ih =>
    have perm : c.Perm (u :: (d ++ extra)) := pm.trans List.perm_middle
    have hu : u ∈ c := perm.symm.subset (.head _)
    obtain ⟨ps,q,good,bound⟩ := h.peel hu
    have eq : ps.flatten.Perm (d ++ extra) := (q.symm.trans perm).cons_inv
    have fresh : Partition ps.flatten ps := ⟨.refl _,good⟩
    obtain ⟨ys,P,B⟩ := ih fresh (fun w mw => size w (q.symm.subset (.tail _ mw))) eq
    refine ⟨ys,P,?_⟩
    rw [List.length_cons,Nat.mul_succ]
    have := size u hu
    omega

end BurntMean.Coins
