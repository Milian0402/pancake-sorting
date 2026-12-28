import rate.Realization

/-!
Physical piece numbers and ranks of oriented item slots. A piece has
one number in either orientation. Its two directed traversals occupy
separate parts of the signed order used for the ranks.
-/
namespace BurntLimit.Rate.Freezing
open Centers.Projection Batching Ledger Splices Tally Blocks Payment Incidences

variable {ps : Chain} {es : Edges} {u : Word} {x y z : Int}

private theorem numbers (nd : (ps.flatten.map Int.natAbs).Nodup) :
    ∃ (piece : Nat → Nat) (read : Nat → Word),
      ∀ w ∈ ps, ∃ i, read i = w ∧ ∀ x ∈ w.map Int.natAbs, piece x = i := by
  induction ps with
  | nil => exact ⟨fun _ => 0,fun _ => [],by simp⟩
  | cons u ps ih =>
    rw [List.flatten_cons,List.map_append] at nd
    obtain ⟨_,tail,apart⟩ := List.nodup_append.mp nd
    obtain ⟨piece,read,ok⟩ := ih tail
    refine ⟨fun x => if x ∈ u.map Int.natAbs then 0 else piece x + 1,
      fun i => if i = 0 then u else read (i-1),?_⟩
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨0,rfl,fun x mx => if_pos mx⟩
    obtain ⟨i,rfl,all⟩ := ok w m
    refine ⟨i+1,by simp,?_⟩
    intro x mx
    have later : x ∈ ps.flatten.map Int.natAbs := by
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mx
      exact List.mem_map_of_mem (List.mem_flatten.mpr ⟨_,m,ma⟩)
    dsimp only
    rw [if_neg (fun mem => apart x mem x later rfl),all x mx]

private theorem unique (nd : (labelsOf es).Nodup)
    (l : (x,y) ∈ es) (r : (x,z) ∈ es) : y = z := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨avoid,d⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp l with h|m <;> rcases List.mem_cons.mp r with k|n
    · exact (Prod.mk.inj (h.trans k.symm)).2
    · subst e; exact (avoid (List.mem_map.mpr ⟨_,n,rfl⟩)).elim
    · subst e; exact (avoid (List.mem_map.mpr ⟨_,m,rfl⟩)).elim
    · exact ih d m n

private theorem adjacent (m : (x,y) ∈ directed u) : ∃ l r, u = l ++ x::y::r := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    cases u with
    | nil => contradiction
    | cons b u =>
      rcases List.mem_cons.mp m with eq|m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨[],u,rfl⟩
      obtain ⟨l,r,eq⟩ := ih m
      exact ⟨a::l,r,by rw [eq];rfl⟩

private theorem endpoints (v : Valid u) (hit : (x,y) ∈ bonds u) :
    x.natAbs ∈ u.map Int.natAbs ∧ y.natAbs ∈ u.map Int.natAbs ∧
    x.natAbs ≠ y.natAbs ∧ y ≠ 0 := by
  have one {a b : Int} (m : (a,b) ∈ directed u) :
      a.natAbs ∈ u.map Int.natAbs ∧ b.natAbs ∈ u.map Int.natAbs ∧
      a.natAbs ≠ b.natAbs ∧ a ≠ 0 ∧ b ≠ 0 := by
    obtain ⟨l,r,rfl⟩ := adjacent m
    have nd := v.1
    rw [List.map_append] at nd
    have ne := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    have zero := v.2
    simp only [List.mem_append,List.mem_cons,not_or] at zero
    exact ⟨List.mem_map_of_mem (List.mem_append_right _ (.head _)),
      List.mem_map_of_mem (List.mem_append_right _ (.tail _ (.head _))),
      fun e => ne (List.mem_cons.mpr (.inl e)),Ne.symm zero.2.1,Ne.symm zero.2.2.1⟩
  rcases List.mem_append.mp hit with m|m
  · obtain ⟨a,b,c,_,d⟩ := one m
    exact ⟨a,b,c,d⟩
  · have rev : (-y,-x) ∈ directed u := by simpa only [flip_flip] using Fragments.rev_mem m
    have h := one rev
    simp only [Int.natAbs_neg] at h
    exact ⟨h.2.1,h.1,Ne.symm h.2.2.1,by have := h.2.2.2.1;omega⟩

private theorem ordered (v : Valid u) : (u ++ flip u).Nodup := by
  have equiv (w : Word) : (faces w).Perm (w ++ flip w) := by
    induction w with
    | nil => exact .nil
    | cons a w ih =>
      rw [show flip (a::w) = flip w ++ [-a] by simp [flip],List.cons_append,
        ← List.append_assoc]
      exact .cons _ ((ih.cons _).trans (List.perm_append_singleton _ _).symm)
  exact (equiv _).nodup (distinct_faces v)

private def order (w : Word) := (w ++ flip w).map (fun i => decode (-i))

private theorem rise (v : Valid u) (hit : (x,y) ∈ bonds u) :
    (order u).idxOf (decode (-x)) < (order u).idxOf (turn (decode y)) := by
  have ne := (endpoints v hit).2.2.2
  have opp : turn (decode y) = decode (-y) := by
    by_cases h : y < 0 <;> simp [turn,decode,h] <;> omega
  have nd : (order u).Nodup := List.pairwise_map.mpr
    ((ordered v).imp (fun ne eq => ne (Int.neg_inj.mp (decode_eq eq))))
  have showBoth : ∃ l r, u ++ flip u = l ++ x::y::r := by
    rcases List.mem_append.mp hit with m|m
    · obtain ⟨l,r,e⟩ := adjacent m
      refine ⟨l,r ++ flip u,?_⟩
      conv => lhs;lhs;rw [e]
      rw [List.append_assoc]
      rfl
    · obtain ⟨l,r,e⟩ := adjacent m
      exact ⟨u ++ l,r,by rw [e,List.append_assoc]⟩
  obtain ⟨l,r,e⟩ := showBoth
  rw [opp]
  simp only [order,e,List.map_append,List.map_cons] at nd ⊢
  obtain ⟨_,rest,apart⟩ := List.nodup_append.mp nd
  have ne := (List.nodup_cons.mp rest).1
  have diff : decode (-y) ≠ decode (-x) := fun h => ne (List.mem_cons.mpr (.inl h.symm))
  rw [List.idxOf_append,List.idxOf_append,if_neg (fun m => apart _ m _ (.head _) rfl),
    if_neg (fun m => apart _ m _ (.tail _ (.head _)) rfl)]
  have off : (decode (-x) == decode (-y)) = false := by simpa using Ne.symm diff
  simp [List.idxOf_cons,off]

theorem ranked {ps : Chain} (real : Scan.Pieces ps) :
    ∃ (R : Pairing) (piece : Nat → Nat) (rank : Slot → Nat),
      (∀ a b, R.bond a b ↔ ∃ x y : Int, (x,y) ∈ ps.flatMap bonds ∧
        a = decode (-x) ∧ b = decode y) ∧
      (∀ a b, R.bond a b → piece a.1 = piece b.1 ∧ rank a < rank (turn b)) ∧
      (∀ u ∈ ps, ∀ w ∈ ps, ∀ x ∈ u.map Int.natAbs, ∀ y ∈ w.map Int.natAbs,
        piece x = piece y → u = w) := by
  have nd := (List.nodup_append.mp ((boundary_perm ps).nodup
    (distinct_faces real.valid))).1
  have sub : ps.flatMap bonds ⊆ bonds ps.flatten := by
    intro e m
    exact List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr m) (Register.contains_pieces ps e))
  let R : Pairing := {
    bond := fun a b => ∃ x y : Int, (x,y) ∈ ps.flatMap bonds ∧
      a = decode (-x) ∧ b = decode y
    symmetric := by
      rintro _ _ ⟨x,y,h,rfl,rfl⟩
      obtain ⟨u,m,e⟩ := List.mem_flatMap.mp h
      exact ⟨-y,-x,List.mem_flatMap.mpr ⟨u,m,Fragments.swap e⟩,by simp,rfl⟩
    proper := by
      rintro _ ⟨x,y,h,rfl,e⟩
      have neq := (endpoints real.valid (sub h)).2.2.1
      exact neq (by simpa only [Int.natAbs_neg] using congrArg Int.natAbs (decode_eq e))
    unique := by
      rintro _ _ _ ⟨x,y,l,rfl,rfl⟩ ⟨w,z,r,e,rfl⟩
      obtain rfl := Int.neg_inj.mp (decode_eq e)
      exact congrArg decode (unique nd l r)
  }
  obtain ⟨piece,read,ok⟩ := numbers real.valid.1
  refine ⟨R,piece,(order ps.flatten).idxOf,fun _ _ => Iff.rfl,?_,?_⟩
  · rintro _ _ ⟨x,y,h,rfl,rfl⟩
    refine ⟨?_,rise real.valid (sub h)⟩
    obtain ⟨u,mu,e⟩ := List.mem_flatMap.mp h
    obtain ⟨i,_,same⟩ := ok _ mu
    have clean := real.valid.1
    rw [List.map_flatten] at clean
    have valid : Valid u :=
      ⟨(List.pairwise_flatten.mp clean).1 _ (List.mem_map_of_mem mu),
       fun m => real.valid.2 (List.mem_flatten.mpr ⟨u,mu,m⟩)⟩
    obtain ⟨a,b,_⟩ := endpoints valid e
    simpa only [decode,Int.natAbs_neg] using (same _ a).trans (same _ b).symm
  · intro u mu w mw x mx y my eq
    obtain ⟨i,l,first⟩ := ok u mu
    obtain ⟨j,r,last⟩ := ok w mw
    rw [first _ mx,last _ my] at eq
    exact l.symm.trans ((congrArg read eq).trans r)

end BurntLimit.Rate.Freezing
