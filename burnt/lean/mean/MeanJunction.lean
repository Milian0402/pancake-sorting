import mean.MeanCycles

/-!
# A proper setup connects two arms

The replacement cut shares one slot with the old pivot. Its other
slot is the old top. The new exposed top is the slot removed from
the pivot. This identifies both arms of every crossing window.
-/

namespace BurntMean.Coins

open BurntLimit

variable {w p s : List Int} {k j t : Nat} {ms ns : List Mark} {m : Mark}

private theorem top_output (hp : p ≠ []) (s : List Int) :
    (display (p ++ s) (p.length,true)).1 = (BurntLimit.flip p ++ s).headD 0 := by
  change -((p ++ s)[p.length-1]?).getD 0 = _
  generalize eq : p.getLast hp = a
  have f : p = p.dropLast ++ [a] := by rw [← eq, List.dropLast_concat_getLast hp]
  conv =>
    lhs
    rw [f,List.length_append,List.length_singleton,Nat.add_sub_cancel,
      List.append_assoc,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  conv => rhs; rw [f,flip_append]
  rfl

theorem replacement_slot (hp : p ≠ []) (s : List Int) :
    display (BurntLimit.flip p ++ s) (p.length,true) =
      ((p ++ s).headD 0, (display (p ++ s) (p.length,true)).2) := by
  apply Prod.ext
  · have h := top_output (p := BurntLimit.flip p) (by simp [BurntLimit.flip,hp]) s
    rw [BurntLimit.flip_flip, show (BurntLimit.flip p).length = p.length by simp [BurntLimit.flip]] at h
    exact h
  · change ((BurntLimit.flip p ++ s)[p.length]?).getD 0 = ((p ++ s)[p.length]?).getD 0
    have len : (BurntLimit.flip p).length = p.length := by simp [BurntLimit.flip]
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),len]

private theorem setup_inj_rank (j : Nat) (lo : 1 ≤ m.1) (ne : m.1 ≠ j) :
    (setupMark j m).1 ≠ j := by
  unfold setupMark
  split <;> (try dsimp) <;> omega

theorem setup_avoids (w : Window (BurntLimit.flip p ++ s) k ms)
    (avoid : p.length ∉ ms.map Prod.fst) :
    p.length ∉ (ms.map (setupMark p.length)).map Prod.fst := by
  rw [List.map_map]
  intro h
  obtain ⟨m,hm,eq⟩ := List.mem_map.mp h
  exact setup_inj_rank _ (w.bounds _ hm).1
    (fun same => avoid (List.mem_map.mpr ⟨m,hm,same⟩)) eq

private theorem pivot_inside (hp : p ≠ []) (hs : s ≠ []) :
    1 ≤ p.length ∧ p.length < (p ++ s).length := by
  have left := List.length_pos_iff.mpr hp
  have right := List.length_pos_iff.mpr hs
  rw [List.length_append]
  omega

theorem Window.prepend (tail : Window w k ms)
    (inside : 1 ≤ m.1 ∧ m.1 < w.length) (avoid : m.1 ∉ ms.map Prod.fst)
    (chain : Linked w (display w m).1 ms) : Window w (k+1) (m :: ms) := by
  refine ⟨by rw [List.length_cons,tail.length],
    List.forall_mem_cons.mpr ⟨inside,tail.bounds⟩,
    List.nodup_cons.mpr ⟨avoid,tail.fresh⟩,?_⟩
  intro a ns eq
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  exact chain

theorem Window.from_top (tail : Window w k ms)
    (link : Linked w (w.headD 0) ms) : Rooted w k ms := ⟨tail,link⟩

/-- Read the post-setup window with the new pivot facing left.
The earlier marks read backwards follow an old path starting at the
pivot. The later marks form a path beginning at the old exposed top. -/
theorem junction (hp : p ≠ []) (hs : s ≠ [])
    (win : Window (BurntLimit.flip p ++ s) k (ms ++ (p.length,true) :: ns)) :
    Window (p ++ s) (ms.length+1)
      ((p.length,false) :: (backwards ms).map (setupMark p.length)) ∧
    Rooted (p ++ s) ns.length (ns.map (setupMark p.length)) := by
  have rev := win.reverse
  rw [backwards_append,backwards_cons,List.append_assoc,List.singleton_append] at rev
  have left : Window (BurntLimit.flip p ++ s) (backwards ms).length (backwards ms) :=
    rev.finish.tail
  have right : Window (BurntLimit.flip p ++ s) ns.length ns := win.finish.tail
  have awayL := rev.fresh_at.2
  have awayR := win.fresh_at.2
  have linksL := rev.afterMark
  have linksR := win.afterMark
  rw [display_swap,replacement_slot hp] at linksL
  rw [replacement_slot hp] at linksR
  constructor
  · rw [← backwards_length ms]
    apply (left.before_setup awayL).prepend (pivot_inside hp hs) (setup_avoids left awayL)
    exact (pull_setup p s).link left.bounds awayL linksL
  · exact ⟨right.before_setup awayR,(pull_setup p s).link right.bounds awayR linksR⟩

theorem setup_windows (hp : p ≠ []) (hs : s ≠ [])
    (win : Window (BurntLimit.flip p ++ s) k ms) :
    (p.length ∉ ms.map Prod.fst ∧ Window (p ++ s) k (ms.map (setupMark p.length))) ∨
      ∃ u v, (ms = u ++ (p.length,true) :: v ∨ backwards ms = u ++ (p.length,true) :: v) ∧
        Window (p ++ s) (u.length+1)
          ((p.length,false) :: (backwards u).map (setupMark p.length)) ∧
        Rooted (p ++ s) v.length (v.map (setupMark p.length)) := by
  by_cases visit : p.length ∈ ms.map Prod.fst
  · obtain ⟨u,v,eq⟩ := win.orient visit
    refine .inr ⟨u,v,eq,?_⟩
    rcases eq with eq|eq
    · rw [eq] at win
      exact junction hp hs win
    · have rev := win.reverse
      rw [eq] at rev
      exact junction hp hs rev
  · exact .inl ⟨visit,win.before_setup visit⟩

end BurntMean.Coins
