import mean.MeanJunction

/-!
# Setups away from the fresh chain

Suppose the first t cuts reached from the exposed top avoid the pivot,
and the graph has no circuit of at most t cuts. Then the new exposed
top starts a path from the pivot, and the move still leaves no short
circuit. Both invariants can be propagated through insertions.
-/

namespace BurntMean.Coins

open BurntLimit

variable {w p s : List Int} {k j t n : Nat} {ms ns : List Mark} {m : Mark}

def Away (w : List Int) (t j : Nat) : Prop :=
  ∀ k ms, k ≤ t → Rooted w k ms → j ∉ ms.map Prod.fst

theorem Away.zero (w : List Int) (j : Nat) : Away w 0 j := by
  intro k ms bound root
  have e : ms.length = 0 := by have := root.length; omega
  simp [List.length_eq_zero_iff.mp e]

theorem Away.step {l r : List Int} {a : Int} (h : l ++ a :: r ∈ sample n) (pos : 1 ≤ j)
    (old : Away (l ++ a :: r) t j) :
    Away (splitStep l a r) (t+1) (Coins.step (l.length+1) (j,true)).1 := by
  intro k ms size win
  cases k with
  | zero =>
    have empty := List.length_eq_zero_iff.mp win.length
    simp [empty]
  | succ k =>
    obtain ⟨tail,rfl,hroot⟩ := win.after_step h
    have miss := old k _ (by omega) hroot
    rw [List.map_cons,List.mem_cons,not_or]
    constructor
    · unfold Coins.step
      split <;> dsimp <;> omega
    · intro mem
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp mem
      apply miss
      rw [List.map_map]
      refine List.mem_map.mpr ⟨u,hu,?_⟩
      rw [Function.comp_apply]
      unfold Coins.step at eq
      unfold unstep
      split at eq <;> split <;> dsimp at * <;> omega

private theorem added (old : Window w k ms)
    (inside : 1 ≤ m.1 ∧ m.1 < w.length) (avoids : m.1 ∉ ms.map Prod.fst)
    (links : Bridge w (w.headD 0) ms (display w m).2) :
    Rooted w (k+1) (ms ++ [m]) := by
  have full : Linked w (w.headD 0) (ms ++ [m]) := links.join (ns := []) True.intro
  refine ⟨⟨by simp [old.length],?_,?_,?_⟩,full⟩
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact old.bounds y h
    · rw [List.mem_singleton.mp h]
      exact inside
  · rw [List.map_append,List.nodup_append]
    refine ⟨old.fresh,by simp,?_⟩
    intro i hi z hz e
    have same : z = m.1 := by simpa using hz
    exact avoids ((e.trans same) ▸ hi)
  · intro a ns eq
    rw [eq,Linked] at full
    exact full.2

private theorem interior (hp : p ≠ []) (hs : s ≠ []) :
    1 ≤ p.length ∧ p.length < (p ++ s).length := by
  have left := List.length_pos_iff.mpr hp
  have right := List.length_pos_iff.mpr hs
  rw [List.length_append]
  omega

theorem NoShort.setup (hp : p ≠ []) (hs : s ≠ [])
    (acyclic : NoShort (p ++ s) t) (away : Away (p ++ s) t p.length) :
    NoShort (BurntLimit.flip p ++ s) t := by
  apply (pull_setup p s).noShort acyclic
  intro ms limit c
  have old := c.window.tail
  have missing : p.length ∉ ms.map Prod.fst :=
    (List.nodup_cons.mp (show p.length :: ms.map Prod.fst |>.Nodup from c.window.fresh)).1
  have closed := c.closed
  rw [replacement_slot hp] at closed
  have rel : Bridge (p ++ s) ((p ++ s).headD 0) (ms.map (setupMark p.length))
      (display (p ++ s) (p.length,true)).2 :=
    (pull_setup _ _).bridge old.bounds missing closed
  have root := added (old.before_setup missing) (interior hp hs) (setup_avoids old missing) rel
  exact away _ _ limit root (by simp)

private theorem exposes (hp : p ≠ []) (s : List Int) :
    (BurntLimit.flip p ++ s).headD 0 = (display (p ++ s) (p.length,true)).1 := by
  have ne : BurntLimit.flip p ≠ [] := by simp [BurntLimit.flip,hp]
  have eq := replacement_slot ne s
  rw [BurntLimit.flip_flip, show (BurntLimit.flip p).length = p.length by simp [BurntLimit.flip]] at eq
  exact (congrArg Prod.fst eq).symm


theorem Rooted.before_setup (hp : p ≠ []) (hs : s ≠ []) (acyclic : NoShort (p ++ s) t)
    (away : Away (p ++ s) t p.length) (small : k ≤ t)
    (win : Rooted (BurntLimit.flip p ++ s) k ms) :
    p.length ∉ ms.map Prod.fst ∧
    Window (p ++ s) (k+1) ((p.length,true) :: ms.map (setupMark p.length)) := by
  have absent : p.length ∉ ms.map Prod.fst := by
    intro visit
    obtain ⟨⟨j,b⟩,hm,e⟩ := List.mem_map.mp visit
    change j = p.length at e
    subst j
    obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
    have pre := win.toWindow.start
    have miss : p.length ∉ u.map Prod.fst := win.toWindow.fresh_at.1
    have old := pre.before_setup miss
    have no := setup_avoids pre miss
    have len := win.length
    rw [List.length_append,List.length_cons] at len
    have bridge := win.top.cut
    rw [exposes hp] at bridge
    cases b with
    | true =>
      rw [replacement_slot hp] at bridge
      have rel : Bridge (p ++ s) (display (p ++ s) (p.length,true)).1
          (u.map (setupMark p.length)) (display (p ++ s) (p.length,true)).2 :=
        (pull_setup p s).bridge pre.bounds miss bridge
      have c : Circuit (p ++ s) (p.length,true) (u.map (setupMark p.length)) :=
        circuit_of (List.forall_mem_cons.mpr ⟨interior hp hs,old.bounds⟩)
          (List.nodup_cons.mpr ⟨no,old.fresh⟩) rel
      exact acyclic _ _ (by rw [List.length_map]; omega) c
    | false =>
      have eq : (display (BurntLimit.flip p ++ s) (p.length,false)).2 =
             (p ++ s).headD 0 := congrArg Prod.fst (replacement_slot hp s)
      rw [eq] at bridge
      have rel : Bridge (p ++ s) (display (p ++ s) (p.length,true)).1
          (u.map (setupMark p.length)) ((p ++ s).headD 0) :=
        (pull_setup p s).bridge pre.bounds miss bridge
      have avoid : p.length ∉ (backwards (u.map (setupMark p.length))).map Prod.fst := by
         rw [backwards_ranks,List.mem_reverse]
         exact no
      have root := added (m := (p.length,false)) old.reverse (interior hp hs) avoid rel.reverse
      exact away _ _ (by omega) root (by simp)
  have link := win.top
  rw [exposes hp] at link
  exact ⟨absent,(win.toWindow.before_setup absent).prepend (interior hp hs)
    (setup_avoids win.toWindow absent) ((pull_setup p s).link win.bounds absent link)⟩

theorem seed_noShort (a : Int) (t : Nat) : NoShort [a] t := by
  intro m ms _ c
  have := c.window.bounds m (.head _)
  simp at this
  omega

end BurntMean.Coins
