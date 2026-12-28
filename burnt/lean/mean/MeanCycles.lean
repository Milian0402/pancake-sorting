import mean.MeanInsertion

/-!
# Short alternating cycles

A bridge follows the blue links of an oriented list of cuts, requiring
the first input and final output to join two specified slots. A cycle
is a window whose end slots also join. A cycle may be read in either
direction and from any one of its cuts.
-/

namespace BurntMean.Coins

open BurntLimit Split

variable {w v : List Int} {k j n t : Nat} {ms ns : List Mark} {a b : Mark} {x y : Int}

def Bridge (w : List Int) (x : Int) : List Mark → Int → Prop
  | [], y => x + y = 1
  | m :: ts, y => x + (display w m).2 = 1 ∧ Bridge w (display w m).1 ts y

theorem Bridge.toLinked (h : Bridge w x ms y) : Linked w x ms := by
  induction ms generalizing x with
  | nil => exact True.intro
  | cons a ms ih =>
    rw [Bridge] at h
    exact ⟨h.1,ih h.2⟩

theorem Bridge.extend (h : Bridge w x ms (display w a).2)
    (step : (display w a).1 + y = 1) : Bridge w x (ms ++ [a]) y := by
  induction ms generalizing x with
  | nil => exact ⟨h,step⟩
  | cons b ms ih =>
    rw [Bridge] at h
    exact ⟨h.1,ih h.2⟩

theorem Bridge.join (h : Bridge w x ms (display w a).2)
    (tail : Linked w (display w a).1 ns) : Linked w x (ms ++ a :: ns) := by
  induction ms generalizing x with
  | nil => exact ⟨h,tail⟩
  | cons b ms ih =>
    rw [Bridge] at h
    exact ⟨h.1,ih h.2⟩

theorem Linked.cut (h : Linked w x (ms ++ a :: ns)) : Bridge w x ms (display w a).2 := by
  induction ms generalizing x with
  | nil =>
    change Linked w x (a :: ns) at h
    rw [Linked] at h
    exact h.1
  | cons b ms ih =>
    rw [List.cons_append,Linked] at h
    exact ⟨h.1,ih h.2⟩

theorem Bridge.reverse (h : Bridge w x ms y) : Bridge w y (backwards ms) x := by
  induction ms generalizing x with
  | nil =>
    rw [Bridge] at h
    change y+x = 1
    omega
  | cons a ms ih =>
    rw [Bridge] at h
    rw [backwards_cons]
    apply Bridge.extend
    · rw [display_swap]
      exact ih h.2
    · rw [display_swap]
      exact (Int.add_comm _ _).trans h.1

theorem Pull.bridge {back : Mark → Mark} {f : Int → Int} (p : Pull v w j back f)
    (bounds : ∀ m ∈ ms, 1 ≤ m.1 ∧ m.1 < w.length)
    (avoid : j ∉ ms.map Prod.fst)
    (h : Bridge w (f x) ms (f y)) : Bridge v x (ms.map back) y := by
  induction ms generalizing x with
  | nil => exact p.blue _ _ h
  | cons m ms ih =>
    rw [List.map_cons,List.mem_cons,not_or] at avoid
    have hm := bounds _ (.head _)
    rw [Bridge,p.slots _ hm.1 hm.2 (Ne.symm avoid.1)] at h
    exact ⟨p.blue _ _ h.1, ih (fun _ h' => bounds _ (.tail _ h')) avoid.2 h.2⟩

structure Circuit (w : List Int) (a : Mark) (ms : List Mark) : Prop where
  window : Window w (ms.length+1) (a :: ms)
  closed : Bridge w (display w a).1 ms (display w a).2

/-- No circuit of at most t ordinary cuts. -/
def NoShort (w : List Int) (t : Nat) : Prop :=
  ∀ a ms, ms.length + 1 ≤ t → ¬ Circuit w a ms

theorem circuit_of (bounds : ∀ m ∈ a::ms, 1 ≤ m.1 ∧ m.1 < w.length)
    (fresh : ((a :: ms).map Prod.fst).Nodup)
    (closed : Bridge w (display w a).1 ms (display w a).2) : Circuit w a ms := by
  refine ⟨⟨rfl,bounds,fresh,?_⟩,closed⟩
  intro b ns eq
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  exact closed.toLinked

theorem Circuit.rotate (h : Circuit w a (b :: ms)) : Circuit w b (ms ++ [a]) := by
  have pm : (a :: b :: ms).Perm (b :: (ms ++ [a])) := by
    exact (List.perm_append_comm (l₁ := [a]) (l₂ := b :: ms))
  refine circuit_of (fun _ hm => h.window.bounds _ (pm.symm.subset hm))
    ((pm.map Prod.fst).nodup h.window.fresh) ?_
  have cl := h.closed
  rw [Bridge] at cl
  exact cl.2.extend cl.1

theorem Circuit.through (h : Circuit w a ms) (mem : b ∈ a :: ms) :
    ∃ ts, Circuit w b ts ∧ ts.length = ms.length := by
  have move {p r : List Mark} {m : Mark} (h : Circuit w m (p ++ b :: r)) :
      ∃ ts, Circuit w b ts ∧ ts.length = (p ++ b :: r).length := by
    induction p generalizing m r with
    | nil => exact ⟨_,h.rotate,by simp⟩
    | cons z p ih =>
      rw [List.cons_append] at h
      have next := h.rotate
      rw [List.append_assoc,List.cons_append] at next
      obtain ⟨ts,ct,len⟩ := ih next
      exact ⟨ts,ct,by simp at len ⊢; omega⟩
  rcases List.mem_cons.mp mem with rfl|mem
  · exact ⟨_,h,rfl⟩
  obtain ⟨p,r,rfl⟩ := List.append_of_mem mem
  exact move h

theorem Circuit.reverse (h : Circuit w a ms) :
    Circuit w (otherSide a) (backwards ms) := by
  refine circuit_of ?_ ?_ ?_
  · intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h.window.bounds a (.head _)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact h.window.bounds x (.tail _ (List.mem_reverse.mp hx))
  · have fresh := h.window.fresh
    rw [List.map_cons,List.nodup_cons] at fresh
    rw [List.map_cons,backwards_ranks,List.nodup_cons]
    exact ⟨fun e => fresh.1 (List.mem_reverse.mp e),(List.reverse_perm _).symm.nodup fresh.2⟩
  · rw [display_swap]
    exact h.closed.reverse

theorem Circuit.facing (h : Circuit w a ms) (mem : j ∈ (a :: ms).map Prod.fst) :
    ∃ ts, Circuit w (j,true) ts ∧ ts.length = ms.length := by
  obtain ⟨⟨i,b⟩,him,eq⟩ := List.mem_map.mp mem
  change i = j at eq
  subst i
  obtain ⟨ts,c,len⟩ := h.through him
  cases b with
  | true => exact ⟨ts,c,len⟩
  | false => exact ⟨_,c.reverse,(backwards_length _).trans len⟩

theorem Pull.circuit {back : Mark → Mark} {f : Int → Int} (p : Pull v w j back f)
    (c : Circuit w a ms) (avoid : j ∉ (a::ms).map Prod.fst) :
    Circuit v (back a) (ms.map back) := by
  have win := p.window c.window avoid
  rw [List.map_cons] at win
  rw [List.map_cons,List.mem_cons,not_or] at avoid
  have bound := c.window.bounds a (.head _)
  have h := c.closed
  rw [p.slots a bound.1 bound.2 (Ne.symm avoid.1)] at h
  exact ⟨by simpa using win, p.bridge c.window.tail.bounds avoid.2 h⟩

theorem Pull.noShort {back : Mark → Mark} {f : Int → Int} (p : Pull v w j back f)
    (old : NoShort v t)
    (no : ∀ ms : List Mark, ms.length+1 ≤ t → ¬ Circuit w (j,true) ms) : NoShort w t := by
  intro a ms size c
  by_cases hit : j ∈ (a :: ms).map Prod.fst
  · obtain ⟨ts,m,len⟩ := c.facing hit
    exact no ts (by omega) m
  · exact old _ _ (by simpa using size) (p.circuit c hit)

theorem Bridge.last (h : Bridge w x (ms ++ [b]) y) : (display w b).1 + y = 1 := by
  induction ms generalizing x with
  | nil =>
    change Bridge w x [b] y at h
    rw [Bridge] at h
    exact h.2
  | cons a ms ih =>
    rw [List.cons_append,Bridge] at h
    exact ih h.2

theorem NoShort.step {l r : List Int} {a : Int} (h : l ++ a :: r ∈ sample n)
    (old : NoShort (l ++ a :: r) t) : NoShort (splitStep l a r) t := by
  apply (pull_step h).noShort old
  intro ms _ c
  have first : (splitStep l a r).headD 0 +
      (display (splitStep l a r) (l.length+1,true)).2 = 1 := by
    rw [fresh_cut h,split_shape,List.headD_cons]
    simp only [second]
    omega
  by_cases empty : ms = []
  · subst ms
    have closed := c.closed
    rw [Bridge] at closed
    exact output_ne_top (split_sample h) (c.window.bounds _ (.head _)) (by omega)
  · obtain ⟨u,b,rfl⟩ : ∃ u b, ms = u ++ [b] :=
      ⟨_,_,(List.dropLast_concat_getLast empty).symm⟩
    have edge := c.closed.last
    exact output_ne_top (split_sample h) (c.window.bounds b (by simp)) (by omega)

end BurntMean.Coins
