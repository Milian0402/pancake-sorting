import TileEnds

/-!
Space cancellation in the tile widening argument (Qin, Sun and Wang,
Lemma 11). Each extra tile has color (0,0). At a common boundary of
two gaps, its position in the colored word is independent of which
of the two adjacent ends was marked.
-/

namespace BurntLimit.Tiles.Orbit

variable {g : Board} {k : Nat}

private def pad (b : Bool) : List Tile := if b then [(0,0)] else []

private def showWord (o : Nat → Nat) (m : Nat → Bool) (ts : List Tile) :=
  (ts.flatMap (insert m)).map (paint (next o))

private def old (o : Nat → Nat) (x : Tile) : Tile := (o x.1 + 1,o x.2 + 1)

private theorem display_tile (o : Nat → Nat) (m : Nat → Bool) (x : Tile) :
    (insert m x).map (paint (next o)) =
      pad (m x.1) ++ [old o x] ++ pad (m x.2) := by
  have one (i : Nat) : next o (3*i+1) = 0 := by unfold next; split <;> omega
  have two (i : Nat) : next o (3*i+2) = 0 := by unfold next; split <;> omega
  have three (i : Nat) : next o (3*i) = o i + 1 := by
    unfold next
    rw [show 3*i%3 = 0 by omega,show 3*i/3 = i by omega]
    simp
  cases a : m x.1 <;> cases b : m x.2 <;>
    simp [pad,old,insert,paint,a,b,one,two,three]

/-- End names strictly inside one gap. -/
private def internal : List Tile → List Nat
  | [] => []
  | [_] => []
  | x :: y :: ys => x.2 :: y.1 :: internal (y :: ys)

private theorem outer (x y : Tile) (ys : List Tile) :
    last (x :: y :: ys) = last (y :: ys) := by
  simp [last,List.getLast?_cons]

private theorem split_names (ts : List Tile) (full : ts ≠ []) :
    ends ts = first ts :: (internal ts ++ [last ts]) := by
  match ts with
  | [] => contradiction
  | [_] => rfl
  | x :: y :: ys =>
    have e : ends (x::y::ys) = x.1 :: x.2 :: ends (y::ys) := rfl
    rw [e,split_names (y :: ys) (by simp),outer]
    rfl

/-- If all internal marks agree, two painted expansions have the
same middle, with possibly different left and right pads. -/
private theorem middle (o : Nat → Nat) (m n : Nat → Bool) (ts : List Tile) (full : ts ≠ [])
    (eq : ∀ i ∈ internal ts, m i = n i) :
    ∃ word : List Tile,
      showWord o m ts = pad (m (first ts)) ++ word ++ pad (m (last ts)) ∧
      showWord o n ts = pad (n (first ts)) ++ word ++ pad (n (last ts)) := by
  match ts with
  | [] => contradiction
  | [x] =>
    refine ⟨[old o x],?_,?_⟩
    · simpa only [showWord,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        display_tile o m x
    · simpa only [showWord,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        display_tile o n x
  | x :: y :: ys =>
    rw [internal] at eq
    obtain ⟨word,a,b⟩ := middle o m n (y :: ys) (by simp)
      (fun i mi => eq i (.tail _ (.tail _ mi)))
    have u := eq x.2 (.head _)
    have v := eq y.1 (.tail _ (.head _))
    have step (f : Nat → Bool) :
        showWord o f (x :: y :: ys) =
          (pad (f x.1) ++ [old o x] ++ pad (f x.2)) ++ showWord o f (y::ys) := by
      rw [showWord,List.flatMap_cons,List.map_append,display_tile]
      rfl
    refine ⟨[old o x] ++ pad (n x.2) ++ pad (n y.1) ++ word,?_,?_⟩
    · rw [step,a,outer]
      simp only [first,List.headD_cons,u,v,List.append_assoc]
    · rw [step,b,outer]
      simp only [first,List.headD_cons,List.append_assoc]

/-- Exclude the free leading end, which is made available to the
next gap when the induction adds that gap. -/
private def rest (g : Board) (k : Nat) := (ends (join g k)).tail

private theorem names (full : g k ≠ []) :
    ends (join g k) = first (g k) :: rest g k := by
  unfold rest
  cases k with
  | zero => rw [join,split_names _ full]; rfl
  | succ k =>
    rw [join,ends,List.flatMap_append]
    change ends (g (k+1)) ++ ends (join g k) = first (g (k+1)) ::
      (ends (g (k+1)) ++ ends (join g k)).tail
    rw [split_names _ full]
    rfl

private theorem rest_succ (full : g (k+1) ≠ []) (prev : g k ≠ []) :
    rest g (k+1) = internal (g (k+1)) ++ (last (g (k+1)) :: first (g k) :: rest g k) := by
  rw [rest,join,ends,List.flatMap_append]
  change (ends (g (k+1)) ++ ends (join g k)).tail = _
  rw [split_names _ full,names prev,List.cons_append,List.tail_cons,List.append_assoc]
  rfl

private theorem tip_in (full : ∀ i ≤ k, g i ≠ []) (p : Port) (hp : p ∈ ports k) :
    tip g p ∈ rest g k := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [rest_succ (full _ (by omega)) (full _ (by omega))]
    apply List.mem_append_right
    rw [ports,List.mem_cons,List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (ih (fun i hi => full i (by omega)) hp))

private def Differs (g : Board) (k : Nat) (m n : Nat → Bool) (x : Nat) :=
  ∃ p ∈ ports k, tip g p = x ∧ m x = n (tip g (revPort p)) ∧ n x = m (tip g (revPort p))

private theorem cases_at {m n : Nat → Bool} {x : Nat} (d : Differs g (k+1) m n x) :
    (x = last (g (k+1)) ∧ m x = n (first (g k)) ∧ n x = m (first (g k))) ∨
    (x = first (g k) ∧ m x = n (last (g (k+1))) ∧ n x = m (last (g (k+1)))) ∨
    Differs g k m n x := by
  obtain ⟨p,hp,e,a,b⟩ := d
  rw [ports,List.mem_cons,List.mem_cons] at hp
  rcases hp with rfl | rfl | hp
  · exact .inl ⟨e.symm,a,b⟩
  · exact .inr (.inl ⟨e.symm,a,b⟩)
  · exact .inr (.inr ⟨p,hp,e,a,b⟩)

private theorem located {m n : Nat → Bool} {x : Nat} (full : ∀ i ≤ k, g i ≠ [])
    (d : Differs g k m n x) : x ∈ rest g k := by
  obtain ⟨p,hp,rfl,_⟩ := d
  exact tip_in full p hp

private theorem swap_pads {a b c d : Bool} (one : a = d) (two : b = c) :
    pad a ++ pad b = pad c ++ pad d := by
  subst a b
  cases c <;> cases d <;> rfl

/-- Only a swapped pair of marks can change a boundary. This covers
the case where one tests the mark on the right first as well. -/
private theorem seam {m n : Nat → Bool} (full : ∀ i ≤ k, g i ≠ [])
    (nd : (last (g (k+1)) :: first (g k) :: rest g k).Nodup)
    (left : m (last (g (k+1))) ≠ n (last (g (k+1))) → Differs g (k+1) m n (last (g (k+1))))
    (right : m (first (g k)) ≠ n (first (g k)) → Differs g (k+1) m n (first (g k))) :
    pad (m (last (g (k+1)))) ++ pad (m (first (g k))) =
      pad (n (last (g (k+1)))) ++ pad (n (first (g k))) := by
  rw [List.nodup_cons,List.mem_cons,not_or,List.nodup_cons] at nd
  by_cases a : m (last (g (k+1))) = n (last (g (k+1)))
  · by_cases b : m (first (g k)) = n (first (g k))
    · rw [a,b]
    rcases cases_at (right b) with ⟨e,_⟩ | ⟨_,u,v⟩ | d
    · exact False.elim (nd.1.1 e.symm)
    · exact swap_pads v.symm u
    · exact False.elim (nd.2.1 (located full d))
  · rcases cases_at (left a) with ⟨_,u,v⟩ | ⟨e,_⟩ | d
    · exact swap_pads u v.symm
    · exact False.elim (nd.1.1 e)
    · exact False.elim (nd.1.2 (located full d))

private theorem cancel_tail (full : ∀ i ≤ k, g i ≠ []) (nd : (rest g k).Nodup)
    (o : Nat → Nat) (m n : Nat → Bool)
    (diff : ∀ x ∈ rest g k, m x ≠ n x → Differs g k m n x) :
    ∃ word : List Tile,
      showWord o m (join g k) = pad (m (first (g k))) ++ word ∧
      showWord o n (join g k) = pad (n (first (g k))) ++ word := by
  induction k with
  | zero =>
    rw [rest,join,split_names _ (full 0 (by omega)),List.tail_cons] at diff
    have same : ∀ x ∈ internal (g 0) ++ [last (g 0)], m x = n x := by
      intro x mx
      apply Classical.byContradiction
      intro ne
      obtain ⟨_,hp,_⟩ := diff x mx ne
      contradiction
    obtain ⟨word,a,b⟩ := middle o m n (g 0) (full 0 (by omega))
      (fun x mx => same _ (List.mem_append_left _ mx))
    have endEq := same _ (List.mem_append_right _ (.head _))
    rw [join,a,b,endEq,List.append_assoc,List.append_assoc]
    exact ⟨_,rfl,rfl⟩
  | succ k ih =>
    have prev : ∀ i ≤ k, g i ≠ [] := fun i hi => full i (by omega)
    rw [rest_succ (full _ (by omega)) (prev _ (by omega))] at nd diff
    obtain ⟨_,un,disj⟩ := List.nodup_append.mp nd
    have internalEq : ∀ x ∈ internal (g (k+1)), m x = n x := by
      intro x mx
      apply Classical.byContradiction
      intro ne
      apply disj x mx x _ rfl
      rcases cases_at (diff _ (List.mem_append_left _ mx) ne) with ⟨rfl,_⟩ | ⟨rfl,_⟩ | d
      · exact .head _
      · exact .tail _ (.head _)
      · exact .tail _ (.tail _ (located prev d))
    have shared := seam prev un
      (diff _ (List.mem_append_right _ (.head _)))
      (diff _ (List.mem_append_right _ (.tail _ (.head _))))
    rw [List.nodup_cons,List.mem_cons,not_or,List.nodup_cons] at un
    have tail : ∀ x ∈ rest g k, m x ≠ n x → Differs g k m n x := by
      intro x mx ne
      rcases cases_at (diff _ (List.mem_append_right _ (.tail _ (.tail _ mx))) ne) with
        ⟨rfl,_⟩ | ⟨rfl,_⟩ | d
      · exact False.elim (un.1.2 mx)
      · exact False.elim (un.2.1 mx)
      · exact d
    obtain ⟨top,a,b⟩ := middle o m n (g (k+1)) (full _ (by omega)) internalEq
    obtain ⟨bottom,c,d⟩ := ih prev un.2.2 tail
    have add (f : Nat → Bool) : showWord o f (join g (k+1)) =
        showWord o f (g (k+1)) ++ showWord o f (join g k) := by
      simp only [showWord,join,List.flatMap_append,List.map_append]
    rw [add,add,a,b,c,d]
    refine ⟨top ++ ((pad (n (last (g (k+1)))) ++ pad (n (first (g k)))) ++ bottom),?_,?_⟩
    · rw [← shared]
      simp only [List.append_assoc]
    · simp only [List.append_assoc]

/-- Space cancellation. The two end-markings may differ on a
boundary only by exchanging the two facing marks. Both painted
expansions are identical as ordered words. -/
theorem cancel {g : Board} {k : Nat} (h : Good g k) (o : Nat → Nat) (m n : Nat → Bool)
    (diff : ∀ x ∈ ends (join g k), m x ≠ n x →
      ∃ p ∈ ports k, tip g p = x ∧ m x = n (tip g (revPort p)) ∧ n x = m (tip g (revPort p))) :
    ((join g k).flatMap (insert m)).map (paint (next o)) =
      ((join g k).flatMap (insert n)).map (paint (next o)) := by
  have nd := h.unique
  rw [names (h.full _ (Nat.le_refl _))] at diff nd
  rw [List.nodup_cons] at nd
  have fixed : m (first (g k)) = n (first (g k)) :=
    Classical.byContradiction (fun ne => nd.1 (located h.full (diff _ (.head _) ne)))
  obtain ⟨_,a,b⟩ := cancel_tail h.full nd.2 o m n
    (fun _ mx => diff _ (.tail _ mx))
  rw [fixed] at a
  exact a.trans b.symm

end BurntLimit.Tiles.Orbit
