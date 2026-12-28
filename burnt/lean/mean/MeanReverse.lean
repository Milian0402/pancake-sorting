import mean.MeanEvolution

/-! Reorienting a window swaps every input with its output. -/

namespace BurntMean.Coins

variable {x w : List Int} {k j n : Nat} {ms ns : List Mark} {m : Mark}

def otherSide (m : Mark) : Mark := (m.1,!m.2)
def backwards (ms : List Mark) := ms.reverse.map otherSide

theorem display_swap (w : List Int) (m : Mark) :
    display w (otherSide m) = (display w m).swap := by
  cases h : m.2 <;> simp [display,h,otherSide]

theorem backwards_twice (ms : List Mark) : backwards (backwards ms) = ms := by
  have inv : otherSide ∘ otherSide = id := by funext m; simp [otherSide]
  simp [backwards,List.map_reverse,List.map_map,inv]

theorem backwards_append (ms ns : List Mark) :
    backwards (ms ++ ns) = backwards ns ++ backwards ms := by
  simp [backwards]

theorem backwards_cons (a : Mark) (ms : List Mark) :
    backwards (a :: ms) = backwards ms ++ [otherSide a] := by simp [backwards]

theorem backwards_length (ms : List Mark) : (backwards ms).length = ms.length := by
  simp [backwards]

theorem backwards_ranks (ms : List Mark) :
    (backwards ms).map Prod.fst = (ms.map Prod.fst).reverse := by
  simp [backwards,List.map_reverse,List.map_map,otherSide,Function.comp_def]

theorem Window.afterMark {a : Mark} {p r : List Mark}
    (h : Window w k (p ++ a :: r)) : Linked w (display w a).1 r := by
  have pass {u : List Mark} {z : Int} (link : Linked w z (u ++ a :: r)) :
      Linked w (display w a).1 r := by
    induction u generalizing z with
    | nil => exact (show Linked w z (a :: r) from link).2
    | cons b u ih =>
      rw [List.cons_append,Linked] at link
      exact ih link.2
  have ch := h.chain
  cases p with
  | nil => exact ch _ _ rfl
  | cons b u => exact pass (ch b _ rfl)

def Chain (w : List Int) (ms : List Mark) : Prop :=
  ∀ l a b r, ms = l ++ a :: b :: r → (display w a).1 + (display w b).2 = 1

theorem Window.edges (h : Window w k ms) : Chain w ms := by
  rintro l a b r rfl
  have link := h.afterMark
  rw [Linked] at link
  exact link.1

theorem Chain.link {a : Mark} (h : Chain w (a :: ms)) : Linked w (display w a).1 ms := by
  induction ms generalizing a with
  | nil => exact True.intro
  | cons b ms ih =>
    rw [Linked]
    refine ⟨h [] a b ms rfl,ih ?_⟩
    intro l x y r eq
    exact h (a::l) x y r (by rw [List.cons_append, ← eq])

theorem Window.segment {u v : List Mark} (h : Window w k (u ++ (ms ++ v))) :
    Window w ms.length ms := by
  have nd := h.fresh
  rw [List.map_append,List.map_append,List.nodup_append] at nd
  refine ⟨rfl,fun m hm => h.bounds m (by simp [hm]),(List.nodup_append.mp nd.2.1).1,?_⟩
  rintro a ns rfl
  apply Chain.link
  intro l x y r eq
  exact h.edges (u ++ l) x y (r ++ v) (by rw [eq]; simp)

theorem Window.start {u : List Mark} (h : Window w k (ms ++ u)) : Window w ms.length ms :=
  Window.segment (u := []) h

theorem Window.finish {u : List Mark} (h : Window w k (u ++ ms)) : Window w ms.length ms :=
  Window.segment (u := u) (v := []) (by simpa using h)

theorem Window.tail {m : Mark} (h : Window w k (m :: ms)) : Window w ms.length ms :=
  Window.finish (u := [m]) h

theorem Window.reverse (h : Window w k ms) : Window w k (backwards ms) := by
  refine ⟨(backwards_length _).trans h.length,?_,?_,?_⟩
  · intro m hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact h.bounds a (List.mem_reverse.mp ha)
  · rw [backwards_ranks]
    exact (List.reverse_perm _).nodup_iff.mpr h.fresh
  · intro a ns eq
    apply Chain.link
    intro l b c r split
    have old : ms = backwards r ++ otherSide c :: otherSide b :: backwards l := by
      have e := congrArg backwards (eq.trans split)
      rw [backwards_twice,backwards_append,backwards_cons,backwards_cons] at e
      simpa using e
    have link := h.edges _ _ _ _ old
    rw [display_swap,display_swap] at link
    exact (Int.add_comm _ _).trans link

theorem Window.fresh_at {p r : List Mark} (h : Window w k (p ++ m :: r)) :
    m.1 ∉ p.map Prod.fst ∧ m.1 ∉ r.map Prod.fst := by
  have nd := h.fresh
  rw [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at nd
  exact ⟨fun mem => nd.2.2 _ mem _ (.head _) rfl,nd.2.1.1⟩

theorem Window.orient (h : Window w k ms) (mem : j ∈ ms.map Prod.fst) :
    ∃ p r, ms = p ++ (j,true) :: r ∨ backwards ms = p ++ (j,true) :: r := by
  obtain ⟨⟨i,s⟩,hm,e⟩ := List.mem_map.mp mem
  change i = j at e
  subst i
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hm
  cases s with
  | true => exact ⟨l,r,.inl rfl⟩
  | false => exact ⟨backwards r, backwards l, .inr (by
      rw [backwards_append,backwards_cons,List.append_assoc]
      rfl)⟩

end BurntMean.Coins
