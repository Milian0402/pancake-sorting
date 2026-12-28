import Sorting

/-!
Installing one contact on a stack of signed pieces. The path witnesses
the actual prefix reversals. The permutation tracks the pieces after
contracting the installed contact, independently of their orientations.
-/

namespace BurntLimit

def Reduced (xs : List (List Int)) (a b : List Int) (u v : List (List Int)) : Prop :=
  ∃ (zs : List (List Int)) (m : Nat), Path xs.flatten zs.flatten m ∧ m ≤ 2 ∧
    (zs.map blockKey).Perm ((u ++ [a ++ b] ++ v).map blockKey)

private theorem openPrefix (p s : List Int) :
    ∃ m, Path (p ++ s) (flip p ++ s) m ∧ m ≤ 1 := by
  by_cases ne : p = []
  · subst p
    exact ⟨0, .done _, by decide⟩
  · exact ⟨1, .step p s ne (.done _), Nat.le_refl _⟩

/-- Turn through y and then stop just before the turned copy of x. -/
private theorem outputsRoute (p x q y r : List Int) :
    ∃ m, Path (p ++ x ++ q ++ y ++ r) (q ++ y ++ flip x ++ flip p ++ r) m ∧ m ≤ 2 := by
  obtain ⟨i, first, hi⟩ := openPrefix (p ++ x ++ q ++ y) r
  obtain ⟨j, second, hj⟩ := openPrefix (flip y ++ flip q) (flip x ++ flip p ++ r)
  simp only [flip_append, flip_flip, List.append_assoc] at first second ⊢
  exact ⟨i + j, first.trans second, by omega⟩

/-- Turn through x and then stop just before y. -/
private theorem orderedRoute (p x q y r : List Int) :
    ∃ m, Path (p ++ x ++ q ++ y ++ r) (flip q ++ p ++ x ++ y ++ r) m ∧ m ≤ 2 := by
  obtain ⟨i, first, hi⟩ := openPrefix (p ++ x) (q ++ y ++ r)
  obtain ⟨j, second, hj⟩ := openPrefix (flip x ++ flip p ++ q) (y ++ r)
  simp only [flip_append, flip_flip, List.append_assoc] at first second ⊢
  exact ⟨i + j, first.trans second, by omega⟩

private theorem pullPair (p q r : List (List Int)) (x y : List Int) :
    (p ++ [x] ++ q ++ [y] ++ r).Perm (x :: y :: (p ++ q ++ r)) := by
  simp only [List.append_assoc, List.singleton_append]
  apply List.perm_middle.trans
  apply List.Perm.cons
  change (p ++ (q ++ y :: r)).Perm (y :: (p ++ (q ++ r)))
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_middle

private theorem residual {p q r u v : List (List Int)} {a b x y : List Int}
    (ordered : [blockKey x, blockKey y].Perm [blockKey a, blockKey b])
    (perm : ((p ++ [x] ++ q ++ [y] ++ r).map blockKey).Perm
      ((u ++ [a,b] ++ v).map blockKey)) :
    ((p ++ q ++ r).map blockKey).Perm ((u ++ v).map blockKey) := by
  have cfg := (pullPair p q r x y).map blockKey
  have target := (pullPair u [] v a b).map blockKey
  simp only [List.append_assoc, List.nil_append, List.cons_append] at target perm cfg
  have rep := (cfg.symm.trans perm).trans target
  rw [← List.append_assoc] at rep
  exact (List.perm_append_left_iff [blockKey a, blockKey b]).mp
    ((ordered.symm.append_right ((p ++ q ++ r).map blockKey)).trans rep)

private theorem turned (p : List (List Int)) :
    ((p.reverse.map flip).map blockKey).Perm (p.map blockKey) := by
  rw [List.map_map, show blockKey ∘ flip = blockKey from funext blockKey_flip]
  exact (List.reverse_perm p).map blockKey

private theorem pack {xs u v P Q : List (List Int)} {a b z : List Int}
    (route : ∃ m, Path xs.flatten (P.flatten ++ z ++ Q.flatten) m ∧ m ≤ 2)
    (key : blockKey z = blockKey (a ++ b))
    (rest : ((P ++ Q).map blockKey).Perm ((u ++ v).map blockKey)) :
    Reduced xs a b u v := by
  obtain ⟨m, path, cost⟩ := route
  refine ⟨P ++ [z] ++ Q, m, ?_, cost, ?_⟩
  · simpa only [List.flatten_append, List.flatten_singleton] using path
  · simp only [List.map_append, List.map_cons, key, List.append_assoc,
      List.singleton_append] at rest ⊢
    exact List.perm_middle.trans ((rest.cons _).trans List.perm_middle.symm)

private theorem outputsRest {p q r u v : List (List Int)}
    (rest : ((p ++ q ++ r).map blockKey).Perm ((u ++ v).map blockKey)) :
    ((q ++ (p.reverse.map flip ++ r)).map blockKey).Perm ((u ++ v).map blockKey) := by
  simp only [List.map_append] at rest ⊢
  rw [← List.append_assoc]
  exact (((List.Perm.append_left _ (turned p)).trans List.perm_append_comm).append_right _).trans rest

/-- Join two designated outputs in either physical order. -/
theorem join_outputs {xs : List (List Int)} {a b : List Int} {u v : List (List Int)}
    (p q r : List (List Int))
    (eq : xs = p ++ [a] ++ q ++ [flip b] ++ r ∨ xs = p ++ [flip b] ++ q ++ [a] ++ r)
    (perm : (xs.map blockKey).Perm ((u ++ [a,b] ++ v).map blockKey)) :
    Reduced xs a b u v := by
  rcases eq with rfl | rfl
  · have rest := residual (by rw [blockKey_flip]) perm
    apply pack (P := q) (Q := p.reverse.map flip ++ r) (z := flip (a ++ b))
      _ (blockKey_flip _) (outputsRest rest)
    simpa only [List.flatten_append, List.flatten_singleton, ← flip_flatten,
      flip_append, List.append_assoc] using outputsRoute p.flatten a q.flatten (flip b) r.flatten
  · have rest := residual (by rw [blockKey_flip]; exact List.Perm.swap _ _ _) perm
    apply pack (P := q) (Q := p.reverse.map flip ++ r) (z := a ++ b)
      _ rfl (outputsRest rest)
    simpa only [List.flatten_append, List.flatten_singleton, ← flip_flatten,
      flip_flip, List.append_assoc] using outputsRoute p.flatten (flip b) q.flatten a r.flatten

/-- In this order the first turn opens the designated output and the
second makes the contact with the still untouched piece. -/
theorem join_ordered {xs : List (List Int)} {a b : List Int} {u v : List (List Int)}
    (p q r : List (List Int))
    (eq : xs = p ++ [flip b] ++ q ++ [flip a] ++ r)
    (perm : (xs.map blockKey).Perm ((u ++ [a,b] ++ v).map blockKey)) :
    Reduced xs a b u v := by
  subst xs
  have rest := residual (by rw [blockKey_flip, blockKey_flip]; exact List.Perm.swap _ _ _) perm
  apply pack (P := q.reverse.map flip ++ p) (Q := r) (z := flip (a ++ b))
    _ (blockKey_flip _) _
  · simpa only [List.flatten_append, List.flatten_singleton, ← flip_flatten,
      flip_append, List.append_assoc] using
      orderedRoute p.flatten (flip b) q.flatten (flip a) r.flatten
  · simp only [List.map_append] at rest ⊢
    exact ((((turned q).append_right _).trans List.perm_append_comm).append_right _).trans rest

end BurntLimit
