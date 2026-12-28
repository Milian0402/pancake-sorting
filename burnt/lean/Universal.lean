import BlockTurn
import Order
import Join

/-!
A universal two-flips-per-block bound. If a desired block occurs in its
correct orientation, use the last such target position. It either ends
the target or forms a contact with a turned successor. Otherwise all
blocks are turned. A target inversion supplies a contact, and with no
inversion only the individual orientations need correction.
-/

namespace BurntLimit

private theorem complementary {xs ys : List (List Int)}
    (perm : (xs.map blockKey).Perm (ys.map blockKey))
    (none : ¬∃ a ∈ ys, a ∈ xs) :
    (xs.map flip).Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have := List.map_eq_nil_iff.mp perm.symm.eq_nil
    simp [this]
  | cons x xs ih =>
    rw [List.map_cons] at perm
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_cons_self ..))
    have equal : y = flip x := (blockKey_eq.mp eq).resolve_left (by
      intro same
      exact none ⟨y, hy, by simp [same]⟩)
    obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hy
    rw [List.map_append, List.map_cons, eq] at perm
    have tails := (perm.trans List.perm_middle).cons_inv
    rw [← List.map_append] at tails
    have rest := ih tails (by
      rintro ⟨a, ha, in_x⟩
      exact none ⟨a, by simp at ha ⊢; grind, List.mem_cons_of_mem _ in_x⟩)
    rw [List.map_cons, ← equal]
    exact (rest.cons y).trans List.perm_middle.symm

private theorem split_two {xs u v : List (List Int)} {a b : List Int}
    (perm : (xs.map blockKey).Perm ((u ++ [a,b] ++ v).map blockKey))
    (ha : a ∈ xs) (hb : b ∉ xs) :
    ∃ p q r : List (List Int),
      xs = p ++ [a] ++ q ++ [flip b] ++ r ∨
      xs = p ++ [flip b] ++ q ++ [a] ++ r := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ha
  have rest : ((l ++ r).map blockKey).Perm ((u ++ b :: v).map blockKey) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      List.map_append, List.map_cons] at perm ⊢
    exact (List.perm_middle.symm.trans (perm.trans List.perm_middle)).cons_inv
  obtain ⟨y, hy, eq⟩ := List.mem_map.mp (rest.mem_iff.mpr
    (List.mem_map_of_mem (by simp : b ∈ u ++ b :: v)))
  have yb : y = flip b := (blockKey_eq.mp eq).resolve_left (by
    intro same
    apply hb
    subst y
    simp at hy ⊢
    grind)
  subst y
  rcases List.mem_append.mp hy with first | last
  · obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp first
    exact ⟨p, q, r, .inr (by simp)⟩
  · obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp last
    exact ⟨l, p, q, .inl (by simp)⟩

private theorem drop_last {xs : List (List Int)}
    (l r ys : List (List Int)) (a : List Int) (decomp : xs = l ++ a :: r)
    (perm : (xs.map blockKey).Perm ((ys ++ [a]).map blockKey)) :
    ((r.reverse.map flip ++ l).map blockKey).Perm (ys.map blockKey) := by
  subst xs
  simp only [List.map_append, List.map_cons, List.map_nil] at perm
  have tails := (List.perm_middle.symm.trans (perm.trans List.perm_append_comm)).cons_inv
  rw [List.map_append, List.map_map, show blockKey ∘ flip = blockKey from funext blockKey_flip]
  exact ((((List.reverse_perm r).map blockKey).append_right _).trans
    List.perm_append_comm).trans tails

private theorem turn_linear (ys : List (List Int)) (tail : List Int) :
    ∃ m, Path ((ys.map flip).flatten ++ tail) (tail ++ ys.flatten) m ∧
      m ≤ 2 * ys.length := by
  induction ys generalizing tail with
  | nil => exact ⟨0, by simp; exact .done _, by simp⟩
  | cons y ys ih =>
    -- Turn the whole stack and then everything except the last piece.
    let rest := (ys.map flip).flatten ++ tail
    have once (p s : List Int) : ∃ k, Path (p ++ s) (flip p ++ s) k ∧ k ≤ 1 := by
      by_cases h : p = []
      · subst p
        exact ⟨0, .done _, by decide⟩
      · exact ⟨1, .step p s h (.done _), by decide⟩
    obtain ⟨k, a, ka⟩ := once (flip y ++ rest) []
    obtain ⟨l, b, lb⟩ := once (flip rest) y
    rw [List.append_nil, List.append_nil, flip_append, flip_flip] at a
    rw [flip_flip] at b
    obtain ⟨m, p, hm⟩ := ih (tail ++ y)
    have path := a.trans b
    unfold rest at path
    simp only [List.append_assoc] at path
    refine ⟨k + l + m, ?_, ?_⟩
    · simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      exact path.trans (by simpa only [List.append_assoc] using p)
    · rw [List.length_cons]; omega

private theorem turn_all (ys : List (List Int)) :
    ∃ m, Path (ys.map flip).flatten ys.flatten m ∧ m ≤ 2 * ys.length := by
  by_cases large : 21 ≤ ys.length
  · obtain ⟨m, p, hm⟩ := turn_blocks ys
    exact ⟨m, p, by omega⟩
  · simpa only [List.append_nil, List.nil_append] using turn_linear ys []

/-- No bound on piece lengths or assumption about distinct pieces. -/
theorem two_per_block {xs ys : List (List Int)}
    (perm : (xs.map blockKey).Perm (ys.map blockKey)) :
    ∃ m, Path xs.flatten ys.flatten m ∧ m ≤ 2 * ys.length := by
  induction hn : ys.length using Nat.strongRecOn generalizing xs ys with
  | ind n ih =>
    have join {a b : List Int} {u v : List (List Int)} (target : ys = u ++ [a,b] ++ v)
        (reduced : Reduced xs a b u v) :
        ∃ m, Path xs.flatten ys.flatten m ∧ m ≤ 2 * n := by
      obtain ⟨zs, k, path, bound, pp⟩ := reduced
      subst ys
      have count : (u ++ [a ++ b] ++ v).length + 1 = n := by
        simp at hn ⊢
        omega
      obtain ⟨m, q, hm⟩ := ih _ (Nat.lt_of_succ_le (Nat.le_of_eq count)) pp rfl
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.append_assoc] at q ⊢
      exact ⟨k + m, path.trans q, by omega⟩
    by_cases seen : ∃ a ∈ ys, a ∈ xs
    · rcases boundary_or_last xs ys seen with ⟨a,u,rfl,ha⟩ | ⟨a,b,u,v,eq,ha,hb⟩
      · obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp ha
        have rest := drop_last l r u a eq perm
        have count : u.length + 1 = n := by simpa using hn
        obtain ⟨m, q, hm⟩ := ih _ (Nat.lt_of_succ_le (Nat.le_of_eq count)) rest rfl
        obtain ⟨k, p, hk⟩ := place_positive l.flatten r.flatten a
        rw [List.flatten_append, ← flip_flatten] at q
        rw [eq, List.flatten_append, List.flatten_cons, ← List.append_assoc,
          List.flatten_append, List.flatten_singleton]
        exact ⟨k + m, p.trans (q.append _), by omega⟩
      · rw [eq] at perm
        obtain ⟨p,q,r,order⟩ := split_two perm ha hb
        exact join eq (join_outputs p q r order perm)
    · rcases inversion_or_equal _ _ (complementary perm seen) with
        eq | ⟨a,b,p,q,r,u,v,order,eq⟩
      · have rev : ys.map flip = xs := by
          rw [← eq, List.map_map, show flip ∘ flip = id from funext flip_flip, List.map_id]
        rw [← hn]
        simpa only [rev] using turn_all ys
      · have order' := congrArg (List.map flip) order
        simp only [List.map_append, List.map_cons, List.map_nil, List.map_map,
          show flip ∘ flip = id from funext flip_flip, List.map_id] at order'
        rw [eq] at perm
        exact join eq (join_ordered (p.map flip) (q.map flip) (r.map flip) order' perm)

theorem sufficient_two : Sufficient (fun n => 2 * n) := by
  intro n xs perm
  have labels : (sorted n).map Int.natAbs = List.range' 1 n := by
    simp [sorted, List.map_map, Function.comp_def]
  rw [← labels] at perm
  have keys := perm.map (fun i => blockKey [Int.ofNat i])
  rw [← singletonKeys, ← singletonKeys] at keys
  obtain ⟨m, p, bound⟩ := two_per_block keys
  rw [flat_singletons, flat_singletons] at p
  exact ⟨m, by simpa [sorted] using bound, p⟩

theorem diameter_two (n : Nat) : diameter n ≤ 2 * n :=
  (diameter_spec n).2 _ (sufficient_two n)

/-- Having at most three blocks per four letters suffices for the
matching upper coefficient on this class of inputs. -/
theorem contracted_bound {xs ys : List (List Int)} {n : Nat}
    (perm : (xs.map blockKey).Perm (ys.map blockKey))
    (short : 4 * ys.length ≤ 3 * n) :
    ∃ m, Path xs.flatten ys.flatten m ∧ 2 * m ≤ 3 * n := by
  obtain ⟨m, p, bound⟩ := two_per_block perm
  exact ⟨m, p, by omega⟩

end BurntLimit
