import rate.Realization

/-!
Select a free vertex whenever possible. With no free vertex, take
one of maximum rank. Every incoming dependency of that vertex then
has source rank no larger than the rank of the chosen vertex.
-/
namespace BurntLimit.Rate.ComponentOrder
open scoped Classical

inductive Ranked (g : Trimming.Graph) (rank : Nat → Nat) : List Nat → Prop
  | nil : Ranked g rank []
  | next {x : Nat} {xs : List Nat}
      (ready : Free g (x::xs) x ∨
        ((¬ ∃ z ∈ x::xs, Free g (x::xs) z) ∧
          ∃ y ∈ x::xs, ∃ a, g y = some a ∧ a.dst = x ∧ rank y ≤ rank x))
      (rest : Ranked g rank xs) : Ranked g rank (x::xs)

variable {g : Trimming.Graph} {rank : Nat → Nat} {vs : List Nat}

theorem Ranked.greedy (p : Ranked g rank vs) : Greedy g vs := by
  induction p with
  | nil => exact .nil
  | next ready _ ih =>
    exact .next (fun any => ready.resolve_right (fun h => h.1 any)) ih

theorem Ranked.suffix (p : Ranked g rank vs) (k : Nat) : Ranked g rank (vs.drop k) := by
  induction p generalizing k with
  | nil => simp;exact .nil
  | next ready rest ih =>
    cases k with
    | zero => exact .next ready rest
    | succ k => exact ih k

theorem Ranked.drop (p : Ranked g rank vs) (k : Nat) : Ranked g rank (vs.drop k) :=
  p.suffix k

/-- Restricting the graph to the observed component does not affect the
certificate when each vertex there retains its outgoing arc. -/
theorem Ranked.transfer {f : Trimming.Graph} (p : Ranked f rank vs)
    (eq : ∀ i ∈ vs, f i = g i) : Ranked g rank vs := by
  induction p with
  | nil => exact .nil
  | @next x xs ready _ ih =>
    have same (z) : Free f (x::xs) z ↔ Free g (x::xs) z :=
      ⟨fun h y m a e => h _ m _ ((eq y m).trans e),
        fun h y m a e => h _ m _ ((eq y m).symm.trans e)⟩
    refine .next ?_ (ih (fun _ m => eq _ (.tail _ m)))
    rcases ready with free|⟨blocked,y,my,a,hit,dst,le⟩
    · exact .inl ((same _).mp free)
    refine .inr ⟨?_,y,my,a,(eq _ my).symm.trans hit,dst,le⟩
    rintro ⟨z,mz,free⟩
    exact blocked ⟨z,mz,(same _).mpr free⟩

private theorem next_available (g : Trimming.Graph) (rank : Nat → Nat)
    (vs : List Nat) (ne : vs ≠ []) :
    ∃ x ∈ vs, Free g vs x ∨ ((¬ ∃ z ∈ vs, Free g vs z) ∧
      ∃ y ∈ vs, ∃ a, g y = some a ∧ a.dst = x ∧ rank y ≤ rank x) := by
  by_cases can : ∃ z ∈ vs, Free g vs z
  · obtain ⟨z,m,ok⟩ := can
    exact ⟨z,m,.inl ok⟩
  have someRank : vs.map rank ≠ [] := by simpa using ne
  obtain ⟨x,mx,big⟩ := List.mem_map.mp (List.max_mem someRank)
  refine ⟨x,mx,.inr ⟨can,?_⟩⟩
  apply Classical.byContradiction
  intro none
  apply can
  refine ⟨x,mx,?_⟩
  intro y my a hit dst
  apply none
  refine ⟨y,my,a,hit,dst,?_⟩
  rw [big]
  exact List.le_max_of_mem (List.mem_map_of_mem my)

theorem ranked (g : Trimming.Graph) (rank : Nat → Nat) (vs : List Nat) :
    ∃ ys, ys.Perm vs ∧ Ranked g rank ys := by
  induction len : vs.length using Nat.strongRecOn generalizing vs with
  | ind k ih =>
    by_cases empty : vs = []
    · subst vs
      exact ⟨[],.nil,.nil⟩
    obtain ⟨x,mx,ready⟩ := next_available g rank vs empty
    have lt : (vs.erase x).length < k := by
      rw [List.length_erase_of_mem mx,← len]
      have := List.length_pos_iff.mpr empty
      omega
    obtain ⟨xs,perm,rest⟩ := ih _ lt _ rfl
    have eq := (List.Perm.cons x perm).trans (List.perm_cons_erase mx).symm
    refine ⟨x::xs,eq,.next ?_ rest⟩
    have pass {z : Nat} (free : Free g vs z) : Free g (x::xs) z :=
      fun y m => free y (eq.subset m)
    rcases ready with free|⟨blocked,y,my,a,hit,dst,le⟩
    · exact .inl (pass free)
    refine .inr ⟨?_,y,eq.symm.subset my,a,hit,dst,le⟩
    rintro ⟨z,mz,free⟩
    exact blocked ⟨z,eq.subset mz,fun y m => free y (eq.symm.subset m)⟩

end BurntLimit.Rate.ComponentOrder
