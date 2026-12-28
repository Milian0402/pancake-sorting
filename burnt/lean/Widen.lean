import TileEnds

/-!
One tile per gap and simultaneous insertion at marked ends. An old end
x keeps name 3x, while its optional inserted tile uses 3x+1 and 3x+2.
No injection over the unused part of the board is needed.
-/
namespace BurntLimit.Tiles.Orbit

def seed : Board := fun i => [(2*i,2*i+1)]

private theorem seed_lt (k x : Nat) (hx : x ∈ ends (join seed k)) :
    x < 2*(k+1) := by
  induction k with
  | zero => simp [join,seed,ends] at hx; omega
  | succ k ih =>
    rw [join,ends,List.flatMap_append,List.mem_append] at hx
    rcases hx with h|h
    · simp [seed] at h; omega
    · have := ih h
      omega

theorem seed_good (k : Nat) : Good seed k := by
  refine ⟨fun _ _ => by simp [seed],?_⟩
  induction k with
  | zero => simp [join,seed,ends]
  | succ k ih =>
    rw [join,ends,List.flatMap_append]
    refine List.nodup_append.mpr ⟨by simp [seed],ih,?_⟩
    intro x hx y hy
    have := seed_lt k y hy
    simp [seed] at hx
    omega

theorem seed_length (k : Nat) : (join seed k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [join,List.length_append,ih]
    simp [seed,Nat.add_comm]

theorem join_grow (g : Board) (k : Nat) (m : Nat → Bool) :
    join (grow g m) k = (join g k).flatMap (insert m) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [join,ih,join,List.flatMap_append]; rfl

private theorem insert_bounds (m : Nat → Bool) (x : Tile) :
    1 ≤ (insert m x).length ∧ (insert m x).length ≤ 3 := by
  unfold insert
  split <;> split <;> simp

private theorem widen_bounds (m : Nat → Bool) (ts : List Tile) :
    ts.length ≤ (ts.flatMap (insert m)).length ∧
    (ts.flatMap (insert m)).length ≤ 3*ts.length := by
  induction ts with
  | nil => simp
  | cons x ts ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := insert_bounds m x
    omega

theorem grow_length (g : Board) (k : Nat) (m : Nat → Bool) :
    (join (grow g m) k).length ≤ 3*(join g k).length := by
  rw [join_grow]
  exact (widen_bounds _ _).2

private theorem parent_one (m : Nat → Bool) (x : Tile) (y : Nat)
    (hy : y ∈ ends (insert m x)) : y/3 ∈ ends [x] := by
  rcases x with ⟨a,b⟩
  simp [ends]
  cases ha : m a <;> cases hb : m b <;> simp [ends,insert,ha,hb] at hy <;> omega

private theorem parent_mem (m : Nat → Bool) (ts : List Tile) (y : Nat)
    (hy : y ∈ ends (ts.flatMap (insert m))) : y/3 ∈ ends ts := by
  induction ts with
  | nil => contradiction
  | cons x ts ih =>
    rw [List.flatMap_cons,ends,List.flatMap_append,List.mem_append] at hy
    rw [ends,List.flatMap_cons,List.mem_append]
    rcases hy with h|h
    · exact .inl (by simpa [ends] using parent_one m x y h)
    · exact .inr (ih h)

private theorem distinct (m : Nat → Bool) (ts : List Tile) (nd : (ends ts).Nodup) :
    (ends (ts.flatMap (insert m))).Nodup := by
  induction ts with
  | nil => exact .nil
  | cons x ts ih =>
    rw [ends,List.flatMap_cons,List.nodup_append] at nd
    rw [List.flatMap_cons,ends,List.flatMap_append,List.nodup_append]
    refine ⟨?_,ih nd.2.1,?_⟩
    · rcases x with ⟨a,b⟩
      have neq : a ≠ b := by simpa using nd.1
      cases ha : m a <;> cases hb : m b <;> simp [insert,ha,hb] <;> omega
    · intro u hu v hv e
      subst v
      exact nd.2.2 _ (by simpa [ends] using parent_one m x u hu)
        _ (parent_mem m ts u hv) rfl

theorem grow_good {g : Board} {k : Nat} (h : Good g k) (m : Nat → Bool) :
    Good (grow g m) k := by
  constructor
  · intro i hi
    have e := (widen_bounds m (g i)).1
    have n := List.length_pos_iff.mpr (h.full i hi)
    exact List.length_pos_iff.mp (Nat.lt_of_lt_of_le n e)
  · rw [join_grow]
    exact distinct m _ h.unique

private theorem old (o : Nat → Nat) (x : Nat) : next o (3*x) = o x + 1 := by
  unfold next
  rw [if_pos (by omega),show 3*x/3=x by omega]

private theorem fresh (o : Nat → Nat) (x : Nat) : next o (3*x+1) = 0 := by
  unfold next
  exact if_neg (by omega)

private theorem front (o : Nat → Nat) (m : Nat → Bool) (ts : List Tile) (ne : ts ≠ []) :
    next o (first (ts.flatMap (insert m))) =
      if m (first ts) then 0 else o (first ts) + 1 := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    rcases t with ⟨a,b⟩
    cases hm : m a <;> simp [first,insert,hm,old,fresh]

private theorem back (o : Nat → Nat) (m : Nat → Bool) (ts : List Tile) (ne : ts ≠ []) :
    next o (last (ts.flatMap (insert m))) =
      if m (last ts) then 0 else o (last ts) + 1 := by
  obtain ⟨ys,e⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
  generalize ts.getLast ne = t at e
  rw [e]
  rcases t with ⟨a,b⟩
  cases hm : m b <;> simp [last,insert,hm,old,fresh]

theorem grow_tip {g : Board} {k : Nat} (h : Good g k) (o : Nat → Nat) (m : Nat → Bool)
    {p : Port} (hp : p.1 < k) : next o (tip (grow g m) p) =
      if m (tip g p) then 0 else o (tip g p)+1 := by
  unfold tip
  split
  · exact front o m _ (h.full _ (Nat.le_of_lt hp))
  · exact back o m _ (h.full _ hp)

end BurntLimit.Tiles.Orbit
