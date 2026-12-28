import Tiles

/-!
Select distinct tile-end orbits at all boundaries, or find a cycle of
distinct boundary edges whose two lists of orbit names agree up to order.
Loops and parallel edges are allowed. The proof uses a walk with no
repeated vertex and strips a leaf whenever there is one.
-/
namespace BurntLimit.Tiles.Branches

open scoped Classical

abbrev Color := Port → Nat

@[simp] theorem turn_turn (x : Port) : revPort (revPort x) = x := by simp [revPort]

theorem sides {x y : Port} (e : x.1 = y.1) : x = y ∨ x = revPort y := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  change i = j at e
  subst j
  cases a <;> cases b <;> simp [revPort]

variable {c : Color} {is : List Nat} {xs : List Port} {v : Nat}

/-- Orient the edges on the cycle. Their initial colors are distinct
and are exactly the terminal colors, in a different order. -/
structure Cycle (c : Color) (is : List Nat) (xs : List Port) : Prop where
  ne : xs ≠ []
  used : ∀ x ∈ xs, x.1 ∈ is
  edges : (xs.map Prod.fst).Nodup
  colors : (xs.map c).Nodup
  same : (xs.map (c ∘ revPort)).Perm (xs.map c)

private inductive Walk (c : Color) : Nat → List Port → Prop
  | start (x : Port) : Walk c (c (revPort x)) [x]
  | push (x : Port) {ys} : Walk c (c x) ys → Walk c (c (revPort x)) (x::ys)

/-- Stop at the first return to an earlier vertex. -/
private theorem Walk.cut (p : Walk c v xs) {b : Nat} (h : b ∈ xs.map c) :
    ∃ ys : List Port, ys ≠ [] ∧ ys.Sublist xs ∧
      (b :: ys.map (c ∘ revPort)).Perm (v :: ys.map c) := by
  induction p with
  | start x =>
    simp at h
    subst b
    exact ⟨[x],by simp,.refl _,.swap _ _ _⟩
  | @push x xs p ih =>
    rw [List.map_cons,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨[x],by simp,List.Sublist.cons_cons _ (List.nil_sublist _),.swap _ _ _⟩
    obtain ⟨ys,_,s,e⟩ := ih h
    exact ⟨x::ys,by simp,.cons_cons _ s,(List.Perm.swap _ _ _).trans (.cons _ e)⟩

private theorem Walk.start_or_in (p : Walk c v xs) {z : Port} (h : z ∈ xs) :
    c (revPort z) = v ∨ c (revPort z) ∈ xs.map c := by
  induction p with
  | start x => simp at h; simp [h]
  | push x _ ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact .inl rfl
    exact .inr (List.mem_cons.mpr (ih m))

private theorem Walk.next (p : Walk c v xs)
    (fresh : v ∉ xs.map c) (used : ∀ x ∈ xs, x.1 ∈ is)
    (many : ∀ x : Port, x.1 ∈ is → ∃ y : Port, y.1 ∈ is ∧ c y = c x ∧ y ≠ x) :
    ∃ y : Port, y.1 ∈ is ∧ c y = v ∧ y.1 ∉ xs.map Prod.fst := by
  obtain ⟨x,front,top⟩ : ∃ x ∈ xs, c (revPort x) = v ∧
      ∀ z ∈ xs, c (revPort z) = v → z = x := by
    cases p with
    | start x => exact ⟨x,by simp,rfl,by simp⟩
    | @push x ys q =>
      refine ⟨x,.head _,rfl,?_⟩
      intro z m e
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      have : c (revPort z) ∈ (x::ys).map c := List.mem_cons.mpr (q.start_or_in m)
      rw [e] at this
      exact (fresh this).elim
  obtain ⟨y,mem,col,ne⟩ := many (revPort x) (used x front)
  rw [top.1] at col
  refine ⟨y,mem,col,?_⟩
  intro m
  obtain ⟨z,m,eq⟩ := List.mem_map.mp m
  rcases sides eq.symm with rfl|h
  · exact fresh (List.mem_map.mpr ⟨_,m,col⟩)
  · rw [h] at col
    exact ne (h.trans (congrArg revPort (top.2 z m col)))

theorem length_le {a b : List Nat} (d : a.Nodup) (s : a ⊆ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons i a ih =>
    rw [List.nodup_cons] at d
    have m := s (List.mem_cons_self ..)
    have h := ih (b := b.erase i) d.2 (by
      intro j hj
      have ne : j ≠ i := fun e => d.1 (e ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (s (.tail _ hj)))
    rw [List.length_erase_of_mem m] at h
    have := List.length_pos_of_mem m
    simp; omega

private theorem seek {v : Nat} {xs : List Port}
    (many : ∀ x : Port, x.1 ∈ is → ∃ y : Port, y.1 ∈ is ∧ c y = c x ∧ y ≠ x)
    (fuel : Nat) (p : Walk c v xs) (used : ∀ x ∈ xs, x.1 ∈ is)
    (edges : (xs.map Prod.fst).Nodup) (colors : (xs.map c).Nodup)
    (large : is.length < fuel + xs.length) : ∃ ys, Cycle c is ys := by
  by_cases old : v ∈ xs.map c
  · obtain ⟨ys,s_ne,s,h⟩ := p.cut old
    refine ⟨ys,?_,fun y m => used y (s.mem m),(s.map _).nodup edges,
      (s.map _).nodup colors,h.cons_inv⟩
    exact s_ne
  obtain ⟨y,m,col,new⟩ := p.next old used many
  cases fuel with
  | zero =>
    have sub : xs.map Prod.fst ⊆ is := by
      intro j hj
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
      exact used z hz
    have := length_le edges sub
    simp at this
    omega
  | succ k =>
    rw [← col] at p
    apply seek many k (Walk.push y p)
    · intro z hz; rcases List.mem_cons.mp hz with rfl|a; exact m; exact used z a
    · exact List.nodup_cons.mpr ⟨new,edges⟩
    · exact List.nodup_cons.mpr ⟨by rw [col]; exact old,colors⟩
    · simp; omega

/-- Either assign one end to each edge, using each color at most once,
or exhibit a cycle on which to insert new tiles. -/
theorem assign (c : Color) (is : List Nat) :
    (∃ f : Nat → Port, ∀ i ∈ is, ∃ b, f (c (i,b)) = (i,b)) ∨
    ∃ ys, Cycle c is ys := by
  induction hn : is.length using Nat.strongRecOn generalizing is with
  | ind n ih =>
    by_cases leaf : ∃ x : Port, x.1 ∈ is ∧ ∀ y : Port, y.1 ∈ is → c y = c x → y = x
    · obtain ⟨x,m,unique⟩ := leaf
      have drop : (is.erase x.1).length < n := by
        have := List.length_pos_of_mem m
        rw [List.length_erase_of_mem m]; omega
      rcases ih _ drop _ rfl with ⟨f,ok⟩|⟨ys,p⟩
      · left
        refine ⟨fun i => if i = c x then x else f i,?_⟩
        intro i hi
        by_cases e : i = x.1
        · subst i
          exact ⟨x.2,by simp⟩
        obtain ⟨b,hb⟩ := ok i ((List.mem_erase_of_ne e).mpr hi)
        have ne : c (i,b) ≠ c x := fun q => e (congrArg Prod.fst (unique (i,b) hi q))
        exact ⟨b,by simp [ne,hb]⟩
      · exact .inr ⟨ys,p.ne,fun y h => List.mem_of_mem_erase (p.used y h),
          p.edges,p.colors,p.same⟩
    have many : ∀ x : Port, x.1 ∈ is → ∃ y : Port, y.1 ∈ is ∧ c y = c x ∧ y ≠ x := by
      intro x m
      apply Classical.byContradiction
      intro no
      exact leaf ⟨x,m,fun y hy q => Classical.byContradiction fun neq => no ⟨y,hy,q,neq⟩⟩
    cases is with
    | nil => exact .inl ⟨fun _ => (0,true),by simp⟩
    | cons i js =>
      right
      exact seek many n (.start (i,false)) (by simp) (by simp) (by simp) (by simp at hn ⊢; omega)

end BurntLimit.Tiles.Branches
