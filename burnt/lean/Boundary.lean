import Arcs

/-! Boundary names and the simultaneous marking of disjoint orbit arcs. -/
namespace BurntLimit.Tiles.Orbit
open Branches
open scoped Classical

variable {g : Board} {k : Nat} {xs : List Port} {σ : Nat → Nat}

theorem mem_ports (p : Port) : p ∈ ports k ↔ p.1 < k := by
  induction k with
  | zero => simp [ports]
  | succ k ih =>
    rw [ports,List.mem_cons,List.mem_cons,ih]
    rcases p with ⟨i,b⟩
    cases b <;> simp <;> omega

theorem ports_length (k : Nat) : (ports k).length = 2*k := by
  induction k <;> simp_all [ports] <;> omega

theorem inject_names {α β : Type} {ps : List α} {f : α → β}
    (nd : (ps.map f).Nodup) {p q : α} (hp : p ∈ ps) (hq : q ∈ ps)
    (e : f p = f q) : p = q := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hp with rfl|hp' <;> rcases List.mem_cons.mp hq with rfl|hq'
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨_,hq',e.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨_,hp',e⟩)).elim
    · exact ih nd.2 hp' hq'

private theorem two {ts : List Tile} (ht : ts ≠ []) :
    [first ts,last ts].Sublist (ends ts) := by
  cases ts with
  | nil => contradiction
  | cons x ts =>
    refine List.Sublist.cons_cons x.1 (List.singleton_sublist.mpr ?_)
    cases ts with
    | nil => simp [last]
    | cons y ys =>
      right
      have hh := List.getLast?_cons (a := y) (l := ys)
      obtain ⟨pre,hpre⟩ := List.getLast?_eq_some_iff.mp hh
      change last (x :: y :: ys) ∈ ends (y :: ys)
      unfold last
      rw [List.getLast?_cons,hh,hpre]
      simp [ends]

theorem boundary (h : Good g k) :
    ((ports k).map (tip g)).Sublist (ends (join g k)) := by
  have aux (i : Nat) (hi : i ≤ k) :
      (first (g i) :: (ports i).map (tip g)).Sublist (ends (join g i)) := by
    induction i with
    | zero =>
      exact (List.sublist_append_left [first (g 0)] [last (g 0)]).trans (two (h.full _ hi))
    | succ i ih =>
      rw [join,ends,List.flatMap_append]
      exact (two (h.full _ hi)).append (ih (by omega))
  exact (List.Sublist.cons _ (.refl _)).trans (aux k (by omega))

structure Marks (g : Board) (k : Nat) (o σ : Nat → Nat) (m : Nat → Bool) : Prop where
  diff : ∀ x ∈ ends (join g k), m x ≠ m (σ x) →
    ∃ p ∈ ports k, tip g p = x ∧ m x = m (σ (tip g (revPort p))) ∧ m (σ x) = m (tip g (revPort p))
  fresh : ∃ p ∈ ports k, m (tip g p) = true
  keep : ∀ p ∈ ports k, ∃ q ∈ ports k, m (tip g q) = false ∧ o (tip g q) = o (tip g p)

private structure Segment (g : Board) (xs : List Port) (o σ : Nat → Nat)
    (i : Nat) (f : Nat → Bool) : Prop where
  start : ∀ p ∈ xs, o (tip g p) = i → f (tip g p) = true ∧ f (σ (tip g p)) = false
  stop : ∀ p ∈ xs, o (tip g (revPort p)) = i →
    f (tip g (revPort p)) = false ∧ f (σ (tip g (revPort p))) = true
  change : ∀ x ∈ ends (join g k), f x ≠ f (σ x) →
    ∃ p ∈ xs, tip g p = x ∨ tip g (revPort p) = x
  active : ∀ x, f x = true → ∃ p ∈ xs, o (tip g (revPort p)) = i

private theorem segment (h : Good g k) (v : ((ends (join g k)).map σ).Perm (ends (join g k)))
    (c : Cycle (orbit (ends (join g k)) σ ∘ tip g) (List.range k) xs) (i : Nat) :
    ∃ f, Segment (k := k) g xs (orbit (ends (join g k)) σ) σ i f := by
  let o := orbit (ends (join g k)) σ
  let color := o ∘ tip g
  by_cases used : i ∈ xs.map color
  · have also := c.same.mem_iff.mpr used
    obtain ⟨p,hp,ep⟩ := List.mem_map.mp used
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp also
    have mem {p} (a : p ∈ xs) : p ∈ ports k := (mem_ports _).mpr (List.mem_range.mp (c.used p a))
    have opp {p} (a : p ∈ xs) : revPort p ∈ ports k :=
      (mem_ports _).mpr (List.mem_range.mp (c.used p a))
    have ne : tip g p ≠ tip g (revPort q) := by
      intro e
      have sidesEq := inject_names ((boundary h).nodup h.unique) (mem hp) (opp hq) e
      have he := congrArg Prod.fst sidesEq
      have same := inject_names c.edges hp hq he
      subst q
      have hz := congrArg Prod.snd sidesEq
      simp [revPort] at hz
    have inside {p} (a : p ∈ ports k) : tip g p ∈ ends (join g k) :=
      (boundary h).subset (List.mem_map.mpr ⟨p,a,rfl⟩)
    obtain ⟨m,ma,mb,sa,sb,rest⟩ := arc h.unique v (inside (mem hp)) (inside (opp hq)) ne
      (ep.trans eq.symm)
    refine ⟨m,?_,?_,?_,fun _ _ => ⟨q,hq,eq⟩⟩
    · intro r hr er
      have := inject_names c.colors hr hp (er.trans ep.symm)
      subst r
      exact ⟨ma,sa⟩
    · intro r hr er
      have := inject_names (c.same.nodup_iff.mpr c.colors) hr hq (er.trans eq.symm)
      subst r
      exact ⟨mb,sb⟩
    · intro x hx changed
      by_cases a : x = tip g p
      · exact ⟨p,hp,.inl a.symm⟩
      by_cases b : x = tip g (revPort q)
      · exact ⟨q,hq,.inr b.symm⟩
      exact (changed (rest x hx a b).symm).elim
  · refine ⟨fun _ => false,?_,?_,by simp,by simp⟩
    · exact fun p hp e => (used (List.mem_map.mpr ⟨p,hp,e⟩)).elim
    · exact fun p hp e => (used (c.same.mem_iff.mp (List.mem_map.mpr ⟨p,hp,e⟩))).elim

/-- Simultaneous marking leaves a representative for every old boundary
color. Each changed end trades its mark with the opposite end at its seam. -/
theorem mark_cycle (h : Good g k) (v : ((ends (join g k)).map σ).Perm (ends (join g k)))
    (c : Cycle (orbit (ends (join g k)) σ ∘ tip g) (List.range k) xs) :
    ∃ m, Marks g k (orbit (ends (join g k)) σ) σ m := by
  let o := orbit (ends (join g k)) σ
  obtain ⟨f,s⟩ := Classical.axiomOfChoice (segment h v c)
  let m := fun x => f (o x) x
  have pm {p} (a : p ∈ xs) : p ∈ ports k := (mem_ports _).mpr (List.mem_range.mp (c.used p a))
  have qm {p} (a : p ∈ xs) : revPort p ∈ ports k :=
    (mem_ports _).mpr (List.mem_range.mp (c.used p a))
  have eq {p} (a : p ∈ ports k) : o (σ (tip g p)) = o (tip g p) :=
    orbit_fixed _ _ _ ((boundary h).subset (List.mem_map.mpr ⟨_,a,rfl⟩))
  have front {p} (a : p ∈ xs) : m (tip g p) = true ∧ m (σ (tip g p)) = false := by
    unfold m
    rw [eq (pm a)]
    exact (s _).start p a rfl
  have back {p} (a : p ∈ xs) :
      m (tip g (revPort p)) = false ∧ m (σ (tip g (revPort p))) = true := by
    unfold m
    rw [eq (qm a)]
    exact (s _).stop p a rfl
  refine ⟨m,?_,?_,?_⟩
  · intro x hx d
    unfold m at d
    rw [show o (σ x) = o x from orbit_fixed _ _ _ hx] at d
    obtain ⟨p,hp,e|e⟩ := (s _).change x hx d
    · subst x
      exact ⟨p,pm hp,rfl,(front hp).1.trans (back hp).2.symm,(front hp).2.trans (back hp).1.symm⟩
    · subst x
      refine ⟨revPort p,qm hp,rfl,?_⟩
      rw [turn_turn]
      exact ⟨(back hp).1.trans (front hp).2.symm,(back hp).2.trans (front hp).1.symm⟩
  · obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ c.ne
    exact ⟨p,pm hp,(front hp).1⟩
  · intro p hp
    cases t : m (tip g p) with
    | false => exact ⟨p,hp,t,rfl⟩
    | true =>
      obtain ⟨q,hq,e⟩ := (s (o (tip g p))).active _ t
      exact ⟨revPort q,qm hq,(back hq).1,e⟩

end BurntLimit.Tiles.Orbit
