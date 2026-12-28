import rate.Freezing

/-!
Directed partial matchings and their consecutive marked intervals.
For two paths ending at their next mark, a shared departure vertex forces
all departure vertices to agree as sets. The same holds for two circuits.
This permits selecting a disjoint list that still covers every forbidden
connection, without first choosing a starting vertex for every circuit.
-/
namespace BurntLimit.Rate.Freezing

structure Track where
  step : Nat → Nat → Prop
  forward : ∀ {i j k}, step i j → step i k → j = k
  backward : ∀ {i j k}, step i k → step j k → i = j

namespace Track
variable {M : Track} {i j k x y : Nat} {xs ys : List Nat} {stop : Nat → Prop}

/-- Only the departure items are recorded. The walk cannot pass a stop
in its interior. For circuits the stopping predicate is always false. -/
inductive Walk (M : Track) (stop : Nat → Prop) : Nat → List Nat → Nat → Prop
  | halt (x : Nat) : Walk M stop x [] x
  | next {x y z : Nat} {xs : List Nat} (e : M.step x y) (rest : Walk M stop y xs z)
      (interior : xs ≠ [] → ¬ stop y) : Walk M stop x (x::xs) z

theorem Walk.first (w : M.Walk stop i xs j) (ne : xs ≠ []) : i ∈ xs := by
  cases w with
  | halt => contradiction
  | next => exact .head _

theorem Walk.has_next (w : M.Walk stop i xs j) (m : x ∈ xs) :
    ∃ y, M.step x y ∧ (y ∈ xs ∨ y = j) := by
  induction w with
  | halt => contradiction
  | @next a b c l e rest _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨_,e,?_⟩
      by_cases empty : l = []
      · subst l; cases rest; exact .inr rfl
      · exact .inl (.tail _ (rest.first empty))
    · obtain ⟨y,h,tail⟩ := ih m
      exact ⟨y,h,tail.imp_left (fun u => .tail _ u)⟩

theorem Walk.has_prev (w : M.Walk stop i xs j) (m : x ∈ xs ∨ x = j) :
    (x = i) ∨ ∃ y ∈ xs, M.step y x := by
  induction w with
  | halt => exact .inl (m.resolve_left (by simp))
  | @next a b c l e rest _ ih =>
    rw [List.mem_cons,or_assoc] at m
    rcases m with rfl|m
    · exact .inl rfl
    rcases ih m with rfl|⟨y,hit,t⟩
    · exact .inr ⟨_,.head _,e⟩
    · exact .inr ⟨_,.tail _ hit,t⟩

theorem Walk.last_prev (w : M.Walk stop i xs j) (ne : xs ≠ []) :
    ∃ y ∈ xs, M.step y j := by
  induction w with
  | halt => contradiction
  | @next a b c l e rest _ ih =>
    by_cases empty : l = []
    · subst l; cases rest; exact ⟨_,.head _,e⟩
    obtain ⟨y,m,d⟩ := ih empty
    exact ⟨y,.tail _ m,d⟩

/-- A circuit closes up. An interval starts and ends at stops. -/
structure Span (M : Track) (stop : Nat → Prop) (i : Nat) (xs : List Nat) (j : Nat) : Prop where
  walk : M.Walk stop i xs j
  ne : xs ≠ []
  ends : i = j ∨ stop i ∧ stop j

theorem Span.propagate (s : M.Span stop i xs j) (e : M.step x y) (openAt : ¬ stop y) :
    x ∈ xs ↔ y ∈ xs := by
  constructor
  · intro mx
    obtain ⟨z,h,t⟩ := s.walk.has_next mx
    rw [M.forward h e] at t
    rcases t with m|rfl
    · exact m
    · rw [← s.ends.resolve_right (fun u => openAt u.2)]
      exact s.walk.first s.ne
  · intro my
    rcases s.walk.has_prev (.inl my) with eq|⟨z,m,h⟩
    · have last := eq.trans (s.ends.resolve_right (fun u => openAt (eq.symm ▸ u.1)))
      obtain ⟨z,m,h⟩ := s.walk.last_prev s.ne
      rw [← last] at h
      rw [M.backward e h]
      exact m
    rw [M.backward e h]
    exact m

theorem Walk.constant {a b : Nat} (w : M.Walk stop i xs j) (s : M.Span stop a ys b)
    (m : k ∈ xs) : i ∈ ys ↔ k ∈ ys := by
  induction w with
  | halt => contradiction
  | @next a b c l e _ valid ih =>
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    · exact (s.propagate e (valid (List.ne_nil_of_mem m))).trans (ih m)

theorem Span.covers {a b : Nat} (s : M.Span stop i xs j) (t : M.Span stop a ys b)
    (m : k ∈ xs) (hit : k ∈ ys) : xs ⊆ ys :=
  fun _ h => (s.walk.constant t h).mp ((s.walk.constant t m).mpr hit)

end Track

/-- Pack one representative per intersecting class of witnesses.
The witnesses themselves need not be enumerable. Each consumes at least
one fresh departure tag from a fixed finite set. -/
theorem pack {α : Type} (P : α → Prop) (f : α → List (Nat × Nat)) (t n : Nat)
    (ok : ∀ a, P a → (f a).Nodup ∧ f a ⊆ tags t n ∧ f a ≠ []) :
    ∃ xs : List α,
      (∀ a ∈ xs, P a) ∧ (xs.flatMap f).Nodup ∧ xs.flatMap f ⊆ tags t n ∧
      ∀ a, P a → ∃ b ∈ xs, ∃ z ∈ f b, z ∈ f a := by
  have length {l u : List (Nat × Nat)} (d : l.Nodup) (s : l ⊆ u) : l.length ≤ u.length := by
    induction l generalizing u with
    | nil => simp
    | cons a l ih =>
      obtain ⟨v,w,rfl⟩ := List.mem_iff_append.mp (s (.head _))
      obtain ⟨out,nd⟩ := List.nodup_cons.mp d
      have le := ih (u := v ++ w) nd (by
        intro b hb
        rcases List.mem_append.mp (s (.tail _ hb)) with m|m
        · exact List.mem_append_left _ m
        · exact List.mem_append_right _ ((List.mem_cons.mp m).resolve_left (by
            rintro rfl; exact out hb)))
      simp at le ⊢
      omega
  suffices advance : ∀ d : Nat, ∀ xs : List α, (∀ a ∈ xs, P a) →
      (xs.flatMap f).Nodup → xs.flatMap f ⊆ tags t n →
      (tags t n).length ≤ (xs.flatMap f).length+d →
      ∃ ys : List α,
        (∀ a ∈ ys, P a) ∧ (ys.flatMap f).Nodup ∧ ys.flatMap f ⊆ tags t n ∧
        ∀ a, P a → ∃ b ∈ ys, ∃ z ∈ f b, z ∈ f a from
    advance (tags t n).length [] (by simp) .nil (by simp) (by simp)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro xs px nd sub room
    by_cases full : ∀ a, P a → ∃ b ∈ xs, ∃ z ∈ f b, z ∈ f a
    · exact ⟨xs,px,nd,sub,full⟩
    have more := Classical.not_forall.mp full
    obtain ⟨a,no⟩ := more
    obtain ⟨pa,gap⟩ := Classical.not_imp.mp no
    obtain ⟨unique,inside,ne⟩ := ok a pa
    have all : ((a::xs).flatMap f).Nodup := by
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨unique,nd,?_⟩
      rintro x m y h rfl
      obtain ⟨b,mb,hit⟩ := List.mem_flatMap.mp h
      exact gap ⟨b,mb,_,hit,m⟩
    have bound : (a::xs).flatMap f ⊆ tags t n :=
      List.append_subset.mpr ⟨inside,sub⟩
    have fit := length all bound
    have pos := List.length_pos_iff.mpr ne
    rw [List.flatMap_cons,List.length_append] at fit
    refine ih (d-1) (by omega) (a::xs) ?_ all bound ?_
    · intro b m
      exact (List.mem_cons.mp m).elim (fun e => e.symm ▸ pa) (px _)
    · rw [List.flatMap_cons,List.length_append]
      omega

end BurntLimit.Rate.Freezing
