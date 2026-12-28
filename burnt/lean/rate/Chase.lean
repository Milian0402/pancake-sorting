import rate.EraseJoins

/-!
Collapse consecutive unopened cuts to a single segment. If each segment
has at most one jump and the destination segment has none, every
undirected passage to it can be followed using only forward jumps.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Batching Ledger Splices Payment Incidences Mounting

def Along (ws : Chain) (τ : Word → Nat) (t x y : Nat) : Prop :=
  ∀ P : Nat → Prop,
    (∀ w ∈ ws, t < τ w → ∀ i ∈ w, P (visitIndex i) ↔ P (visitIndex i + 1)) →
    P x → P y

variable {ws : Chain} {τ : Word → Nat} {t x y z s : Nat}
    {G : Nat → Nat → Prop} {u : Word} {p q : Int}

theorem Along.refl (x : Nat) : Along ws τ t x x :=
  fun _ _ h => h

theorem Along.trans (l : Along ws τ t x y) (r : Along ws τ t y z) : Along ws τ t x z :=
  fun P step h => r P step (l P step h)

theorem Along.symm (h : Along ws τ t x y) : Along ws τ t y x := by
  intro P step seed
  apply Classical.byContradiction
  intro no
  exact h (fun k => ¬P k) (fun _ m l _ e => not_congr (step _ m l _ e)) no seed

theorem Along.step {w : Word} {i : Int} (m : w ∈ ws) (late : t < τ w) (mi : i ∈ w) :
    Along ws τ t (visitIndex i) (visitIndex i + 1) :=
  fun _ step => (step _ m late _ mi).mp

inductive Chase (ws : Chain) (τ : Word → Nat) (t : Nat)
    (G : Nat → Nat → Prop) (s : Nat) : Nat → Prop
  | stop {x : Nat} (done : Along ws τ t x s) : Chase ws τ t G s x
  | step {x a b : Nat} (near : Along ws τ t x a) (edge : G a b)
      (rest : Chase ws τ t G s b) : Chase ws τ t G s x

theorem Chase.prepend (walk : Chase ws τ t G s y) (near : Along ws τ t x y) :
    Chase ws τ t G s x := by
  cases walk with
  | stop done => exact .stop (near.trans done)
  | step first edge rest => exact .step (near.trans first) edge rest

theorem Chase.along (near : Along ws τ t x y) :
    Chase ws τ t G s x ↔ Chase ws τ t G s y :=
  ⟨fun h => h.prepend near.symm,fun h => h.prepend near⟩

theorem Chase.contact
    (funct : ∀ x y a b, G x y → G a b → Along ws τ t x a → y = b)
    (sink : ∀ a b, Along ws τ t s a → ¬G a b) (jump : G x y) :
    Chase ws τ t G s x ↔ Chase ws τ t G s y := by
  refine ⟨?_,fun h => .step (.refl _) jump h⟩
  intro h
  cases h with
  | stop done => exact (sink _ _ done.symm jump).elim
  | step first edge rest => exact (funct _ _ _ _ edge jump first.symm) ▸ rest

theorem Chase.of_sink (walk : Chase ws τ t G s x)
    (sink : ∀ a b, Along ws τ t x a → ¬G a b) : Along ws τ t x s := by
  cases walk with
  | stop done => exact done
  | step first edge _ => exact (sink _ _ first edge).elim

theorem chase
    (funct : ∀ x y a b, G x y → G a b → Along ws τ (τ u) x a → y = b)
    (before : ∀ w ∈ ws, τ w < τ u → ∀ a b, (a,b) ∈ directed w →
      G (sideIndex a) (sideIndex (-b)) ∨ G (sideIndex (-b)) (sideIndex a))
    (pass : Passage ws τ (τ u) p q)
    (sink : ∀ a b, Along ws τ (τ u) (sideIndex q) a → ¬G a b) :
    Chase ws τ (τ u) G (sideIndex q) (sideIndex (-p)) := by
  apply Classical.byContradiction
  intro no
  refine pass (fun k => ¬Chase ws τ (τ u) G (sideIndex q) k) ?_ ?_ no (.stop (.refl _))
  · intro w m l i mi
    exact not_congr (Chase.along (Along.step m l mi))
  · intro w m l a b e
    apply not_congr
    rcases before w m l a b e with first|second
    · exact Chase.contact funct sink first
    · exact (Chase.contact funct sink second).symm

theorem straight_of_sinks
    (funct : ∀ x y a b, G x y → G a b → Along ws τ (τ u) x a → y = b)
    (before : ∀ w ∈ ws, τ w < τ u → ∀ a b, (a,b) ∈ directed w →
      G (sideIndex a) (sideIndex (-b)) ∨ G (sideIndex (-b)) (sideIndex a))
    (pass : Passage ws τ (τ u) p q)
    (left : ∀ a b, Along ws τ (τ u) (sideIndex (-p)) a → ¬G a b)
    (right : ∀ a b, Along ws τ (τ u) (sideIndex q) a → ¬G a b) :
    Straight ws τ (τ u) p q :=
  (chase funct before pass right).of_sink left

end BurntLimit.Rate.Input
