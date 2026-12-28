import Process

/-!
Derive an agenda from local progress on a finite list of types.
A full batch reduces the first count by the span. Below the threshold
all remaining blocks of that type are handled singly and charged as
one tail. Types with no remaining block need no charged transition.
-/

namespace BurntLimit.Runs
open Boxes

variable {n h R L b k d r : Nat} {P Q : Layer}

/-- At positive arity, the existing sparse threshold guarantees enough
blocks to fill a batch whenever the tail rule does not apply. -/
theorem span_fits (hp : 0 < h) (big : start h R L b ≤ n) (pos : 0 < R) :
    span h R ≤ n / cutoff h R L := by
  let c := cutoff h R L
  let a := span h R
  let E := 2*(2*base n 0)
  have hc : 0 < c := cutoff_pos hp R L
  have hn := Nat.lt_of_lt_of_le hc (Nat.max_le.mp big).1
  have scale : sparseN c E 1 a ≤ n :=
    uniform hn big pos (Nat.zero_le _)
  have large := (Nat.max_le.mp (Nat.max_le.mp scale).2).2
  rw [Nat.pow_one] at large
  have he : 2 ≤ E := by
    have : 1 ≤ base n 0 := Nat.one_le_two_pow
    unfold E
    omega
  have one : 0 < 4 * (2^1 * sparseD c E 1) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (sparseD_pos hc he 1))
  have floor : a ≤ sparseK c E 1 a := by
    apply Nat.le_trans _ (Nat.le_self_pow (Nat.ne_of_gt
      (Nat.pow_pos (a := 1*a+2) (n := 1) (by omega))) _)
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ one)
  apply (Nat.le_div_iff_mul_le hc).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left c (show a ≤ 2*sparseK c E 1 a by omega)) large

/-- A type has arity k and d blocks still to process. -/
structure Kind where
  k : Nat
  d : Nat

def blocks (xs : List Kind) := (xs.map Kind.d).sum

/-- Local transitions preserve the invariant on the next layer.
The terminal test concerns only the empty list of obligations. -/
structure Rules (n h R L b : Nat) (ok : Layer → List Kind → Prop) : Prop where
  arity : ∀ {P k d xs}, ok P (⟨k,d⟩ :: xs) → 0 < d → 0 < k ∧ k ≤ R
  clear : ∀ {P k xs}, ok P (⟨k,0⟩ :: xs) → P.size ≤ n ∧ ok P xs
  batch : ∀ {P k d xs}, ok P (⟨k,d⟩ :: xs) → 2*(n/cutoff h R L+1) ≤ d → span h R ≤ d →
    ∃ Q, Nonempty (Full n (cutoff h R L) k (span h R) b P Q) ∧ ok Q (⟨k,d-span h R⟩ :: xs)
  single : ∀ {P k d xs}, ok P (⟨k,d+1⟩ :: xs) → d+1 < 2*(n/cutoff h R L+1) →
    ∃ Q, Nonempty (Single n k b (d+1) P Q) ∧ ok Q (⟨k,d⟩ :: xs)
  terminal : ∀ {P}, ok P [] → ∀ z ∈ P.states,
    (P.atState z).visits = 0 ∧ (P.atState z).cuts = [] ∧ (P.atState z).made = []

/-- A list of types and an invariant for local execution. -/
def Iteration (n h R L b : Nat) (P : Layer) (r : Nat) : Prop :=
  ∃ (xs : List Kind) (ok : Layer → List Kind → Prop),
    blocks xs = r ∧ xs.length ≤ L ∧ Rules n h R L b ok ∧ ok P xs

namespace Rules

variable {ok : Layer → List Kind → Prop} {xs : List Kind}

/-- Finish a short type by successive one-block transitions. -/
theorem tail (steps : Rules n h R L b ok) (initial : ok P (⟨k,d⟩ :: xs))
    (few : d < 2*(n/cutoff h R L+1)) :
    ∃ Q, Tail n k b d P Q ∧ ok Q xs := by
  induction d generalizing P with
  | zero =>
    obtain ⟨le,next⟩ := steps.clear initial
    exact ⟨P,.empty le,next⟩
  | succ d ih =>
    obtain ⟨T,⟨step⟩,next⟩ := steps.single initial few
    obtain ⟨Q,rest,done⟩ := ih next (by omega)
    exact ⟨Q,.more step rest,done⟩

private def Finished (n h R L b : Nat) (ok : Layer → List Kind → Prop)
    (P : Layer) (r l : Nat) : Prop :=
  ∃ Q packets types ticks,
    Agenda n h R L b P Q r packets types ticks ∧ types ≤ l ∧ ok Q []

private theorem prepend (steps : Rules n h R L b ok)
    (hp : 0 < h) (big : start h R L b ≤ n)
    (rest : ∀ {T}, ok T xs → Finished n h R L b ok T (blocks xs) xs.length)
    (initial : ok P (⟨k,d⟩ :: xs)) :
    Finished n h R L b ok P (d + blocks xs) (xs.length + 1) := by
  induction d using Nat.strongRecOn generalizing P with
  | ind d ih =>
    by_cases empty : d = 0
    · subst d
      obtain ⟨Q,p,t,u,schedule,ts,done⟩ := rest (steps.clear initial).2
      rw [Nat.zero_add]
      exact ⟨Q,p,t,u,schedule,by omega,done⟩
    obtain ⟨positive,small⟩ := steps.arity initial (by omega)
    by_cases few : d < 2*(n/cutoff h R L+1)
    · obtain ⟨T,tail,next⟩ := steps.tail initial few
      obtain ⟨Q,p,t,u,schedule,ts,done⟩ := rest next
      exact ⟨Q,_,_,_,.finish small few tail schedule,by omega,done⟩
    have ample := span_fits hp big (Nat.lt_of_lt_of_le positive small)
    have room : span h R ≤ d := by omega
    obtain ⟨T,⟨step⟩,next⟩ := steps.batch initial (Nat.le_of_not_gt few) room
    have full := span_pos hp R
    obtain ⟨Q,p,t,u,schedule,ts,done⟩ := ih (d-span h R) (by omega) next
    have count : d + blocks xs = span h R + (d-span h R + blocks xs) := by omega
    rw [count]
    exact ⟨Q,_,_,_,.batch positive small step schedule,ts,done⟩

theorem agenda (steps : Rules n h R L b ok) (hp : 0 < h) (big : start h R L b ≤ n)
    (initial : ok P xs) :
    ∃ Q packets types ticks,
      Agenda n h R L b P Q (blocks xs) packets types ticks ∧ types ≤ xs.length ∧ ok Q [] := by
  change Finished n h R L b ok P (blocks xs) xs.length
  induction xs generalizing P with
  | nil => exact ⟨P,0,0,0,.done,Nat.le_refl _,initial⟩
  | cons x xs ih =>
    rw [show blocks (x::xs) = x.d + blocks xs by simp [blocks],List.length_cons]
    exact steps.prepend hp big (fun h => ih h) initial

end Rules

/-- All full batches and all tails, without an assumed agenda, layer
count, packet bound or successful trajectory through the layers. -/
theorem Iteration.agenda (stages : Iteration n h R L b P r) (hp : 0 < h)
    (big : start h R L b ≤ n) :
    ∃ Q packets types ticks, Agenda n h R L b P Q r packets types ticks ∧
      types ≤ L ∧ ∀ z ∈ Q.states,
        (Q.atState z).visits = 0 ∧ (Q.atState z).cuts = [] ∧ (Q.atState z).made = [] := by
  obtain ⟨xs,ok,rfl,small,steps,initial⟩ := stages
  obtain ⟨Q,p,t,u,schedule,ts,done⟩ := steps.agenda hp big initial
  exact ⟨Q,p,t,u,schedule,Nat.le_trans ts small,steps.terminal done⟩

/-- Each processed block increases the size of the layer by one. -/
theorem Agenda.layer_size {p t u : Nat} (schedule : Agenda n h R L b P Q r p t u) :
    Q.size = P.size + r ∧ (0 < r → Q.size ≤ n) := by
  induction schedule with
  | done => exact ⟨rfl,by omega⟩
  | batch _ _ step _ ih =>
    have := step.count
    have := step.size
    omega
  | finish _ _ tail _ ih =>
    obtain ⟨len,le⟩ := tail.size
    omega

/-- The layer bound also supplies the row bound needed for the
density argument. The initial family need only contain enough orders. -/
theorem Iteration.walk (stages : Iteration n h R L b P r) (hp : 0 < h)
    (big : start h R L b ≤ n) (all : ordersCount P.size ≤ P.states.length) :
    ∃ packets, Charges n h R L r packets ∧ packets ≤ n/h ∧
      ∃ s ∈ P.states, ∃ dst,
        Splices.Walk (P.atState s).stack dst (P.atState s).visits packets
          (P.atState s).cuts (P.atState s).made := by
  obtain ⟨Q,p,t,u,schedule,ts,terminal⟩ := stages.agenda hp big
  have count := schedule.layer_size
  obtain ⟨bill,cheap,s,ms,z,_,walk⟩ := schedule.walk hp big (by omega) ts all terminal
  exact ⟨p,bill,cheap,s,ms,_,walk⟩

end BurntLimit.Runs
