import mean.MeanTicket

/-! Count reverse histories per output. Each entry carries a rounded
price. Repeated outputs stay repeated. -/

namespace BurntMean

abbrev Stack := List Int
abbrev Trace := Stack × Nat

def update (W : List Trace) (F : Stack → List Stack) (p : Stack → Nat) :=
  W.flatMap fun t => (F t.1).map fun y => (y,t.2 + p y)

def fibre (W : List Trace) (g : Nat → Nat) (x : Stack) :=
  mass W fun t => if t.1 = x then g t.2 else 0

theorem mass_add {α : Type} (xs : List α) (f g : α → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [mass_cons, ih]; omega

theorem mass_map {α β : Type} (xs : List α) (f : α → β) (g : β → Nat) :
    mass (xs.map f) g = mass xs (fun x => g (f x)) := by
  simp only [mass,List.map_map,Function.comp_def]

theorem mass_count (xs : List Stack) (x : Stack) (c : Nat) :
    mass xs (fun y => if y = x then c else 0) = xs.count x * c := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [mass_cons,ih,List.count_cons]
    by_cases eq : y = x <;> simp [eq,Nat.succ_mul,Nat.add_comm]

theorem disintegrate {W : List Trace} {S : List Stack}
    (nd : S.Nodup) (sub : ∀ t ∈ W, t.1 ∈ S) (g : Nat → Nat) (f : Stack → Nat) :
    mass W (fun t => f t.1 * g t.2) = mass S (fun x => f x * fibre W g x) := by
  induction W with
  | nil => simp [fibre,mass_const]
  | cons t W ih =>
    rw [mass_cons,ih (fun z hz => sub z (.tail _ hz))]
    have decomp : (fun x => f x * fibre (t::W) g x) =
        fun x => (if x = t.1 then f t.1 * g t.2 else 0) + f x * fibre W g x := by
      funext x
      by_cases e : x = t.1
      · simp [fibre,e,Nat.mul_add]
      · simp [fibre,e,Ne.symm e]
    rw [decomp,mass_add,mass_count,nd.count]
    simp [sub t (.head _)]

theorem fibre_update (W : List Trace) (F : Stack → List Stack)
    (p : Stack → Nat) (g : Nat → Nat) (y : Stack) :
    fibre (update W F p) g y =
    mass W (fun t => (F t.1).count y * g (t.2 + p y)) := by
  unfold fibre update
  rw [mass_flat]
  congr 1
  funext t
  rw [mass_map,← mass_count]
  congr 1
  funext x
  by_cases e : x = y <;> simp [e]

theorem count_branches (S : List Stack) (F : Stack → List Stack) (y : Stack) :
    mass S (fun x => (F x).count y) = (S.flatMap F).count y := by
  induction S <;> simp_all

theorem update_length {W : List Trace} {F : Stack → List Stack} {d : Nat}
    (reg : ∀ t ∈ W, (F t.1).length = d) (p : Stack → Nat) :
    (update W F p).length = W.length * d := by
  induction W with
  | nil => simp [update]
  | cons t W ih =>
    rw [show update (t :: W) F p =
      ((F t.1).map fun y => (y,t.2+p y)) ++ update W F p from rfl,
      List.length_append,List.length_map,reg _ (.head _),ih (fun z h => reg z (.tail _ h)),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem update_cost {W : List Trace} {F : Stack → List Stack} {d : Nat}
    (reg : ∀ t ∈ W, (F t.1).length = d) (p : Stack → Nat) :
    mass (update W F p) Prod.snd =
      d * mass W Prod.snd + mass (update W F p) (fun t => p t.1) := by
  unfold update
  rw [mass_flat,mass_flat, ← mass_mul, ← mass_add]
  unfold mass
  congr 1
  apply List.map_congr_left
  intro t ht
  change mass ((F t.1).map _) _ = _ + mass ((F t.1).map _) _
  rw [mass_map,mass_map]
  rw [mass_add (F t.1) (fun _ => t.2) p, mass_const, reg t ht]

end BurntMean
