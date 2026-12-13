import Direct.Run
namespace Pancakes.Direct.Kernel
open List

def next (s : State) (op : Op) := nextStates (atOp s op) op

inductive Verified (prog : Program) : State → Nat → Prop
 | link (s : State) (pc : Nat) (op : Op) (ids : Row) (kids : List State)
    (code : prog pc = (op,ids)) (step : next s op = some kids)
    (lower : ∀ t ∈ kids, dispatch t kids ids < pc)
    (all : ∀ t ∈ kids, Verified prog t (dispatch t kids ids)) :
    Verified prog s pc

variable {prog : Program} {s : State} {i pc : Nat}

def Children (prog : Program) (pc : Nat) (kids : List State) (ids : Row) : Prop :=
  ∀ t ∈ kids, let i := dispatch t kids ids
             i < pc ∧ Verified prog t i

theorem link (prog : Program) (s : State) (pc : Nat)
    (op : Op) (ids : Row) (kids : List State)
    (code : prog pc = (op,ids)) (step : next s op = some kids)
    (checked : Children prog pc kids ids) : Verified prog s pc :=
  .link s pc op ids kids code step (fun t ht => (checked t ht).1) (fun t ht => (checked t ht).2)

theorem done (prog : Program) (pc : Nat) : Children prog pc [] [] := by
  intro t h;contradiction

theorem cons (prog : Program) (pc : Nat)
    (s : State) (i : Nat) (ss : List State) (is : Row)
    (lt : Nat.ble (i+1) pc = true) (cert : Verified prog s i)
    (tail : Children prog pc ss is) :
    Children prog pc (s::ss) (i::is) := by
  intro t h
  dsimp only
  rw [dispatch]
  split
  · rename_i eq; obtain rfl := eq_of_beq eq
    exact ⟨Nat.le_of_ble_eq_true lt,cert⟩
  · rename_i ne
    exact tail t ((mem_cons.mp h).resolve_left (by intro eq; subst t; simp at ne))

theorem mainReady (h : Verified prog s pc) : Booked prog (entry prog s pc) pc := by
  induction h with
  | link s pc op ids kids code step lower k ih =>
    unfold entry
    rw [code]
    refine .valid (kids:=kids) (by rw [code];exact step) ?_ ?_
    · rw [code]; exact fun t ht => lower t ht
    · rw [code]; exact fun t ht => ih t ht

#print axioms mainReady
end Pancakes.Direct.Kernel
