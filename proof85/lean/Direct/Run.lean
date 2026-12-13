import Direct.Graph
import Direct.Decide
namespace Pancakes.Direct
open List Tok

variable {n a b i j k l w z W x : Nat} {p q r : Row} {f g : Env}
    {ts us vs : View} {e : Edges} {s : State} {prog : Program} {pc : Nat}

def childrenAt (prog : Program) (s : State) (pc : Nat) : List State :=
  (nextStates s (prog pc).1).getD []

theorem Booked.expansion (h : Booked prog s pc) :
    nextStates s (prog pc).1 = some (childrenAt prog s pc) := by
  cases h with | valid ex _ _ => simp [childrenAt,ex]

theorem Booked.visit (h : Booked prog s pc) (t : State) (hmem : t ∈ childrenAt prog s pc) :
    let i := dispatch t (childrenAt prog s pc) (prog pc).2
    i < pc ∧ Booked prog (entry prog t i) i := by
  cases h with
  | valid ex lo go =>
    simp only [childrenAt,ex,Option.getD_some] at hmem ⊢
    exact ⟨lo t hmem,go t hmem⟩

def ready (op : Op) (h : Input n p w s) : Input n p w (atOp s op) :=
  match op with
  | .pay _ => h
  | .peek .. | .ask .. | .empty | .project .. => h.normalize

/-- Descend exactly one branch at each decision. The address strictly
decreases regardless of the labels and sizes of the original stack. -/
def episode (prog : Program) (pc : Nat) (s : State) (ok : Booked prog (entry prog s pc) pc)
    (pm : p.Perm (range n)) (h : Input n p w s) : Progress n p w := by
  let input := ready (prog pc).1 h
  match act (prog pc).1 ok.expansion input pm with
  | .inl out => exact out
  | .inr pick =>
    have child := ok.visit pick.state pick.member
    exact episode prog (dispatch pick.state (childrenAt prog (entry prog s pc) pc)
      (prog pc).2) pick.state child.2 pm pick.input
termination_by pc
decreasing_by exact child.1

/-- A strictly decreasing cost bound controls the number of episodes.
Zero-cost joins are allowed when they reduce the remaining weight. -/
def traverse (prog : Program) (pc : Nat) (ok : Booked prog (entry prog root pc) pc)
    {w : Nat} {p : Row} (pm : p.Perm (range n)) (h : Pile n p w) :
    Script p (range n) (allowance w / 5) := by
  let input : Input n p w root :=
    ⟨fun _ => 0,w,by simp [root,Holds],(Tile.hole h).pack,by simp [root]⟩
  match episode prog pc root ok pm input with
  | .done cs => exact cs
  | .step word rest lt bill =>
    let tail := traverse prog pc ok (word.perm.symm.trans pm) rest
    exact (word.seq tail).loosen (by omega)
termination_by w
decreasing_by exact lt

def start (prog : Program) (pc : Nat) (ok : Booked prog (entry prog root pc) pc)
    (p : Row) (pm : p.Perm (range n)) : Script p (range n) (allowance (8*n) / 5) := by
  exact (traverse prog pc ok pm (Pile.start n p)).loosen
    (by rw [pm.length_eq,length_range]; exact Nat.le_refl _)

#print axioms episode
#print axioms traverse
end Pancakes.Direct
