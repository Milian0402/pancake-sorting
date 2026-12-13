import Direct.Exclusions

/-!
A repeatable local strategy comes with two certificates at every
decision. The first is a witness for an inverse path. The second
checks the complete next layer of the search, down to actual words.
The executable needs neither the witnesses nor the certificate tree.
-/
namespace Pancakes.Direct.Boost.Shield
open List Tok

variable {a b : Net} {p q : Row} {n i j k : Nat} {w : Tally} {m : Atlas}
  {c : Base b n p} {s : Board}

def accepted (m : Atlas) (a : Net) (s : Board) (ticket : Row) : Move → Bool
  | .pay _ => true
  | .seek j | .see j _ => protects m s (a.key j) (ticket.headD 0) ticket.tail

def Safe (m : Atlas) (a : Net) (s : Board) (op : Move) : Prop :=
  ∃ ticket, accepted m a s ticket op

theorem clearStep (h : Ready c w s) (clear : Clear m p n c.orig.x c.marks)
    (ok : ∃ ticket : Row, protects m s i (ticket.headD 0) ticket.tail) :
    4 ≤ i → c.val (i/4) ∉ c.marks → c.val i ∉ c.marks := by
  obtain ⟨_,found⟩ := ok
  exact safe h clear found

/-- On a miss we prove that this starting point could not have been
the one promised by the counting argument. Other starts are still tried. -/
inductive Probe (guarantee : Prop) (α : Type) : Type
  | hit : α → Probe guarantee α
  | miss : (¬ guarantee) → Probe guarantee α

def perform (h : Ready c w s) (op : Move) {kids : List Board}
    (cert : Safe m a s op)
    (ok : branch false a s op = some kids) :
    Probe (Clear m p n c.orig.x c.marks) (Gain false n p w ⊕ Choice c w kids) := by
  cases op with
  | pay word =>
    simp [branch] at ok
    exact .hit (.inl (collect h word ok.1))
  | seek j =>
    simp [branch] at ok
    obtain ⟨⟨_,good⟩,rfl⟩ := ok
    if blocked : c.val (a.key j) ∈ c.marks ∧ 4 ≤ a.key j ∧ c.val (a.key j/4) ∉ c.marks then
      exact .miss (fun clear => clearStep h clear cert blocked.2.1 blocked.2.2 blocked.1)
    else exact .hit (.inr (ask h _ good (fun hi seen hit => blocked ⟨hit,hi,seen⟩)))
  | see j cut =>
    simp only [branch] at ok
    split at ok
    · rename_i r eq
      simp at ok
      obtain ⟨⟨_,good⟩,rfl⟩ := ok
      have form := (take_append_drop cut s.ts).symm
      rw [eq] at form
      if blocked : c.val (a.key j) ∈ c.marks ∧ 4 ≤ a.key j ∧ c.val (a.key j/4) ∉ c.marks then
        exact .miss (fun clear => clearStep h clear cert blocked.2.1 blocked.2.2 blocked.1)
      else exact .hit (.inr (look h _ _ _ form good (fun hi seen hit => blocked ⟨hit,hi,seen⟩)))
    · contradiction

/-- Each certificate refers to a particular program address, including
the address selected for every successor by the executable. -/
inductive Licensed (m : Atlas) (a : Net) (prog : Plan) : Board → Nat → Prop
 | link (s : Board) (pc : Nat) (op : Move) (ids : Row) (kids : List Board)
    (code : prog pc = (op,ids)) (step : branch false a s op = some kids)
    (secure : Safe m a s op)
    (lower : ∀ t ∈ kids, addressFor t kids ids < pc)
    (all : ∀ t ∈ kids, Licensed m a prog t (addressFor t kids ids)) :
    Licensed m a prog s pc

variable {prog : Plan} {pc : Nat} {kids : List Board} {ids : Row}

def Children (m : Atlas) (a : Net) (prog : Plan) (pc : Nat) (kids : List Board) (ids : Row) : Prop :=
  ∀ t ∈ kids, let i := addressFor t kids ids
             i < pc ∧ Licensed m a prog t i

theorem link (m : Atlas) (a : Net) (prog : Plan) (s : Board) (pc : Nat)
    (op : Move) (ids : Row) (kids : List Board)
    (code : prog pc = (op,ids)) (step : branch false a s op = some kids)
    (ticket : Row) (pass : accepted m a s ticket op = true)
    (checked : Children m a prog pc kids ids) : Licensed m a prog s pc :=
  .link s pc op ids kids code step ⟨ticket,pass⟩ (fun t ht => (checked t ht).1) (fun t ht => (checked t ht).2)

theorem done (m : Atlas) (a : Net) (prog : Plan) (pc : Nat) : Children m a prog pc [] [] :=
  fun _ h => False.elim (not_mem_nil h)

theorem cons (m : Atlas) (a : Net) (prog : Plan) (pc : Nat)
    (s : Board) (i : Nat) (ss : List Board) (is : Row)
    (lt : Nat.ble (i+1) pc = true) (cert : Licensed m a prog s i)
    (tail : Children m a prog pc ss is) :
    Children m a prog pc (s::ss) (i::is) := by
  intro t h
  dsimp only
  rw [addressFor]
  split
  · rename_i eq; obtain rfl := eq_of_beq eq
    exact ⟨Nat.le_of_ble_eq_true lt,cert⟩
  · rename_i ne
    exact tail t ((mem_cons.mp h).resolve_left (by intro eq; subst t; simp at ne))

theorem Licensed.expansion (h : Licensed m a prog s pc) :
    branch false a s (prog pc).1 = some (options false a prog s pc) := by
  cases h with | link _ _ _ _ _ code step _ _ _ => simp [options,code,step]

theorem Licensed.visit (h : Licensed m a prog s pc) :
    Children m a prog pc (options false a prog s pc) (prog pc).2 := by
  cases h with
  | link _ _ _ _ _ code step _ low all =>
    simp only [options,code,step,Option.getD_some]
    exact fun t m => ⟨low t m,all t m⟩

theorem Licensed.isSafe (h : Licensed m a prog s pc) :
    Safe m a s (prog pc).1 := by
  cases h with | link _ _ _ _ _ code _ cert _ _ => simpa [code] using cert

def follow (prog : Plan) (pc : Nat) (s : Board) (ok : Licensed m a prog s pc)
    (h : Ready c w s) : Probe (Clear m p n c.orig.x c.marks) (Gain false n p w) := by
  match perform h (prog pc).1 ok.isSafe ok.expansion with
  | .miss bad => exact .miss bad
  | .hit (.inl out) => exact .hit out
  | .hit (.inr pick) =>
    have child := ok.visit pick.s pick.mem
    exact follow prog (addressFor pick.s (options false a prog s pc) (prog pc).2) pick.s child.2 pick.ok
termination_by pc
decreasing_by exact child.1

structure Strategy (count : Nat) where
  atlas : Atlas
  net : Net
  prog : Plan
  pc : Nat
  size : atlas.slots + 1 = count
  ok : Licensed atlas net prog start pc


variable {count : Nat}

/-- Try labels in order. A proof that a clear origin remains is erased
from the executable. Any successful path works, even if a different
query in another branch could have been blocked at the same origin. -/
def attempt (strat : Strategy count) (pm : p.Perm (range n)) (hn : 3 ≤ n)
    (s : Covered n p p strat.atlas w) (xs : Row)
    (valid : xs ⊆ range n) (someClear : ∃ x ∈ xs, Clear strat.atlas p n x s.marks) :
    Gain false n p w := by
  cases xs with
  | nil => simp at someClear
  | cons x xs =>
    have tail : xs ⊆ range n := fun _ h => valid (mem_cons_of_mem _ h)
    have more (bad : ¬ Clear strat.atlas p n x s.marks) :
        ∃ y ∈ xs, Clear strat.atlas p n y s.marks := by
      obtain ⟨y,mem,clear⟩ := someClear
      rcases mem_cons.mp mem with rfl|mem
      · exact False.elim (bad clear)
      exact ⟨y,mem,clear⟩
    if blocked : x ∈ s.marks then
      exact attempt strat pm hn s xs tail (more (fun clear => clear.1 blocked))
    else
      have lt := mem_range.mp (valid (mem_cons_self ..))
      let orig : Origin emptyNet p n s.marks := ⟨x,lt,blocked,by simp [emptyNet,Net.names]⟩
      let c : Base emptyNet n p := ⟨s.marks,pm,orig,hn⟩
      match follow strat.prog strat.pc start strat.ok (launch c s.store) with
      | .hit out => exact out
      | .miss bad => exact attempt strat pm hn s xs tail (more bad)

def improve (strat : Strategy count) (pm : p.Perm (range n)) (hn : 3 ≤ n)
    (s : Covered n p p strat.atlas w) (cheap : risk (strat.atlas.slots+1) w < w.w) :
    Gain false n p w :=
  attempt strat pm hn s (range n) (Subset.refl _) (exists_origin s pm cheap)

#print axioms improve
end Pancakes.Direct.Boost.Shield
