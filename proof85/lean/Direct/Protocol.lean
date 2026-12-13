import Direct.Observe

/-!
The local strategy is a finite decision DAG. Its checks compute all
physically possible outcomes at every instruction and verify the word
at every terminal. The search that proposes the DAG is outside the proof.
-/
namespace Pancakes.Direct.Boost
open List Tok

variable {a : Net} {p q l r marks u v : Row} {n i j k x y z : Nat} {w : Tally}
    {ts us vs : View} {e : Edges}

section
variable {c : Base a n p} {s : Board} {d : Bool}

inductive Move where
  | pay (cmd : Row)
  | seek (j : Nat)
  | see (j cut : Nat)
deriving Repr, DecidableEq

abbrev Plan := Nat → Move × Row

def branch (initial : Bool) (a : Net) (s : Board) : Move → Option (List Board)
  | .pay cmd => if wins initial s cmd then some [] else none
  | .seek j =>
    if j < a.size && readyToAsk s (a.key j) then some (neighbors s (a.key j)) else none
  | .see j cut =>
    let l := s.ts.take cut
    match s.ts.drop cut with
    | gap::r =>
      if j < a.size && canLook l r (a.key j) then some (views s.e l r (a.key j)) else none
    | _ => none

theorem Base.safe (c : Base a n p) (h : j < a.size) :
    4 ≤ a.key j → c.val (a.key j/4) ∉ c.marks → c.val (a.key j) ∉ c.marks :=
  c.clear (j:=j) (by simp [Net.permit,h])

variable {initial : Bool}

def perform (h : Ready c w s) (op : Move) {kids : List Board}
    (ok : branch initial a s op = some kids) : Gain initial n p w ⊕ Choice c w kids := by
  cases op with
  | pay word =>
    simp [branch] at ok
    exact .inl (collect h word ok.1)
  | seek j =>
    simp [branch] at ok
    obtain ⟨⟨idx,good⟩,rfl⟩ := ok
    exact .inr (ask h _ good (c.safe idx))
  | see j cut =>
    simp only [branch] at ok
    split at ok
    · rename_i r eq
      simp at ok
      obtain ⟨⟨idx,good⟩,rfl⟩ := ok
      have form := (take_append_drop cut s.ts).symm
      rw [eq] at form
      exact .inr (look h _ _ _ form good (c.safe idx))
    · contradiction

def addressFor (t : Board) : List Board → Row → Nat
  | s::ss, i::is => if s == t then i else addressFor t ss is
  | _, _ => 0

/-- Each certificate refers to a particular program address, including
the address selected for every successor by the executable. -/
inductive Licensed (initial : Bool) (a : Net) (prog : Plan) : Board → Nat → Prop
 | link (s : Board) (pc : Nat) (op : Move) (ids : Row) (kids : List Board)
    (code : prog pc = (op,ids)) (step : branch initial a s op = some kids)
    (lower : ∀ t ∈ kids, addressFor t kids ids < pc)
    (all : ∀ t ∈ kids, Licensed initial a prog t (addressFor t kids ids)) :
    Licensed initial a prog s pc

variable {prog : Plan} {pc : Nat} {kids : List Board} {ids : Row}

def Children (initial : Bool) (a : Net) (prog : Plan) (pc : Nat) (kids : List Board) (ids : Row) : Prop :=
  ∀ t ∈ kids, let i := addressFor t kids ids
             i < pc ∧ Licensed initial a prog t i

theorem link (initial : Bool) (a : Net) (prog : Plan) (s : Board) (pc : Nat)
    (op : Move) (ids : Row) (kids : List Board)
    (code : prog pc = (op,ids)) (step : branch initial a s op = some kids)
    (checked : Children initial a prog pc kids ids) : Licensed initial a prog s pc :=
  .link s pc op ids kids code step (fun t ht => (checked t ht).1) (fun t ht => (checked t ht).2)

theorem done (initial : Bool) (a : Net) (prog : Plan) (pc : Nat) : Children initial a prog pc [] [] :=
  fun _ h => False.elim (not_mem_nil h)

theorem cons (initial : Bool) (a : Net) (prog : Plan) (pc : Nat)
    (s : Board) (i : Nat) (ss : List Board) (is : Row)
    (lt : Nat.ble (i+1) pc = true) (cert : Licensed initial a prog s i)
    (tail : Children initial a prog pc ss is) :
    Children initial a prog pc (s::ss) (i::is) := by
  intro t h
  dsimp only
  rw [addressFor]
  split
  · rename_i eq; obtain rfl := eq_of_beq eq
    exact ⟨Nat.le_of_ble_eq_true lt,cert⟩
  · rename_i ne
    exact tail t ((mem_cons.mp h).resolve_left (by intro eq; subst t; simp at ne))

def options (initial : Bool) (a : Net) (prog : Plan) (s : Board) (pc : Nat) : List Board :=
  (branch initial a s (prog pc).1).getD []

theorem Licensed.expansion (h : Licensed initial a prog s pc) :
    branch initial a s (prog pc).1 = some (options initial a prog s pc) := by
  cases h with | link _ _ _ _ _ code step _ _ => simp [options,code,step]

theorem Licensed.visit (h : Licensed initial a prog s pc) :
    Children initial a prog pc (options initial a prog s pc) (prog pc).2 := by
  cases h with
  | link _ _ _ _ _ code step low all =>
    simp only [options,code,step,Option.getD_some]
    exact fun t m => ⟨low t m,all t m⟩

def follow (prog : Plan) (pc : Nat) (s : Board) (ok : Licensed initial a prog s pc)
    (h : Ready c w s) : Gain initial n p w := by
  match perform h (prog pc).1 ok.expansion with
  | .inl out => exact out
  | .inr pick =>
    have child := ok.visit pick.s pick.mem
    exact follow prog (addressFor pick.s (options initial a prog s pc) (prog pc).2) pick.s child.2 pick.ok
termination_by pc
decreasing_by exact child.1

end

def improve (a : Net) (prog : Plan) (pc : Nat)
    (ok : Licensed false a prog start pc) (pm : p.Perm (range n)) (hn : 3 ≤ n)
    (s : Covered n p p a w) (few : s.bad.length < n) : Gain false n p w := by
  let c : Base a n p := ⟨s.marks,pm,chooseOrigin a s.bad s.sound few,hn⟩
  exact follow prog pc start ok (launch c s.store)

def headStart : Board := ⟨[run 1 1,gap],[]⟩
def initialBoard (b : Bool) := if b then headStart else start

/-- At the opening there are no protected bars. Start at the top,
which gives the larger saving without an initial setup turn. -/
def debut (a : Net) (prog : Plan) (pc : Nat) (ok : Licensed true a prog headStart pc)
    (pm : p.Perm (range n)) (hn : 3 ≤ n) : Gain true n p (single n) := by
  have ln := pm.length_eq
  rw [length_range] at ln
  cases p with
  | nil => simp at ln;omega
  | cons x q =>
    have lt := mem_range.mp (pm.subset (mem_cons_self ..))
    let origin : Origin a (x::q) n [] := ⟨x,lt,by simp [Clean]⟩
    let c : Base a n (x::q) := ⟨[],pm,origin,hn⟩
    have self : c.val 1 = x := by unfold Base.val;rw [point,if_pos (by decide)]
    refine follow prog pc headStart ok (c:=c) ⟨single q.length + 0,?_,?_,?_⟩
    · have h := Panel.dot (f:=c.val) 1 c.rootClear
        (Panel.hidden (Store.start n q) .nil)
      simpa [headStart,self] using h
    · simp [headStart,Tok.val,single]
      simp at ln;omega
    · intro i j m;contradiction

#print axioms debut
#print axioms improve

end Pancakes.Direct.Boost
