import Direct.Protected
import Direct.Execute

/-!
Directed contacts and the invariant for the local improvement.
The checker can discard proposed target labels whose incoming or
outgoing contact would conflict with one already observed.
-/
namespace Pancakes.Direct.Boost
open List Tok

variable {a : Net} {p q l r marks u v : Row} {n i j k x y z : Nat} {w : Tally}
    {ts us vs : View} {e : Edges}

structure Base (a : Net) (n : Nat) (p : Row) where
  marks : Row
  pm : p.Perm (range n)
  orig : Origin a p n marks
  hn : 3 ≤ n

def Base.val (c : Base a n p) : Env := point p n c.orig.x

theorem Base.lt (c : Base a n p) (i : Nat) : c.val i < n :=
  (point_both c.pm c.orig.lt i).1

theorem Base.nd (c : Base a n p) : p.Nodup := c.pm.nodup_iff.mpr nodup_range

theorem Base.clear (c : Base a n p) (h : a.permit j i) :
    4 ≤ i → c.val (i/4) ∉ c.marks → c.val i ∉ c.marks :=
  c.orig.good.2 i (Net.named h)

theorem Base.rootClear (c : Base a n p) : c.val 1 ∉ c.marks := by
  unfold Base.val
  rw [point, if_pos (by decide)]
  exact c.orig.good.1

theorem Base.child (c : Base a n p) (h : 4 ≤ i) :
    c.val i = step p n (i%4) (c.val (i/4)) := by
  unfold Base.val
  rw [point,if_neg (by omega)]

structure Board where
  ts : View
  e : Edges
deriving Repr, DecidableEq

def Arrows (c : Base a n p) (s : Board) :=
  ∀ i j, (i,j) ∈ s.e → i ∈ ports s.ts ∧ j ∈ ports s.ts ∧ Step n (c.val i) (c.val j)

structure Ready (c : Base a n p) (w : Tally) (s : Board) where
  h : Tally
  tiles : Panel n c.marks c.val s.ts p h
  price : weight s.ts + h.w ≤ w.w ∧ h.bars ≤ w.bars
  arrows : Arrows c s

structure Choice (c : Base a n p) (w : Tally) (kids : List Board) where
  s : Board
  mem : s ∈ kids
  ok : Ready c w s

def maxTurns (initial : Bool) : Nat := if initial then 10 else 9
def required (initial : Bool) : Nat := if initial then 6 else 1

structure Gain (initial : Bool) (n : Nat) (p : Row) (w : Tally) where
  q : Row
  k : Nat
  u : Tally
  script : Script p q k
  next : Blocks n q u
  limit : k ≤ maxTurns initial
  drop : u.w + 5*k + required initial ≤ w.w
  growth :
    let extra := w.w - (u.w + 5*k + required initial)
    u.bars ≤ w.bars + (if initial then 8 else 6) + 6*extra ∧
    w.w + 10*u.bars ≤ u.w + 10*w.bars + (if initial then 136 else 96) + 96*extra

variable {c : Base a n p} {s : Board}

theorem Arrows.holds (h : Arrows c s) : Holds n c.val s.e :=
  fun i j m => .inl (h i j m).2.2

theorem Arrows.more (h : Arrows c s) (sub : ports s.ts ⊆ ports ts) :
    Arrows c ⟨ts,s.e⟩ := by
  intro i j m
  have t := h i j m
  exact ⟨sub t.1,sub t.2.1,t.2.2⟩

theorem Arrows.add (h : Arrows c s)
    (hx : x ∈ ports s.ts) (hy : y ∈ ports s.ts) (adj : Step n (c.val x) (c.val y)) :
    Arrows c ⟨s.ts,(x,y)::s.e⟩ := by
  intro i j m
  rcases mem_cons.mp m with eq|m
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨hx,hy,adj⟩
  exact h i j m

def wins (initial : Bool) (s : Board) (word : Row) : Bool :=
  match execute s.e s.ts word with
  | none => false
  | some (us,k) => k ≤ maxTurns initial && weight us + 5*k + required initial ≤ weight s.ts

def collect {initial : Bool} (h : Ready c w s) (word : Row) (ok : wins initial s word) : Gain initial n p w := by
  unfold wins at ok
  match eq : execute s.e s.ts word with
  | none => simp [eq] at ok
  | some (us,k) =>
    simp [eq] at ok
    obtain ⟨q,script,pack⟩ := executeLocal h.arrows.holds word h.tiles.pack eq
    obtain ⟨u,next,⟨bound⟩⟩ := pack.pile (script.perm.nodup_iff.mp c.nd)
    have price := h.price
    have v := local_volume initial s.ts us k h.tiles.singletons (volume_execute word eq) ok.1 ok.2
    refine ⟨q,k,u,script,next,ok.1,by omega,?_⟩
    unfold required at ok ⊢
    dsimp only at v ⊢
    omega

end Pancakes.Direct.Boost
