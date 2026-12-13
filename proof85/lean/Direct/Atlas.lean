import Direct.Order

/-!
A slot predicts one origin from a possible entry point into a bar.
Each step uses any one of the recorded labels and follows a visible
contact. The next instruction can depend on both rank and equality
among the recorded labels. One slot can therefore serve queries
which require incompatible physical orders or label identities.
-/
namespace Pancakes.Direct.Boost
open List Tok

variable {a : Net} {p q l r marks u v : Row} {n i j k x y z d : Nat} {w : Tally}
    {ts us vs : View} {e : Edges} {f : Env} {c : Base a n p} {s : Board}

/-- Indices 1 through `slots` start predictions. Zero means stop.
The low two bits give a direction. Bit 2 selects a vector of 16-bit
addresses indexed by rank and membership in the history. Bits 3 through
7 choose the index in the history from which to follow the contact. -/
structure Atlas where
  slots : Nat
  fuel : Nat
  read : Nat → Nat

def anchor (cell : Nat) (old : Row) (x : Nat) := old[(cell/8)%32]?.getD x

def code (p old : Row) (x : Nat) :=
  2 * place p old x + (if old.contains x then 1 else 0)

def jump (cell : Nat) (p old : Row) (x : Nat) :=
  if cell%8 < 4 then cell/256 else ((cell/256) >>> (16 * code p old x)) % 65536

theorem anchor_map (cell : Nat) (old : Row) (i : Nat) (f : Env) :
    anchor cell (old.map f) (f i) = f (anchor cell old i) := by
  rw [anchor,getElem?_map,anchor]
  cases old[(cell/8)%32]? <;> rfl

@[simp] theorem anchor_nil (cell x : Nat) : anchor cell [] x = x := by simp [anchor]

def predict (m : Atlas) (p : Row) (n : Nat) : Nat → Nat → Nat → Row → Nat
  | 0, _, x, _ => x
  | k+1, cursor, x, old =>
    if cursor=0 then x else
    let inst := m.read cursor
    let y := undo p n (inst%4) (anchor inst old x)
    predict m p n k (jump inst p old y) y (y::old)

/-- A trail lists board names for the steps after the first one.
The price proof uses the slot number only. The trail is a local witness. -/
def confirm (m : Atlas) (s : Board) : Nat → Nat → Nat → Row → Row → Bool
  | _, cursor, x, _, [] => cursor == 0 && x == 1
  | 0, _, _, _, _::_ => false
  | k+1, cursor, x, old, y::ys =>
    let inst := m.read cursor
    let v := ports s.ts
    cursor != 0 && v.contains y && contact s (inst%4) (anchor inst old x) y &&
      confirm m s k (jump inst v old y) y (y::old) ys

def protects (m : Atlas) (s : Board) (i j : Nat) (trail : Row) : Bool :=
  let cell := m.read (j+1)
  let y := i/4
  let v := ports s.ts
  j < m.slots && cell%4 == i%4 && v.contains y &&
    confirm m s m.fuel (jump cell v [] y) y [y] trail

variable {m : Atlas} {trail old : Row} {cursor : Nat}

theorem Panel.jump_eq (h : Panel n marks f ts p w) (nd : p.Nodup)
    (mi : i ∈ ports ts) (vis : old ⊆ ports ts) (cell : Nat) :
    jump cell p (old.map f) (f i) = jump cell (ports ts) old i := by
  have seen : (old.map f).contains (f i) = old.contains i := by
    apply Bool.eq_iff_iff.mpr
    simp only [contains_iff_mem,mem_map]
    constructor
    · rintro ⟨j,m,e⟩
      exact h.inject nd (vis m) mi e ▸ m
    · intro m
      exact ⟨i,m,rfl⟩
  simp only [jump,code,h.place_eq nd mi vis,seen]

theorem confirmed (h : Ready c w s) (vis : old ⊆ ports s.ts)
    (ok : confirm m s k cursor i old trail) :
    predict m p n k cursor (c.val i) (old.map c.val) = c.val 1 := by
  induction k generalizing trail old cursor i with
  | zero =>
    cases trail with
    | nil =>
      simp [confirm] at ok
      rw [ok.2,predict]
    | cons => contradiction
  | succ k ih =>
    cases trail with
    | nil =>
      simp [confirm] at ok
      rw [ok.1,ok.2,predict,if_pos rfl]
    | cons y ys =>
      simp [confirm] at ok
      obtain ⟨⟨⟨ne,my⟩,good⟩,pass⟩ := ok
      rw [predict,if_neg ne]
      simp only [anchor_map,h.contact good,h.tiles.jump_eq c.nd my vis]
      exact ih (old:=y::old) (by intro j mj;rcases mem_cons.mp mj with rfl|mj;exact my;exact vis mj) pass

theorem protected_prediction (h : Ready c w s) (hi : 4 ≤ i)
    (ok : protects m s i j trail) :
    j < m.slots ∧ m.read (j+1)%4 = i%4 ∧
    predict m p n (m.fuel+1) (j+1) (c.val i) [] = c.orig.x := by
  simp [protects] at ok
  obtain ⟨⟨⟨idx,dir⟩,my⟩,pass⟩ := ok
  refine ⟨idx,dir,?_⟩
  have inv : undo p n (m.read (j+1)%4) (c.val i) = c.val (i/4) := by
    rw [dir,c.child hi,(step_both c.pm (c.lt _) _).2]
  have first : c.val 1 = c.orig.x := by unfold Base.val;rw [point,if_pos (by decide)]
  rw [predict,if_neg (by omega)]
  simp only [anchor_nil,inv]
  have hj : jump (m.read (j+1)) p [] (c.val (i/4)) = jump (m.read (j+1)) (ports s.ts) [] (i/4) :=
    h.tiles.jump_eq c.nd my (old:=[]) (by simp) _
  rw [hj]
  exact (confirmed h (old:=[i/4]) (by simpa using my) pass).trans first

#print axioms protected_prediction
end Pancakes.Direct.Boost
