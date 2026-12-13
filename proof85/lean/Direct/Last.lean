import Direct.Endsdata
import Direct.Compact

namespace Pancakes.Direct
open List Tok

/-- Keep two units of credit, with higher reserves at the few weights
where a separate finish can be more expensive. A move crossing one of
these thresholds may need to finish from inside the incoming episode. -/
def reserve (w : Nat) : Nat :=
  if 46 ≤ w then 50 else if 40 ≤ w then 45 else if 36 ≤ w then 40
  else if 28 ≤ w then 35 else if 20 ≤ w then 25 else 20

def allowance (w : Nat) := max (reserve w) (w+2)

theorem allowance_mono {a b : Nat} (h : a ≤ b) : allowance a ≤ allowance b := by
  have r : reserve a ≤ reserve b := by
    unfold reserve
    (repeat' split) <;> omega
  unfold allowance;omega

theorem allowance_low (w : Nat) : 20 ≤ allowance w ∧ w + 2 ≤ allowance w := by
  have r : 20 ≤ reserve w := by unfold reserve;(repeat' split) <;> omega
  unfold allowance;omega

theorem allowance_high (w : Nat) : allowance w ≤ max 50 (w+2) := by
  have r : reserve w ≤ 50 := by unfold reserve;(repeat' split) <;> omega
  unfold allowance;omega

/-- Weights of a pile of singletons and longer bars. -/
def can (w : Nat) := w%2 = 0 ∧
  (w=0 ∨ w=8 ∨ w=10 ∨ w=16 ∨ w=18 ∨ w=20 ∨ 24 ≤ w)
instance (w : Nat) : Decidable (can w) := by unfold can;infer_instance

theorem canAdd {a b : Nat} (x : can a) (y : can b) : can (a+b) := by
  unfold can at *
  obtain ⟨_,x⟩ := x
  obtain ⟨_,y⟩ := y
  constructor
  · omega
  · rcases x with rfl|rfl|rfl|rfl|rfl|rfl|h <;> omega

theorem canHidden {n w : Nat} {p : Row} (m : Pile n p w) : can w := by
  induction m with
  | nil => decide
  | cons _ _ ih => exact canAdd (by unfold cost; split <;> decide) ih

theorem canPack {n w : Nat} {p : Row} {f : Env} {ts : View} (m : Pack n f ts p w) :
    can w ∧ (w=0 ∨ gap ∈ ts) := by
  induction m with
  | nil => exact ⟨by decide,.inl rfl⟩
  | cons h _ ih =>
    cases h with
    | hole stack => exact ⟨canAdd (canHidden stack) ih.1,by simp⟩
    | named => exact ⟨by simpa using ih.1,by simp [ih.2]⟩

theorem canView (ts : View) : can (weight ts) := by
  induction ts with
  | nil => exact canHidden (.nil (n:=0))
  | cons t ts ih =>
    rw [weight_cons]
    apply canAdd _ ih
    cases t with
    | gap => decide
    | run _ _ => simp only [Tok.val];split <;> decide

def points : Row := [20,28,30,32,36,40,42,46]

theorem critical {u k b : Nat} (possible : can u) (enough : 20 + 5*k ≤ b)
    (rate : u + 2 + 5*k ≤ b) (danger : b < allowance u + 5*k) :
    u ∈ points ∧ u ≤ 46 ∧ b < u + 7 + 5*k := by
  simp only [points,mem_cons,not_mem_nil,or_false]
  unfold can at possible
  unfold allowance reserve at danger
  (repeat' split at danger) <;> omega

def shield (ts : View) (e : Edges) (cmd : Row) (k post : Nat) : Bool :=
  if 46 < post ∨ post + 5*k + 5 ≤ weight ts then true
  else points.all fun u =>
    let w := u-post
    if post ≤ u ∧ can w ∧ (w=0 ∨ gap ∈ ts) ∧ allowance (weight ts+w) < allowance u + 5*k
      then Trio.reserved ts e cmd k u w
    else true

theorem shielded {n k w bound : Nat} {ts us : View}
    {cmd p : Row} {f : Env} {e : Edges}
    (m : Pack n f ts p w) (ok : shield ts e cmd k (weight us))
    (le : allowance (weight ts+w) ≤ bound)
    (enough : 20 + 5*k ≤ bound) (rate : weight us + w + 2 + 5*k ≤ bound)
    (danger : ¬ allowance (weight us+w) + 5*k ≤ bound) :
    Trio.reserved ts e cmd k (weight us+w) w := by
  obtain ⟨hw,existsGap⟩ := canPack m
  obtain ⟨mem,small,lt⟩ := critical (canAdd (canView us) hw) enough rate (Nat.lt_of_not_ge danger)
  have miss : ¬ (46 < weight us ∨ weight us + 5*k + 5 ≤ weight ts) := by
    have := allowance_low (weight ts+w)
    omega
  rw [shield,if_neg miss] at ok
  have z := all_eq_true.mp ok (weight us+w) mem
  simp only [Nat.add_sub_cancel_left] at z
  rw [if_pos (show weight us ≤ weight us+w ∧ can w ∧ (w=0 ∨ gap ∈ ts) ∧
      allowance (weight ts+w) < allowance (weight us+w) + 5*k from
      ⟨by omega,hw,existsGap,by omega⟩)] at z
  exact z


namespace Endgame

def code : Mark → Nat
  | .dot i => i*3
  | .bar i b => i*3 + (if b then 2 else 1)

def findRoutes (u : Pattern) : Routes :=
  let value := Packed.endsdata.get (Packed.fingerprint (u.map code))
  let ws := Packed.routes (2*u.length) value
  ⟨ws.take u.length,ws.drop u.length⟩

def exactEnd (limit : Nat) (ts : View) (e : Edges) (cmd : Row) : Bool :=
  let u := arrange (seed ts) (order ts cmd)
  sequenceOK (ends ts) e u &&
    both limit (seed ts) u (findRoutes u)

def useEnd {n limit : Nat} {f : Env} {ts : View} {e : Edges} {cmd p : Row}
    (ok : exactEnd limit ts e cmd) (h : Pack n f ts p 0) (he : Holds n f e)
    (pm : p.Perm (range n)) : Script p (range n) limit := by
  obtain ⟨r,eq,v⟩ := pieces h (pm.nodup_iff.mpr nodup_range) rfl
  subst p
  let ks := order ts cmd
  let u := arrange (seed ts) ks
  have good : sequenceOK (ends ts) e u ∧
      both limit (seed ts) u (findRoutes u) :=
    Bool.and_eq_true _ _ |>.mp ok
  have pu := (script r (seed ts) ks).perm.symm.trans pm
  exact sortCycle _ good.2 pu (sequenceSound he (v.arrange ks) good.1)

end Endgame

/-- A plan with a small remainder must pay for four more flips, or
supply a certified direct finish from its own input. -/
def funded (ts : View) (e : Edges) (cmd : Row) : Bool :=
  match execute e ts cmd with
  | some (us,k) => decide (weight us < weight ts ∧ weight us + 5*k ≤ weight ts ∧
        10 ≤ weight us) &&
      ((decide (20 + 5*k ≤ allowance (weight ts)) ||
        Endgame.exactEnd (allowance (weight ts)/5) ts e cmd) &&
       shield ts e cmd k (weight us))
  | none => false

def endAllowance (ts : View) := allowance (weight ts) - weight ts
def settled (ts : View) (e : Edges) (last : Row) : Bool :=
  finish (endAllowance ts) ts e last || funded (strip ts) e last

/-- Recheck the terminal allowance at ordinary moves and at cycle closures. -/
def nextStates (s : State) (op : Op) : Option (List State) :=
  let ts := s.ts
  let e := s.e
  let z := s.z
  match op with
  | .pay cmd => if funded ts e cmd then some [] else none
  | .empty => if ts.isEmpty then some [] else none
  | .project cmd => some [⟨hide cmd ts,e,z⟩]
  | .peek i bot =>
    match ts.drop i with
    | gap::us =>
      if small ts z && old e z then some (inspected (ts.take i) us e z bot) else none
    | _ => none
  | .ask cmd last =>
    match execute e ts cmd with
    | some (run x b :: us,_) =>
      if small ts z && old e z && (ports ts).contains x && decide (x < z) &&
          (!onlyGaps us || settled ts ((x,b)::e) last) then some (choices ts e z x us) else none
    | _ => none

end Pancakes.Direct
