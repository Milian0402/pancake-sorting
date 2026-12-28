import rate.Universal

/-!
Project the symbolic execution of a row to the visit indices and
the free gaps between its bands. A successful run only needs to
identify the next mark. Its direction is already checked by Run.
This lets the gap action be compared across unrelated physical rows.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

namespace BandCode
open Batching.Token

variable {xs ys row : Word} {bs cs : List Band} {h i j : Nat} {t u : Tape} {out : Int → Int}

abbrev Symbol := Sum Nat Int
abbrev Script := List Symbol

def turnSymbol : Symbol → Symbol
  | .inl x => .inl x
  | .inr z => .inr (-z)

def rev (s : Script) := s.reverse.map turnSymbol

def strip (idx : Nat → Nat) (t : Tape) : Script :=
  t.flatMap (fun x => match x with
    | item _ => []
    | mark z => [.inl (idx z.natAbs)]
    | Token.gap z => [.inr z])

def visits (s : Script) := s.filterMap Sum.getLeft?
def free (s : Script) := s.filterMap Sum.getRight?

variable (idx : Nat → Nat)
theorem strip_rev (t : Tape) : strip idx (over t) = rev (strip idx t) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [over_cons,show strip idx (over t ++ [invert a]) =
      strip idx (over t) ++ strip idx [invert a] from List.flatMap_append,ih]
    cases a <;> simp [rev,strip,invert,turnSymbol]

theorem strip_free (t : Tape) : free (strip idx t) = gaps t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp [free,strip,gaps] at ih ⊢ <;> assumption

theorem rev_visits (s : Script) : visits (rev s) = (visits s).reverse := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a <;> simp [visits,rev,turnSymbol] at ih ⊢ <;> assumption

inductive Trace : List Nat → Script → Script → Prop
  | stop {s : Script} (empty : visits s = []) : Trace [] s s
  | step {x : Nat} {xs : List Nat} {p s q : Script} (tail : Trace xs (rev p ++ s) q) :
      Trace (x::xs) (p ++ .inl x :: s) q

theorem erase (p : Run out row t u) :
    Trace ((row.map Int.natAbs).map idx) (strip idx t) (strip idx u) := by
  induction p with
  | @done t empty =>
    apply Trace.stop
    suffices visits (strip idx t) = ((marks t).map Int.natAbs).map idx by simp [this,empty]
    clear empty
    induction t with
    | nil => rfl
    | cons a t ih => cases a <;> simp [marks,strip,visits] at ih ⊢ <;> assumption
  | @next x w p s q _ _ _ ih =>
    rw [show strip idx (over p ++ s) = strip idx (over p) ++ strip idx s from
      List.flatMap_append,strip_rev] at ih
    rw [show strip idx (p ++ mark x :: s) =
      strip idx p ++ Sum.inl (idx x.natAbs) :: strip idx s from List.flatMap_append]
    exact .step ih

variable {p q s z : Script} {xs : List Nat}

theorem Trace.count (a : Trace xs s q) : (visits s).Perm xs := by
  induction a with
  | stop e => rw [e]
  | @step i xs p s q t ih =>
    rw [show visits (rev p ++ s) = visits (rev p) ++ visits s from List.filterMap_append,
      rev_visits] at ih
    rw [show visits (p ++ Sum.inl i :: s) =
      visits p ++ i :: visits s from List.filterMap_append]
    exact List.perm_middle.trans (.cons _ (((List.reverse_perm _).symm.append_right _).trans ih))

local instance : BEq (Nat ⊕ Int) := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq (Nat ⊕ Int) where
  rfl := by intro x; exact decide_eq_true rfl
  eq_of_beq := of_decide_eq_true

theorem Trace.unique (a : Trace xs s p) (b : Trace xs s q) (nd : xs.Nodup) : p = q := by
  induction a generalizing q with
  | stop => cases b; rfl
  | @step i xs u v p a ih =>
    generalize eq : u ++ Sum.inl i :: v = l at b
    cases b with
    | @step _ _ w t q f =>
      have first {u v q : Script} (run : Trace xs (rev u ++ v) q) :
          (u ++ Sum.inl i :: v).idxOf (Sum.inl i) = u.length := by
        have miss : Sum.inl i ∉ u := by
          intro m
          have seen : i ∈ visits u := List.mem_filterMap.mpr ⟨_,m,rfl⟩
          apply (List.nodup_cons.mp nd).1
          apply run.count.subset
          rw [show visits (rev u ++ v) = visits (rev u) ++ visits v from List.filterMap_append,
            rev_visits]
          exact List.mem_append_left _ (List.mem_reverse.mpr seen)
        rw [List.idxOf_append,if_neg miss,List.idxOf_cons_self,Nat.zero_add]
      have size := first a
      rw [eq,first f] at size
      obtain ⟨rfl,same⟩ := List.append_inj eq size.symm
      obtain rfl := (List.cons.inj same).2
      exact ih f (List.nodup_cons.mp nd).2

end BandCode
end BurntLimit.Rate
