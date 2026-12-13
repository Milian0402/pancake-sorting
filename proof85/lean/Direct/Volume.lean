import Direct.Count

/-!
Charge one unit of space for a singleton and two for both ends of a
longer run. Reversals preserve space and joins never increase it. In
units of the old weight, space is the weight plus six per bar.
-/
namespace Pancakes.Direct.Boost
open List Tok

variable {ts us : View} {e : Edges} {k : Nat}

def volume (ts : View) := weight ts + 6*big ts

@[simp] theorem volume_app (ts us : View) : volume (ts++us) = volume ts + volume us := by
  simp [volume,big];omega

@[simp] theorem volume_turn (ts : View) : volume (turnV ts) = volume ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have eq : turnV (t::ts) = turnV ts ++ [t.rev] := by simp [turnV]
    rw [eq,volume_app,ih]
    cases t <;> simp [volume,bigToken,Tok.val,Tok.rev,eq_comm] <;> omega

theorem volume_arith (ts : View) :
    10*big ts ≤ weight ts ∧ ∃ j, volume ts = 8*j := by
  induction ts with
  | nil => exact ⟨Nat.le_refl _,0,rfl⟩
  | cons t ts ih =>
    obtain ⟨le,i,h⟩ := ih
    unfold volume at *
    cases t with
    | gap =>
      simp [bigToken,Tok.val]
      exact ⟨le,i,h⟩
    | run a b =>
      simp [bigToken,Tok.val]
      split
      · exact ⟨by omega,i+1,by omega⟩
      · exact ⟨by omega,i+2,by omega⟩

theorem volume_join (a b c d : Nat) (tail : View) :
    volume (run a d::tail) ≤ volume (run a b::run c d::tail) := by
  simp [volume,bigToken,Tok.val]
  (repeat' split) <;> omega

theorem volume_execute (word : Row) (ok : execute e ts word = some (us,k)) :
    volume us ≤ volume ts := by
  induction word generalizing ts k with
  | nil =>
    simp [execute] at ok
    simp [ok.1]
  | cons c word ih =>
    have eq := volume_app (ts.take (c/2)) (ts.drop (c/2))
    rw [take_append_drop] at eq
    rw [execute] at ok
    split at ok
    · simp only [Option.map_eq_some_iff] at ok
      obtain ⟨⟨t,m⟩,ht,hk⟩ := ok
      simp only [Prod.mk.injEq] at hk
      obtain ⟨rfl,rfl⟩ := hk
      simpa [eq] using ih ht
    · split at ok
      · rename_i a b d g more h
        split at ok
        · have step := ih ok
          rw [volume_app] at step
          rw [eq,h]
          exact Nat.le_trans step (Nat.add_le_add_left (volume_join a b d g more) _)
        · contradiction
      · contradiction

/-- The divisibility condition rules out seven new bars when nine
flips save exactly one fifth. The other tight case has six bars and
seven flips. The inequalities count marked labels in eighths. -/
theorem local_volume (initial : Bool) (ts us : View) (k : Nat)
    (clr : big ts = 0) (vol : volume us ≤ volume ts)
    (turns : k ≤ if initial then 10 else 9)
    (paid : weight us + 5*k + (if initial then 6 else 1) ≤ weight ts) :
    let extra := weight ts - (weight us + 5*k + if initial then 6 else 1)
    big us ≤ (if initial then 8 else 6) + 6*extra ∧
    weight ts + 10*big us ≤ weight us + (if initial then 136 else 96) + 96*extra := by
  obtain ⟨_,i,h⟩ := volume_arith ts
  obtain ⟨_,j,h'⟩ := volume_arith us
  unfold volume at *
  have gap : j ≤ i := by omega
  by_cases eq : i = j
  · subst i
    cases initial <;> simp only [Bool.false_eq_true,if_false,if_true] at *
    · by_cases hi : 7 ≤ big us
      · by_cases edge : big us = 7 <;> omega
      · omega
    · by_cases hi : 9 ≤ big us <;> omega
  by_cases eq' : i = j+1
  · rw [eq'] at h
    cases initial <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega
  cases initial <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega

end Pancakes.Direct.Boost
