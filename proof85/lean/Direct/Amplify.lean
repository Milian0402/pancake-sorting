import Direct.Guarded
import Direct.Run

/-!
Repeat the local strategy until the ordinary traversal is affordable.
A new bar prevents at most one possible origin per prediction slot. We also
exclude each label already in a bar from serving as the origin. A
round that saves more than one unit can pay for extra exclusions.
-/
namespace Pancakes.Direct.Boost
open List Tok

variable {a : Net} {p q l r marks u v : Row} {n i j k x y z : Nat}
    {ts us vs : View} {e : Edges} {count : Nat} {w : Tally}

def span (count : Nat) := 6*(count+1)
def toll (count : Nat) := 8*span count
def firstCost (count : Nat) := 8*(8*count+9)

theorem charge (count : Nat) (hc : 2 ≤ count) (initial : Bool) (w u : Tally)
    (extra : Nat) (growth : u.bars ≤ w.bars + (if initial then 8 else 6) + 6*extra ∧
    w.w + 10*u.bars ≤ u.w + 10*w.bars + (if initial then 136 else 96) + 96*extra) :
    risk count u + w.w ≤ risk count w + u.w + toll count * extra +
      (if initial then firstCost count else toll count) := by
  obtain ⟨c,rfl⟩ : ∃ c, count=c+1 := ⟨count-1,by omega⟩
  have b := Nat.mul_le_mul_left c growth.1
  cases initial <;>
    simp [span,toll,risk,firstCost,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,
      Nat.mul_comm c 6,Nat.mul_comm c 8,Nat.mul_left_comm c 6] at * <;> omega

/-- `budget` is in fifths of a flip. `r` bounds the remaining number
of rounds. The inequality `near` reserves space for every round still
required, including the current one. -/
def amplify (strategy : Shield.Strategy count)
    (prog : Program) (pc : Nat) (ok : Booked prog (entry prog root pc) pc)
    (hn : 3 ≤ n) (hc : 2 ≤ count) (r budget : Nat)
    {p : Row} {w : Tally} (pm : p.Perm (range n)) (pile : Blocks n p w)
    (reserve : 50 + 45*r ≤ budget)
    (near : r = 0 ∨ risk count w + toll count*r < w.w + toll count)
    (credit : w.w + 2 ≤ budget + r) :
    Script p (range n) (budget/5) := by
  if afford : w.w + 2 ≤ budget then
    exact (traverse prog pc ok pm pile.ordinary).loosen (by have := allowance_high w.w;omega)
  else
    cases r with
    | zero => omega
    | succ r =>
      have near := near.resolve_left (by omega)
      rw [Nat.mul_succ] at near
      let panel := Shield.cover strategy.atlas pile pm (l:=[]) rfl
      have enough : risk (strategy.atlas.slots+1) w < w.w := by
        rw [strategy.size]
        omega
      obtain ⟨q,k,u,g,next,limit,drop,growth⟩ :=
        Shield.improve strategy pm hn panel enough
      change k ≤ 9 at limit
      change u.w + 5*k + 1 ≤ w.w at drop
      let h := w.w - (u.w + 5*k + 1)
      have spent := charge count hc false w u h growth
      have room : r-h = 0 ∨ risk count u + toll count*(r-h) < u.w + toll count := by
        by_cases short : r ≤ h
        · exact .inl (by omega)
        have eq : toll count*r = toll count*(r-h) + toll count*h := by
          rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
        simp only [Bool.false_eq_true,if_false] at spent
        omega
      have le : r-h ≤ r := Nat.sub_le ..
      let tail := amplify strategy prog pc ok hn hc (r-h) (budget-5*k)
        (g.perm.symm.trans pm) next (by omega) room (by unfold h;omega)
      exact (g.seq tail).loosen (by omega)
termination_by r
decreasing_by omega

/-- The opening uses at most ten turns and saves at least six units.
For an atlas with C−1 slots, it excludes at most 8(C−1)+17 origins if
it saves exactly six. Each subsequent unit costs at most 6(C−1)+12. -/
def rounds (count n : Nat) := (n - 2*count - 4)/span count
def improved (count n : Nat) := (8*n - 4 - rounds count n)/5

theorem rounds_fit (count n : Nat) (hc : 2 ≤ count) (hn : 13 ≤ n) :
    (rounds count n = 0 ∨ firstCost count + toll count*rounds count n < 8*n + toll count)
    ∧ 46 * rounds count n + 104 ≤ 8*n := by
  have lo : span count * rounds count n ≤ n - 2*count - 4 := Nat.mul_div_le _ _
  have small := Nat.mul_le_mul_right (rounds count n) (show 18 ≤ span count by unfold span;omega)
  rw [toll, Nat.mul_assoc]
  unfold firstCost
  have eq : span count = 6*(count+1) := rfl
  omega

def assured {size : Nat} (opener : Strategy true size) (strategy : Shield.Strategy count)
    (prog : Program) (pc : Nat) (ok : Booked prog (entry prog root pc) pc)
    (hn : 13 ≤ n) (hc : 2 ≤ count) (pm : p.Perm (range n)) :
    Script p (range n) (improved count n) := by
  obtain ⟨few,low⟩ := rounds_fit count n hc hn
  obtain ⟨q,k,u,g,next,limit,drop,growth⟩ := debut opener.net opener.prog opener.pc opener.ok pm (by omega)
  change k ≤ 10 at limit
  change u.w + 5*k + 6 ≤ 8*n at drop
  let h := 8*n - (u.w + 5*k + 6)
  have spent := charge count hc true (single n) u h growth
  have room : rounds count n-h = 0 ∨
      risk count u + toll count*(rounds count n-h) < u.w + toll count := by
    by_cases short : rounds count n ≤ h
    · exact .inl (by omega)
    have eq : toll count*rounds count n = toll count*(rounds count n-h) + toll count*h := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    have empty : risk count (single n) = 0 := by simp [risk,single]
    rw [empty] at spent
    simp only [single,if_true] at spent
    omega
  let tail := amplify strategy prog pc ok (by omega) hc (rounds count n-h)
    (8*n-4-rounds count n-5*k) (g.perm.symm.trans pm) next
    (by omega) room (by unfold h;omega)
  exact (g.seq tail).loosen (by unfold improved;omega)

#print axioms assured

end Pancakes.Direct.Boost
