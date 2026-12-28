import rate.Execution
import rate.Scale

/-!
Run both schedules with the quantitative packing. The number of
components is charged to unmatched ends. Thus a preparation cost
linear in the number of packed rows still gives a small total error.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment
open Phases Incidences Assembly FinalSteps

variable {xs ys : Word} {h i N A W : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

theorem both_safe {l r : Nat} (t : Table cols i N l r (Rate.radius h)) :
    Sparse t.a (Rate.radius h) t.joins ∧ Sparse t.b (Rate.radius h) t.joins :=
  sparse_both t.count.1 t.count.2.1

structure Joint (xs ys : Word) (a : Roster red E h) (b : Roster blue F h)
    (base : Edges) (N : Nat) (cols : Columns) (i A : Nat) (fired : List Nat) where
  x : Trim a
  y : Trim b
  badX : Owners x fired
  badY : Owners y fired
  ends : Table cols i (N-x.saved.length-y.saved.length)
    (1+(x.separated y.lost).length) (1+(y.separated x.lost).length) (Rate.radius h)
  labels : Nat → Int
  input : x.Matching (connections labels ends.joins) ends.a ends.joins
  goal : y.Matching (connections labels ends.joins) ends.b ends.joins
  first : Rate.Present xs (x.lane y.lost (input.routing (both_safe ends).1 (Rate.reach h)))
    base y.saved ends.a ends.joins xs.length A
  second : Rate.Present ys (y.lane x.lost (goal.routing (both_safe ends).2 (Rate.reach h)))
    base x.saved ends.b ends.joins xs.length A

def factor (A : Nat) := 1000 + 2000*A

namespace Joint
variable (p : Joint xs ys a b base N cols i A fired)

noncomputable def redLane := p.x.lane p.y.lost (p.input.routing (both_safe p.ends).1 (Rate.reach h))
noncomputable def blueLane := p.y.lane p.x.lost (p.goal.routing (both_safe p.ends).2 (Rate.reach h))

def links := connections p.labels p.ends.joins
def left := 1+(p.x.separated p.y.lost).length
def right := 1+(p.y.separated p.x.lost).length
def wanted := target base p.y.saved p.x.saved p.links

theorem balance (room : 16*5^(Rate.radius h)*cols.length ≤ xs.length/h)
    (redSize : red.length + F.length + 1 = N) (blueSize : blue.length + E.length + 1 = N)
    (size : base.length + 2*N = 2*xs.length) :
    let gap := 6*(p.left+p.right) + delta cols i + xs.length/h
    p.redLane.paths.length + p.blueLane.paths.length ≤ gap ∧
    2*xs.length ≤ p.wanted.length + gap := by
  have bound : 2*N ≤ 2*p.x.saved.length + 2*p.y.saved.length + 2*p.links.length +
      6*(p.left+p.right) + delta cols i + xs.length/h := by
    have := p.ends.count.2.2
    rw [links,connections,List.length_map,left,right]
    omega
  have redVisits := p.redLane.paid
  have blueVisits := p.blueLane.paid
  rw [List.length_append] at redVisits blueVisits
  have x : p.redLane.paths.length + p.links.length + p.x.saved.length = p.redLane.visits :=
    p.redLane.path_count
  have y : p.blueLane.paths.length + p.links.length + p.y.saved.length = p.blueLane.visits :=
    p.blueLane.path_count
  have := p.x.stock_size
  have := p.y.stock_size
  simp only [wanted,target,List.length_append,both_length]
  constructor <;> omega

private theorem overhead {q d e c u v : Nat}
    (starts : c ≤ 51*q+8*e) (count : u+v ≤ 6*c+d+q) (budget : factor A ≤ W) :
    10*c + 21*q + d + 4*e + 4*A*(u+3*q) + 4*A*(v+3*q) ≤ W*(q+e+d) := by
  have cap : u+3*q+(v+3*q) ≤ 313*(q+e+d) := by omega
  have big := Nat.mul_le_mul_right (q+e+d) budget
  rw [factor,Nat.add_mul,Nat.mul_assoc 2000] at big
  have pay := Nat.mul_le_mul_left A cap
  rw [Nat.mul_add,Nat.mul_left_comm A 313] at pay
  rw [Nat.mul_assoc 4 A,Nat.mul_assoc 4 A]
  omega

theorem sufficient (budget : factor A ≤ W)
    (room : 16*5^(Rate.radius h)*cols.length ≤ xs.length/h)
    (first : a.initial.length + 1 ≤ 48*(xs.length/h)) (second : b.initial.length ≤ 2)
    (ndX : (red.flatMap ports).Nodup) (ndY : (blue.flatMap ports).Nodup)
    (redSize : red.length + F.length + 1 = N) (blueSize : blue.length + E.length + 1 = N)
    (size : base.length + 2*N = 2*xs.length) :
    let q := xs.length/h
    let r := W*(q+fired.length+delta cols i)
    let extra := 2*A*(p.redLane.paths.length+3*q) + 2*A*(p.blueLane.paths.length+3*q)
    p.left+p.right + 2*q + p.x.lost.length + p.y.lost.length + extra ≤ r ∧
    2*xs.length + 4*(p.left+p.right) + 20*q + 2*extra ≤ p.wanted.length + r := by
  obtain ⟨ta⟩ := p.badX.tickets ndX
  obtain ⟨tb⟩ := p.badY.tickets ndY
  have := ta.cost
  have := tb.cost
  have := p.x.lost_le
  have := p.y.lost_le
  have starts : p.left+p.right ≤ 51*(xs.length/h) + 8*fired.length := by
    rw [left,right,p.x.starts,p.y.starts]
    omega
  obtain ⟨count,missing⟩ := p.balance room redSize blueSize size
  have h := overhead starts count budget
  rw [Nat.mul_assoc 4 A,Nat.mul_assoc 4 A] at h
  simp only [Nat.mul_assoc 2 A]
  constructor <;> omega

include p

theorem sort (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 0 < h)
    (l : (bonds xs).Perm (base ++ both F ++ both red))
    (r : (bonds ys).Perm (base ++ both E ++ both blue))
    (budget : factor A ≤ W)
    (room : 16*5^(Rate.radius h)*cols.length ≤ xs.length/h)
    (first : a.initial.length + 1 ≤ 48*(xs.length/h)) (second : b.initial.length ≤ 2)
    (ndX : (red.flatMap ports).Nodup) (ndY : (blue.flatMap ports).Nodup)
    (redSize : red.length + F.length + 1 = N) (blueSize : blue.length + E.length + 1 = N)
    (size : base.length + 2*N = 2*xs.length) :
    ∃ m, Path xs ys m ∧ m + E.length + F.length ≤
      2*N + 3*(W*(xs.length/h + fired.length + delta cols i)) := by
  have sx := p.x.stock_size
  have sy := p.y.stock_size
  obtain ⟨s,t,dx,ex,px,cx,lx,bx⟩ :=
    execute p.redLane (p.y.supply l) hp (by rw [List.length_append]; omega)
      (both_safe p.ends).1 (Nat.le_refl _) p.first
  obtain ⟨s',t',dy,ey,py,cy,ly,by'⟩ :=
    execute p.blueLane (p.x.supply r) hp (by rw [List.length_append]; omega)
      (both_safe p.ends).2 (Nat.le_refl _) p.second
  have firstBal : (bonds s ++ dx).Perm (p.wanted ++ ex) := bx
  have secondBal : (bonds s' ++ dy).Perm (p.wanted ++ ey) := by
    refine by'.trans (List.Perm.append_right _ ?_)
    change (target base p.x.saved p.y.saved p.links).Perm (target base p.y.saved p.x.saved p.links)
    rw [target,target,List.append_assoc base,List.append_assoc base (both p.y.saved)]
    exact (List.perm_append_comm.append_left _).append_right _
  obtain ⟨time,damage⟩ := p.sufficient budget room first second ndX ndY redSize blueSize size
  have left : 1+p.redLane.splits.length = p.left := rfl
  have right : 1+p.blueLane.splits.length = p.right := rfl
  rw [List.length_append,Nat.mul_assoc 2 A] at cx cy
  rw [Nat.mul_assoc 4 A] at lx ly
  simp only [Nat.mul_assoc 2 A] at time damage
  have between := Ledger.finish (k := W*(xs.length/h + fired.length + delta cols i))
    v u labels px py firstBal secondBal (by omega)
  obtain ⟨z,connect,cost⟩ := between.route
  exact ⟨_,(px.trans connect).trans py.reverse,by omega⟩

end Joint

end BurntLimit.Rate
