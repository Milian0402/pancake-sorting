import Rosters
import Ends

/-!
Two-sided payment. The visit count, directed losses and final sorting
cost are conclusions. All estimates use the same pair of schedules.
The constants multiplying n/h and the actual clock losses are independent
of the arity, coloring, number of types, and radius of the join test.
-/
namespace BurntLimit.Payment
open Centers.Projection Ledger Splices Tally

variable {xs ys : Word} {h n N i g R L : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

/-- A rejected job identifies its visits. A rejected target row may
identify two visits with one tag, using the two different values of
the low bit. Tags need only be injective within one side. -/
structure Tagged (rows : Chain) (fired : List Nat) where
  tag : Int → Nat
  once : (rows.flatten.map tag).Nodup
  matchTag : ∀ x ∈ rows.flatten, tag x / 2 ∈ fired

theorem Tagged.cost {rows : Chain} (t : Tagged rows fired) :
    rows.flatten.length ≤ 2*fired.length := by
  let slots := fun i : Nat => [2*i,2*i+1]
  have size (xs : List Nat) : (xs.flatMap slots).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp [slots]
      omega
  rw [← size,← List.length_map (f := t.tag)]
  apply Tiles.Branches.length_le t.once
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  exact List.mem_flatMap.mpr ⟨_,t.matchTag _ hx,by simp [slots];omega⟩

/-- Frame coordinates of the accepted joins in the physical stacks. -/
def connections (labels : Nat → Int) (js : Pairing.History) : Edges :=
  js.map (fun x => (-labels x.1,labels x.2))

structure Pair (xs ys : Word) (a : Roster red E h) (b : Roster blue F h)
    (N : Nat) (cols : Columns) (i g R L : Nat) (fired : List Nat) where
  x : Trim a
  y : Trim b
  badX : Tagged x.gone fired
  badY : Tagged y.gone fired
  ends : Table cols i (N-x.saved.length-y.saved.length)
    (1+(x.separated y.lost).length) (1+(y.separated x.lost).length) g
  labels : Nat → Int
  input : x.Routing (connections labels ends.joins)
  goal : y.Routing (connections labels ends.joins)
  readyX : CanRun xs (x.lane y.lost input) xs.length R L
  readyY : CanRun ys (y.lane x.lost goal) xs.length R L

namespace Pair

variable (p : Pair xs ys a b N cols i g R L fired)

def links := connections p.labels p.ends.joins
def left := 1+(p.x.separated p.y.lost).length
def right := 1+(p.y.separated p.x.lost).length

theorem starts (first : a.initial.length + 1 ≤ 48*(xs.length/h))
    (second : b.initial.length ≤ 2) :
    p.left + p.right ≤ 51*(xs.length/h) + 8*fired.length := by
  have := p.badX.cost
  have := p.badY.cost
  have := p.x.lost_le
  have := p.y.lost_le
  rw [left,right,p.x.starts,p.y.starts]
  omega

theorem count (room : 16*5^g*cols.length ≤ xs.length / h) :
    2*N ≤ 2*p.x.saved.length + 2*p.y.saved.length + 2*p.links.length +
      6*(p.left+p.right) + delta cols i + xs.length/h := by
  have h := p.ends.count.2.2
  rw [links,connections,List.length_map,left,right]
  omega

def wanted (base : Edges) := target base p.y.saved p.x.saved p.links

theorem target_size (room : 16*5^g*cols.length ≤ xs.length / h)
    (size : base.length + 2*N = 2*xs.length) :
    2*xs.length ≤ (p.wanted base).length + 6*(p.left+p.right) + delta cols i + xs.length/h := by
  have := p.count room
  simp only [wanted,target,List.length_append,both_length]
  omega

theorem input_walk (hp : 0 < h) (large : Runs.cutoff h R L ≤ xs.length)
    (inv : (bonds xs).Perm (base ++ both F ++ both red))
    (size : red.length + F.length + 1 = N) (small : N ≤ xs.length) :
    ∃ (dst : Word) (time : Nat) (damage extra : Edges), Path xs dst time ∧
      time + F.length ≤ N + p.left + 3*(xs.length/h) + p.y.lost.length ∧
      damage.length ≤ 4*p.left + 14*(xs.length/h) ∧
      (bonds dst ++ damage).Perm (p.wanted base ++ extra) := by
  have len := p.y.stock_size
  obtain ⟨dst,t,d,e,walk,cost,lost,bal⟩ :=
    (p.x.lane p.y.lost p.input).execute (p.y.supply inv) hp hp large
      (by rw [List.length_append]; omega) p.readyX
  rw [List.length_append] at cost
  change t ≤ red.length + p.y.lost.length + 2 + (p.x.separated p.y.lost).length + _ at cost
  exact ⟨dst,t,d,e,walk,by unfold left; omega,lost,bal⟩

theorem goal_walk (hp : 0 < h) (large : Runs.cutoff h R L ≤ xs.length)
    (inv : (bonds ys).Perm (base ++ both E ++ both blue))
    (size : blue.length + E.length + 1 = N) (small : N ≤ xs.length) :
    ∃ (dst : Word) (time : Nat) (damage extra : Edges), Path ys dst time ∧
      time + E.length ≤ N + p.right + 3*(xs.length/h) + p.x.lost.length ∧
      damage.length ≤ 4*p.right + 14*(xs.length/h) ∧
      (bonds dst ++ damage).Perm (p.wanted base ++ extra) := by
  have len := p.x.stock_size
  obtain ⟨dst,t,d,e,walk,cost,lost,bal⟩ :=
    (p.y.lane p.x.lost p.goal).execute (p.x.supply inv) hp hp large
      (by rw [List.length_append]; omega) p.readyY
  rw [List.length_append] at cost
  change t ≤ blue.length + p.x.lost.length + 2 + (p.y.separated p.x.lost).length + _ at cost
  refine ⟨dst,t,d,e,walk,by unfold right; omega,lost,bal.trans ?_⟩
  apply List.Perm.append_right
  change (target base p.x.saved p.y.saved p.links).Perm (target base p.y.saved p.x.saved p.links)
  rw [target,target,List.append_assoc base,List.append_assoc base (both p.y.saved)]
  exact (List.perm_append_comm.append_left _).append_right _

/-- Both walks, with a single common ledger. Each side pays for its
own rearrangements and the contacts discarded by its partner. -/
theorem walks (hp : 0 < h) (large : Runs.cutoff h R L ≤ xs.length)
    (room : 16*5^g*cols.length ≤ xs.length / h)
    (first : a.initial.length + 1 ≤ 48*(xs.length/h)) (second : b.initial.length ≤ 2)
    (l : (bonds xs).Perm (base ++ both F ++ both red))
    (r : (bonds ys).Perm (base ++ both E ++ both blue))
    (redSize : red.length + F.length + 1 = N) (blueSize : blue.length + E.length + 1 = N)
    (size : base.length + 2*N = 2*xs.length) :
    ∃ (s t : Word) (i₀ j₀ : Nat) (dx dy ex ey : Edges),
      Path xs s i₀ ∧ Path ys t j₀ ∧
      (bonds s ++ dx).Perm (p.wanted base ++ ex) ∧
      (bonds t ++ dy).Perm (p.wanted base ++ ey) ∧
      i₀ + j₀ + E.length + F.length ≤ 2*N + 57*(xs.length/h) + 12*fired.length ∧
      dx.length + dy.length + 6*(p.left+p.right) + delta cols i + 16*5^g*cols.length ≤
        539*(xs.length/h) + 80*fired.length + delta cols i ∧
      2*xs.length + dx.length + dy.length ≤ (p.wanted base).length +
        539*(xs.length/h) + 80*fired.length + delta cols i := by
  obtain ⟨s,x,dx,ex,px,cx,lx,bx⟩ := p.input_walk hp large l redSize (by omega)
  obtain ⟨t,y,dy,ey,py,cy,ly,by'⟩ := p.goal_walk hp large r blueSize (by omega)
  have := p.starts first second
  have := p.target_size room size
  have := p.badX.cost
  have := p.badY.cost
  have := p.x.lost_le
  have := p.y.lost_le
  exact ⟨s,t,x,y,dx,dy,ex,ey,px,py,bx,by',by omega,by omega,by omega⟩

/-- The two payment inequalities on actual walks. The second includes
two ends per starting piece plus four units of discrepancy per piece,
and pays for distance rejections using the full number of columns. -/
theorem budget {W loss : Nat} (uniform : 270 ≤ W) (fired_le : fired.length ≤ loss) (hp : 0 < h) (large : Runs.cutoff h R L ≤ xs.length)
    (room : 16*5^g*cols.length ≤ xs.length / h)
    (first : a.initial.length + 1 ≤ 48*(xs.length/h)) (second : b.initial.length ≤ 2)
    (l : (bonds xs).Perm (base ++ both F ++ both red))
    (r : (bonds ys).Perm (base ++ both E ++ both blue))
    (redSize : red.length + F.length + 1 = N) (blueSize : blue.length + E.length + 1 = N)
    (size : base.length + 2*N = 2*xs.length) :
    ∃ (s t : Word) (i₀ j₀ : Nat) (dx dy ex ey : Edges),
      Path xs s i₀ ∧ Path ys t j₀ ∧
      (bonds s ++ dx).Perm (p.wanted base ++ ex) ∧
      (bonds t ++ dy).Perm (p.wanted base ++ ey) ∧

      i₀ + j₀ + E.length + F.length ≤ 2*N + W*(xs.length/h + loss + delta cols i) ∧
      dx.length + dy.length + 6*(p.left+p.right) + delta cols i + 16*5^g*cols.length ≤
        2*(W*(xs.length/h + loss + delta cols i)) ∧
      2*xs.length + dx.length + dy.length ≤ (p.wanted base).length +
        2*(W*(xs.length/h + loss + delta cols i)) := by
  obtain ⟨s,t,x,y,dx,dy,ex,ey,px,py,bx,by',time,charges,missing⟩ :=
    p.walks hp large room first second l r redSize blueSize size
  have := Nat.mul_le_mul_right (xs.length/h + loss + delta cols i) uniform
  exact ⟨s,t,x,y,dx,dy,ex,ey,px,py,bx,by',by omega,by omega,by omega⟩

include p

/-- Signed joining estimate with all leading error constants explicit. -/
theorem sort (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (hp : 0 < h) (large : Runs.cutoff h R L ≤ xs.length)
    (room : 16*5^g*cols.length ≤ xs.length / h)
    (first : a.initial.length + 1 ≤ 48*(xs.length/h)) (second : b.initial.length ≤ 2)
    (l : (bonds xs).Perm (base ++ both F ++ both red))
    (r : (bonds ys).Perm (base ++ both E ++ both blue))
    (redSize : red.length + F.length + 1 = N) (blueSize : blue.length + E.length + 1 = N)
    (size : base.length + 2*N = 2*xs.length) :
    ∃ m, Path xs ys m ∧ m + E.length + F.length ≤
      2*N + 597*(xs.length/h) + 92*fired.length + 2*delta cols i := by
  obtain ⟨s,t,x,y,dx,dy,ex,ey,px,py,bx,by',time,_,loss⟩ :=
    p.walks hp large room first second l r redSize blueSize size
  have between := Ledger.finish (k := 270*(xs.length/h) + 40*fired.length + delta cols i)
    v u labels px py bx by' (by omega)
  obtain ⟨z,connect,cost⟩ := between.route
  exact ⟨_,(px.trans connect).trans py.reverse,by omega⟩

end Pair

end BurntLimit.Payment
