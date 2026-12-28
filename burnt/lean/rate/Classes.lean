import rate.Polarity

/-!
Project the common clock onto the time of each walk. A join can only
link ends with the same full reading. The same projected time is
therefore carried by all visits of a block, including across seams.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

namespace Classes
open Readings Clocks Supports
variable {xs ys : Word} {h i N : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {x : Trim a} {y : Trim b} {ds la lb : Word}
    {J K : Nat} {keys : List Balance.Key} {es : List End} {ws : List Wheel}
    {c : Int → Nat} {out : Int → Int} {row : Word} {hs : History}

def Same (c : Int → Nat) (es : Edges) :=
  ∀ e ∈ es, c (-e.1) = c e.2

theorem Same.both (hc : Same c E) : Same c (Tally.both E) := by
  intro e m
  obtain ⟨p,hp,u⟩ := List.mem_flatMap.mp m
  rcases List.mem_cons.mp u with rfl|u
  · exact hc _ hp
  · rw [List.mem_singleton.mp u]
    simpa using (hc _ hp).symm

theorem Same.project (hc : Same c E) (f : Nat → Nat) : Same (f ∘ c) E :=
  fun _ m => congrArg f (hc _ m)

theorem Same.split (hc : Same c (red ++ E)) (x : Trim a) :
    Same c (cuts a x) ∧ Same c (contacts a x) := by
  constructor
  · intro e me
    have old := (x.inventory []).subset (List.mem_append_left _ me)
    rw [List.append_nil] at old
    exact hc.both _ (by rw [both_append];exact List.mem_append_left _ old)
  · intro e me
    have inside : e ∈ Tally.both x.saved := by
      rw [Trim.saved,(made_all _ _).1]
      exact me
    exact hc.both _ (by rw [both_append];exact List.mem_append_right _ (x.stock.subset
      (List.mem_append_left _ inside)))

private theorem common_cell {r : Roles} {ob : Avoid} {cs : List (List Nat)}
    (p : Built r ob cs hs) {e : Nat × Nat} (m : e ∈ hs) :
    ∃ cell ∈ cs, e.1 ∈ cell ∧ e.2 ∈ cell := by
  induction p with
  | nil => contradiction
  | step _ u t z _ _ ih =>
    rcases List.mem_cons.mp m with rfl|v
    · exact ⟨_,u,t,z⟩
    exact ih v

def Stamped (data : Records x y ds J K keys ws es i) (c : Int → Nat)
    (project : Cell → Nat) : Prop :=
  ∀ j v, (j,v) ∈ data.ts → c (label ds j) = project (tick (atTrial ws i) v)

theorem links (data : Records x y ds J K keys ws es i) (unique : keys.Nodup)
    (gear : Hardware xs ys x y N la lb ds) {project : Cell → Nat}
    (stamp : Stamped data c project) :
    Same c (connections (label ds) (data.table gear unique).joins) := by
  intro e m
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
  obtain ⟨l,ml,left,right⟩ := common_cell (data.table gear unique).count.1 hj
  obtain ⟨bin',mem,rfl⟩ := List.mem_map.mp ml
  obtain ⟨cell,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨u,mu,eu⟩ := mem_bin.mp (List.mem_filter.mp left).1
  obtain ⟨v,mv,ev⟩ := mem_bin.mp (List.mem_filter.mp right).1
  change c (- -label ds j.1) = c (label ds j.2)
  rw [Int.neg_neg,stamp _ _ mu,stamp _ _ mv,eu,ev]

theorem uniform (op : Same c (openings out row)) (ins : Same c (internal out row)) :
    ∀ z ∈ labelsOf (openings out row), c z = c (entry out row) := by
  induction row with
  | nil => simp [labelsOf,openings]
  | cons x xs ih =>
    have head : c (-out x) = c (-out (-x)) :=
      op (out x,-out (-x)) (by simp [openings,bond])
    intro z m
    rw [labelsOf,openings,List.flatMap_cons,List.map_append] at m
    change c z = c (-out (-x))
    rcases List.mem_append.mp m with first|rest
    · simp [bond] at first
      rcases first with rfl|rfl
      · exact head
      · rfl
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have join : c (-out x) = c (-out (-y)) :=
        ins (out x,-out (-y)) (by simp [internal,joins,bond])
      have via := ih (fun _ me => op _ (List.mem_append_right (bond (out x) (-out (-x))) me))
        (fun _ me => ins _ (by rw [internal,joins];exact List.mem_append_right _ me)) _ rest
      exact via.trans (join.symm.trans head)

def assign (out : Int → Int) (bs : Group) (c : Int → Nat) (j : Nat) :=
  if hj : j < bs.length then c (entry out bs[j].flatten) else 0

def Numbered (out : Int → Int) (bs : Group) (h : Nat) (c : Int → Nat) : Prop :=
  (∀ j < bs.length, assign out bs c j < numClasses h) ∧
    ∀ j, ∀ hj : j < bs.length, ∀ z ∈ slotsOf out bs[j], c z = assign out bs c j

theorem numbered {gs : List Group}
    {d : x.Routing (connections (label ds) hs)}
    (time : Same c (red ++ E))
    (joined : Same c (connections (label ds) hs))
    (cap : ∀ z, c z < numClasses h)
    (split : gs.map List.flatten = d.paths ++ d.cycles)
    (short : ∀ b ∈ gs.flatten, b ≠ [] ∧ b.length ≤ 2*h ∧ b.flatten.length ≤ 2*h) :
    Numbered a.out gs.flatten h c := by
  obtain ⟨cut,make⟩ := time.split x
  constructor
  · intro j hj
    rw [assign,dif_pos hj]
    exact cap _
  intro j hj z mz
  rw [assign,dif_pos hj]
  refine uniform ?_ ?_ z mz
  · intro e me
    exact cut _ ((opening split).subset
      (List.mem_flatMap.mpr ⟨_,List.getElem_mem hj,me⟩))
  · intro e me
    have mem := included split short (List.mem_flatMap.mpr ⟨_,List.getElem_mem hj,me⟩)
    exact (List.mem_append.mp mem).elim (make _) (joined.both _)

theorem earlier {bs : Group} {color : Nat → Nat}
    (times : Numbered out bs h c)
    (refined : Scene.Refines (assign out bs c) color bs.length)
    {j k : Nat} (hj : j < bs.length) (hk : k < bs.length)
    {z u : Int} (left : z ∈ slotsOf out bs[j]) (right : u ∈ slotsOf out bs[k]) (le : c z < c u) :
    color j < color k := by
  rw [times.2 j hj _ left,times.2 k hk _ right] at le
  exact refined.order j hj k hk le

open FinalSteps

def redRank (h : Nat) (s : Bool × Nat) :=
  if s.1 then s.2 else (clocks h).ticks + (clocks h).K + s.2

def blueRank (h : Nat) (s : Nat × Nat) := s.1 * (clocks h).ticks + s.2

def redTime (h : Nat) (t : Cell) := redRank h (t.2.1.1,t.2.2)
def blueTime (h : Nat) (t : Cell) := blueRank h (t.2.1.2,t.1)

theorem widths (h : Nat) :
    2*((clocks h).ticks + (clocks h).K) ≤ (clocks h).cells ∧
    (6*h+1)*(clocks h).ticks ≤ (clocks h).cells := by
  let j := (clocks h).ticks
  let k := (clocks h).K
  have pos : 1 ≤ j := by unfold j Parameters.ticks Timing.span;omega
  have many : (clocks h).keys.length = 6*h+1+(6*h+1) := by
    simp [clocks,windows]
  have size := Nat.le_mul_of_pos_right (6*h+1+(6*h+1)) (by omega : 0 < j+k)
  have size' := Nat.le_mul_of_pos_left (j+k) (show 0 < 6*h+1+(6*h+1) by omega)
  rw [Parameters.cells,board_size,many,Nat.mul_comm (6*h+1)]
  change 2*(j+k) ≤ j*(2*((6*h+1+(6*h+1))*(j+k))) ∧
    j*(6*h+1) ≤ j*(2*((6*h+1+(6*h+1))*(j+k)))
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left 2 size') (Nat.le_mul_of_pos_left _ pos),
    Nat.mul_le_mul_left _ (by omega)⟩

theorem ranks {t : Cell}
    (m : t ∈ grid (clocks h).ticks (clocks h).K (clocks h).keys) :
    redTime h t < numClasses h ∧ blueTime h t < numClasses h := by
  obtain ⟨lt,window,short⟩ := Readings.member.mp m
  have w := (window_mem h t.2.1.1 t.2.1.2).mp window
  have lim := Nat.mul_le_mul_right (clocks h).ticks (Nat.succ_le_succ w)
  rw [Nat.succ_mul,Nat.succ_eq_add_one] at lim
  obtain ⟨a,b⟩ := widths h
  unfold redTime redRank blueTime blueRank numClasses
  dsimp only
  split <;> omega

end Classes
end BurntLimit.Rate
