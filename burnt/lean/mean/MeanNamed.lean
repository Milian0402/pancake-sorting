import mean.MeanNames
import mean.MeanCharge
import mean.MeanFamilies

/-!
# Track actual stacks, cut ranks and candidate lists together

States start from one item. Each split is indexed by the position
of the item to split, starting at zero. After the initial seed we
choose each setup pivot by its name among cuts present at the start
of the block. This restriction leaves the last chain of cuts intact.
-/
namespace BurntMean.Named
open Names Families

structure State where
  word : Stack
  price : Nat
  order : Order
  board : Board

def trace (z : State) : Trace := (z.word,z.price)

structure Valid (n : Nat) (z : State) : Prop where
  stack : z.word ∈ sample n
  names : z.order ∈ orders (n-1)

def start : State := ⟨[1],0,[],Families.empty⟩

def birth (t i : Nat) (z : State) : State where
  word := ((choices z.word)[i]?).getD []
  price := z.price
  order := push t i z.order
  board := Families.insert t z.board

def prepare (a s l x : Nat) (z : State) : State :=
  let i := z.order.idxOf x
  let w := ((children z.word)[i]?).getD []
  ⟨w,z.price + charge a s l w,pivot x z.order,setup x z.board⟩

def births (t : Nat) (z : State) := (List.range t).map fun i => birth t i z
def setups (a s l : Nat) (z : State) := (pivots s).map fun x => prepare a s l x z

def iterate (s : Nat) (zs : List State) : Nat → List State
  | 0 => zs
  | l+1 => (iterate s zs l).flatMap (births (s+l))

def output (a s l : Nat) : Nat → List State
  | 0 => iterate 1 [start] (s-1)
  | j+1 => (iterate (s+j*l) (output a s l j) l).flatMap (setups a (s+j*l) l)

variable {a s l j t i : Nat} {z : State}

theorem valid_start : Valid 1 start := by
  constructor
  · apply mem_sample.mpr
    exact List.Perm.refl _
  · exact .head _

theorem Valid.len (h : Valid t z) : z.word.length = t := by
  simpa using (mem_sample.mp h.stack).length_eq

theorem born (h : Valid t z) (hi : i < t) : (birth t i z).word ∈ choices z.word := by
  have he : i < (choices z.word).length := by rw [choices_length,h.len]; exact hi
  simp only [birth, List.getElem?_eq_getElem he, Option.getD_some]
  exact List.getElem_mem he

theorem valid_birth (h : Valid t z) (hi : i < t) :
    Valid (t+1) (birth t i z) := by
  refine ⟨choices_sample h.stack (born h hi), ?_⟩
  cases t with
  | zero => omega
  | succ n =>
    exact mem_adds h.names (List.mem_map.mpr ⟨i, List.mem_range.mpr hi,rfl⟩)

theorem prepared (h : Valid t z) (ht : 0 < t) (x : Nat) :
    (prepare a s l x z).word ∈ children z.word := by
  have he : z.order.idxOf x < (children z.word).length := by
    have := Gaps.mem_draws.mp h.names
    have := List.idxOf_le_length (a := x) (l := z.order)
    rw [children_length,h.len]
    omega
  simp only [prepare,List.getElem?_eq_getElem he, Option.getD_some]
  exact List.getElem_mem he

theorem valid_prepare (h : Valid t z) (ht : 0 < t) (x : Nat) :
    Valid t (prepare a s l x z) :=
  ⟨child_sample h.stack (prepared h ht x),pivot_mem x h.names⟩

theorem valid_iterate {zs : List State} (h : ∀ z ∈ zs, Valid s z) (l : Nat) :
    ∀ z ∈ iterate s zs l, Valid (s+l) z := by
  induction l with
  | zero => exact h
  | succ l ih =>
    intro z hz
    obtain ⟨w,hw,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    exact valid_birth (ih w hw) (List.mem_range.mp hu)

theorem valid_output (hs : 0 < s) (a l j : Nat) :
    ∀ z ∈ output a s l j, Valid (s+j*l) z := by
  induction j with
  | zero =>
    intro z hz
    rw [Nat.zero_mul,Nat.add_zero]
    have h := valid_iterate (zs := [start]) (s := 1) (by simpa using valid_start) (s-1) z hz
    rwa [show 1+(s-1) = s by omega] at h
  | succ j ih =>
    intro z hz
    obtain ⟨w,hw,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact valid_prepare (valid_iterate ih l w hw) (by omega) x

end BurntMean.Named
