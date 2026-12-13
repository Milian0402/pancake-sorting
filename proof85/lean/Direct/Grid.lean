import Direct.Planes
import Direct.Opening

/-!
Build the initial bit planes recursively. Every stack on n+1 pancakes
is obtained by reversing a smaller stack, inserting n at the top and
flipping a prefix. A whole block of columns shares that last length.
-/
namespace Pancakes.Direct.Planes
open List
variable {n i j k d b m : Nat} {p q l r ms : Row}

variable {w g : Nat}

def width : Nat → Nat
  | 0 => 1
  | n+1 => width n * (n+1)

def bands (w : Nat) : Nat → Nat → Row
  | 0, _ => []
  | k+1, b => (ones w <<< (w*b)) :: bands w k (b+1)

theorem select_bands (hi : i < w) (lo : b ≤ g) (lt : g < b+k) :
    select (i+w*g) (b+1) (bands w k b) = g+1 := by
  induction k generalizing b with
  | zero => omega
  | succ k ih =>
    rw [bands,select,Nat.testBit_shiftLeft,bits_ones]
    by_cases same : b = g
    · subst b
      have h : i+w*g ≥ w*g := by omega
      simp [h,hi]
    · have h := Nat.mul_le_mul_left w (show b+1 ≤ g by omega)
      rw [Nat.mul_succ] at h
      have fail : ¬ i+w*g-w*b < w := by omega
      simp only [decide_eq_false fail,Bool.and_false,Bool.false_eq_true,if_false]
      exact ih (by omega) (by omega)

def label (w x j : Nat) : Nat := if x.testBit j then ones w else 0

theorem label_bit (x j : Nat) (hi : i < w) : (label w x j).testBit i = x.testBit j := by
  cases h : x.testBit j <;> simp [label,h,bits_ones,hi]

def insert (n : Nat) (q : Row) (g : Nat) := flip (n::q.reverse) (g+1)

def grid : Nat → Nat → Row
  | 0, _ => []
  | n+1, j =>
    let w := width n
    let stack := label (width (n+1)) n j ::
      (grid n j).reverse.map (fun x => copy w x (n+1))
    sweep stack 1 (bands w (n+1) 0)

theorem within (hi : i < w) (hg : g < n) : i + w*g < w*n := by
  have := Nat.mul_le_mul_left w hg
  rw [Nat.mul_succ] at this
  omega

theorem grid_succ (hi : i < width n) (hg : g < n+1)
    (e : column (grid n j) i = image q j) :
    column (grid (n+1) j) (i+width n*g) = image (insert n q g) j := by
  rw [grid, column_sweep, select_bands hi (Nat.zero_le g) (by omega)]
  apply matches_flip
  simp only [column,image,map_cons,map_map,Function.comp_def,copy_bit _ hi hg,map_reverse]
  rw [width,label_bit n j (within hi hg)]
  simp only [column,image] at e
  rw [e]

theorem insert_eq (n : Nat) (l r : Row) :
    insert n (r.reverse++l) l.length = l++n::r := by
  simp [insert,flip]

theorem previous (pm : (l++n::r).Perm (range (n+1))) :
    (r.reverse++l).Perm (range n) := by
  have t := (turn (l++[n]) r).seq (allTurn ((l++[n]).reverse++r))
  have step : Script (l++n::r) ((r.reverse++l)++[n]) 2 := by
    simpa [append_assoc] using t
  rw [range_succ] at pm
  exact (perm_append_right_iff _).mp (step.perm.symm.trans pm)

def addr (n : Nat) (p : Row) (pm : p.Perm (range n)) :
    {i // i < width n ∧ ∀ j, column (grid n j) i = image p j} := by
  cases n with
  | zero =>
    have e : p = [] := by simpa using pm
    subst p
    exact ⟨0,by decide,fun _ => rfl⟩
  | succ n =>
    have m := pm.symm.subset (mem_range.mpr (Nat.lt_succ_self n))
    obtain ⟨l,r,⟨eq⟩⟩ := splitAtValue p n m
    subst p
    have hg : l.length < n+1 := by
      have le := pm.length_eq
      simp only [length_append,length_cons,length_range] at le
      omega
    let old := addr n _ (previous pm)
    refine ⟨old.val + width n*l.length, within old.property.1 hg, ?_⟩
    intro j
    rw [grid_succ old.property.1 hg (old.property.2 j), insert_eq]


abbrev Matrix := Nat → Row

def sorted (n w j : Nat) : Row := (range n).map (fun x => label w x j)

theorem column_sorted (n j : Nat) (hi : i < w) :
    column (sorted n w j) i = image (range n) j := by
  simp only [column,sorted,image,map_map,Function.comp_def,label_bit _ _ hi]

def check (n w : Nat) (src : Matrix) (plan : Plan) : Bool :=
  legal n plan && (range 4).all fun j => batch (src j) plan == sorted n w j

theorem correct {src : Matrix} {plan : Plan} (pm : p.Perm (range n))
    (small : n ≤ 16) (hi : i < w) (matchesInput : ∀ j < 4, column (src j) i = image p j)
    (ok : check n w src plan) : play p (word i plan) = range n := by
  have pm' := (playPerm p (word i plan)).trans pm
  apply image_eq (fun _ m => Nat.lt_of_lt_of_le (mem_range.mp (pm'.subset m)) small)
    (fun _ m => Nat.lt_of_lt_of_le (mem_range.mp m) small)
  intro j hj
  have tick := all_eq_true.mp ((Bool.and_eq_true ..).mp ok).2 j (mem_range.mpr hj)
  rw [← batch_column (matchesInput j hj),eq_of_beq tick,column_sorted _ _ hi]

def extract {src : Matrix} {plan : Plan} (pm : p.Perm (range n))
    (small : n ≤ 16) (hi : i < w) (matchesInput : ∀ j < 4, column (src j) i = image p j)
    (ok : check n w src plan) : Script p (range n) plan.length :=
  ⟨word i plan,length_word _ _,by
    intro k hk
    rw [pm.length_eq,length_range]
    exact legal_word ((Bool.and_eq_true ..).mp ok).1 hk,
    correct pm small hi matchesInput ok⟩

def solve {plan : Plan} (pm : p.Perm (range n)) (small : n ≤ 16)
    (ok : check n (width n) (grid n) plan) : Script p (range n) plan.length :=
  let a := addr n p pm
  extract pm small a.property.1 (fun j _ => a.property.2 j) ok

#print axioms solve

end Pancakes.Direct.Planes
