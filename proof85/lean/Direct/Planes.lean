import Direct.Script

/-!
Parallel replay of finite flip certificates in the kernel.
Column `i` is one ordinary pancake instance. The bits of a natural
number are used as independent Boolean coordinates. A turn is a
list of masks for lengths 2, 3, …, in order of priority. A column
with no enabled mask stays put and pays nothing.
-/
namespace Pancakes.Direct.Planes
open List
variable {n i j k d b m : Nat} {p q l r ms : Row}

def select (i k : Nat) : Row → Nat
  | [] => 0
  | m::ms => if m.testBit i then k else select i (k+1) ms

def paint (m x y : Nat) := y ^^^ (m &&& (x ^^^ y))

def sweep (p : Row) (k : Nat) : Row → Row
  | [] => p
  | m::ms => zipWith (paint m) (flip p k) (sweep p (k+1) ms)

def column (p : Row) (i : Nat) := p.map fun x => x.testBit i
def image (p : Row) (j : Nat) := p.map fun x => x.testBit j

theorem col_mux (h : p.length=q.length) (m i : Nat) :
    column (zipWith (paint m) p q) i =
      if m.testBit i then column p i else column q i := by
  induction p generalizing q with
  | nil => cases q <;> simp [column] at h ⊢
  | cons x p ih =>
    cases q with
    | nil => simp at h
    | cons y q =>
      simp only [length_cons,Nat.succ.injEq] at h
      rw [zipWith_cons_cons]
      change (paint m x y).testBit i :: column _ i = _
      rw [ih h]
      cases a : m.testBit i <;> cases b : x.testBit i <;> cases c : y.testBit i <;>
        simp [column,paint,Nat.testBit_and,Nat.testBit_xor,a,b,c]

@[simp] theorem sweep_length (p : Row) (k : Nat) (ms : Row) :
    (sweep p k ms).length = p.length := by
  induction ms generalizing k with
  | nil => rfl
  | cons m ms ih =>
    rw [sweep,length_zipWith,(flipPerm p k).length_eq,ih,Nat.min_self]

theorem column_sweep (p : Row) (k : Nat) (ms : Row) (i : Nat) :
    column (sweep p k ms) i = column (flip p (select i k ms)) i := by
  induction ms generalizing k with
  | nil => simp [sweep,select,flip]
  | cons m ms ih =>
    rw [sweep,select,col_mux (by simp [(flipPerm p k).length_eq])]
    split
    · rfl
    · exact ih _

theorem matches_flip (h : column p i = image q j) (k : Nat) :
    column (flip p k) i = image (flip q k) j := by
  simp only [column,image,flip,map_append,map_reverse,map_take,map_drop] at h ⊢
  rw [h]

theorem select_bounds (i k : Nat) (ms : Row) :
    select i k ms = 0 ∨ k ≤ select i k ms ∧ select i k ms < k + ms.length := by
  induction ms generalizing k with
  | nil => exact .inl rfl
  | cons t ms ih =>
    rw [select,length_cons]
    split <;> specialize ih (k+1) <;> omega


abbrev Plan := List Row

def word (i : Nat) : Plan → Row
  | [] => []
  | ms::rest =>
    let k := select i 2 ms
    if k=0 then word i rest else k :: word i rest

def batch (p : Row) : Plan → Row
  | [] => p
  | ms::rest => batch (sweep p 2 ms) rest

theorem batch_column (h : column p i = image q j) (plan : Plan) :
    column (batch p plan) i = image (play q (word i plan)) j := by
  induction plan generalizing p q with
  | nil => exact h
  | cons m plan ih =>
    rw [batch,word]
    have e : column (sweep p 2 m) i = image (flip q (select i 2 m)) j := by
      rw [column_sweep]; exact matches_flip h _
    rw [ih e]
    split
    · rename_i hz
      rw [hz]; simp [flip]
    · rfl

theorem length_word (i : Nat) (plan : Plan) : (word i plan).length ≤ plan.length := by
  induction plan with
  | nil => exact Nat.le_refl _
  | cons ms rest ih =>
    rw [word,length_cons]
    split <;> (try rw [length_cons]) <;> omega

def legal (n : Nat) (plan : Plan) : Bool := plan.all (fun ms => decide (ms.length < n))

theorem legal_word {plan : Plan} (ok : legal n plan) (mem : k ∈ word i plan) :
    2 ≤ k ∧ k ≤ n := by
  induction plan with
  | nil => cases mem
  | cons ms rest ih =>
    simp only [legal,all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [word] at mem
    split at mem
    · exact ih ok.2 mem
    · rcases mem_cons.mp mem with eq|tail
      · have hb := select_bounds i 2 ms
        omega
      · exact ih ok.2 tail

theorem image_eq (hp : ∀ a ∈ p, a < 16) (hq : ∀ a ∈ q, a < 16)
    (e : ∀ j < 4, image p j = image q j) : p = q := by
  induction p generalizing q with
  | nil =>
    have := e 0 (by decide)
    cases q <;> simp [image] at *
  | cons x p ih =>
    cases q with
    | nil =>
      have := e 0 (by decide)
      simp [image] at this
    | cons y q =>
      simp only [image,map_cons,cons.injEq] at e
      simp only [forall_mem_cons] at hp hq
      rw [cons.injEq]
      refine ⟨Nat.eq_of_testBit_eq ?_,ih hp.2 hq.2 fun j h => (e j h).2⟩
      intro b
      by_cases lt : b < 4
      · exact (e b lt).1
      · have h : 16 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 2 > 0) (show 4 ≤ b by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp.1 h),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hq.1 h)]

def ones (w : Nat) := (1 <<< w)-1

theorem bits_ones (w i : Nat) : (ones w).testBit i = decide (i < w) := by
  rw [ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

def copy (w : Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (copy w a k <<< w) ||| (a &&& ones w)

theorem copy_bit {w g : Nat} (a : Nat) (hi : i < w) (hg : g < k) :
    (copy w a k).testBit (i+w*g) = a.testBit i := by
  induction k generalizing g with
  | zero => omega
  | succ k ih =>
    rw [copy,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,bits_ones]
    cases g with
    | zero => simp [hi,Nat.not_le.mpr hi]
    | succ g =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      have h : i+w*g+w ≥ w := by omega
      simp only [decide_eq_true h,Nat.add_sub_cancel,Bool.true_and,
        decide_eq_false (Nat.not_lt.mpr h), Bool.and_false,Bool.or_false]
      exact ih (by omega)

end Pancakes.Direct.Planes
