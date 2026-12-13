import Direct.Grid

/-!
Compressed exceptions. A last turn is needed only if every mask row
is active. On such columns the selected smaller stack occurs in a short
directory, under at least one of a list of modular addresses. Equalities
are checked bitwise across all four planes for every exceptional column.
-/
namespace Pancakes.Direct.Planes
open List
variable {n i j k d b m : Nat} {p q l r ms : Row}

variable {w a z : Nat} {program : Plan} {u v : Matrix}

def enabled : Row → Nat
  | [] => 0
  | x::xs => x ||| enabled xs

def needed (w : Nat) : Plan → Nat
  | [] => ones w
  | m::rest => enabled m &&& needed w rest

theorem on (h : select i k ms ≠ 0) : (enabled ms).testBit i = true := by
  induction ms generalizing k with
  | nil => exact False.elim (h rfl)
  | cons m ms ih =>
    rw [enabled,Nat.testBit_or]
    rw [select] at h
    split at h
    · simp [*]
    · simp [ih h]

theorem uses_all (hi : i < w) (h : program.length ≤ (word i program).length) :
    (needed w program).testBit i = true := by
  induction program with
  | nil => simp [needed,bits_ones,hi]
  | cons m rest ih =>
    rw [needed,Nat.testBit_and]
    rw [word,length_cons] at h
    split at h
    · have := length_word i rest
      omega
    · rename_i hne
      rw [length_cons] at h
      rw [on hne,ih (by omega)]
      rfl

def different (w : Nat) : Row → Row → Nat
  | [], [] => 0
  | x::xs, y::ys => (x ^^^ y) ||| different w xs ys
  | _, _ => ones w

theorem same_column (hi : i < w) (e : (different w p q).testBit i = false) :
    column p i = column q i := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons => simp [different,bits_ones,hi] at e
  | cons x p ih =>
    cases q with
    | nil => simp [different,bits_ones,hi] at e
    | cons y q =>
      rw [different,Nat.testBit_or,Nat.testBit_xor,Bool.or_eq_false_iff] at e
      have hh : x.testBit i = y.testBit i := by
        cases a : x.testBit i <;> cases b : y.testBit i <;> simp [a,b] at *
      change x.testBit i :: column p i = y.testBit i :: column q i
      rw [hh,ih e.2]

def mismatch (w : Nat) (u v : Matrix) : Row → Nat
  | [] => 0
  | j::js => different w (u j) (v j) ||| mismatch w u v js

theorem equal_plane (hi : i < w) (e : (mismatch w u v ms).testBit i = false)
    (hj : j ∈ ms) : column (u j) i = column (v j) i := by
  induction ms with
  | nil => contradiction
  | cons x xs ih =>
    rw [mismatch,Nat.testBit_or,Bool.or_eq_false_iff] at e
    rcases mem_cons.mp hj with rfl|tail
    · exact same_column hi e.1
    · exact ih e.2 tail

def repeatTo (w a : Nat) (v : Matrix) : Matrix := fun j =>
  (v j).map (fun x => copy a x (w/a+1))

theorem copied (hi : i < w) (ha : 0 < a) :
    column (repeatTo w a v j) i = column (v j) (i%a) := by
  have lg : i/a < w/a+1 := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hi))
  have cp (x : Nat) : (copy a x (w/a+1)).testBit i = x.testBit (i%a) := by
    simpa only [Nat.mod_add_div] using copy_bit x (Nat.mod_lt i ha) lg
  simp only [column,repeatTo,map_map,Function.comp_def,cp]


def failed (w : Nat) (u v : Matrix) : Row → Nat
  | [] => ones w
  | a::as => mismatch w u (repeatTo w a v) (range 4) &&& failed w u v as

def covered (w z : Nat) (u v : Matrix) (program : Plan) (mods : Row) : Bool :=
  mods.all (fun a => decide (0 < a ∧ a ≤ z)) &&
    (needed w program &&& failed w u v mods == 0)

def aligned (p : Row) (v : Matrix) (i : Nat) : Bool :=
  (range 4).all fun j => column (v j) i == image p j

def fetch (p : Row) (v : Matrix) (i z : Nat) (mods : Row)
    (hi : i < w) (addrOk : ∀ j < 4, column (u j) i = image p j)
    (good : ∀ a ∈ mods, 0 < a ∧ a ≤ z) (ok : (failed w u v mods).testBit i = false) :
    {t // t < z ∧ ∀ j < 4, column (v j) t = image p j} := by
  match mods with
  | [] => simp [failed,bits_ones,hi] at ok
  | a::as =>
    have okA := good a (mem_cons_self ..)
    if hit : aligned p v (i%a) then
      exact ⟨i%a,Nat.lt_of_lt_of_le (Nat.mod_lt i okA.1) okA.2, fun _ hj =>
        eq_of_beq (all_eq_true.mp hit _ (mem_range.mpr hj))⟩
    else
      refine fetch p v i z as hi addrOk (fun a ha => good a (mem_cons_of_mem _ ha)) ?_
      rw [failed,Nat.testBit_and] at ok
      cases ht : (failed w u v as).testBit i
      · rfl
      · simp only [ht,Bool.and_true] at ok
        apply False.elim
        apply hit
        apply all_eq_true.mpr
        intro j hj
        have e := equal_plane hi ok hj
        rw [copied hi okA.1] at e
        exact beq_iff_eq.mpr (e.symm.trans (addrOk j (mem_range.mp hj)))

def locate {mods : Row} (p : Row) (v : Matrix) (i z : Nat) (hi : i < w)
    (input : ∀ j < 4, column (u j) i = image p j)
    (ok : covered w z u v program mods)
    (hard : program.length ≤ (word i program).length) :
    {t // t < z ∧ ∀ j < 4, column (v j) t = image p j} := by
  have pair := (Bool.and_eq_true ..).mp ok
  have e : needed w program &&& failed w u v mods = 0 := eq_of_beq pair.2
  have e' := congrArg (fun x : Nat => x.testBit i) e
  simp only [Nat.testBit_and,uses_all hi hard,Bool.true_and,Nat.zero_testBit] at e'
  exact fetch p v i z mods hi input
    (fun _ hm => of_decide_eq_true (all_eq_true.mp pair.1 _ hm)) e'

end Pancakes.Direct.Planes
