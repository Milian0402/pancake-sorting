import rate.ClockBounds
import rate.Packets

/-!
Group surviving rows first by refined class and then by their working
band description. A digit records a visit index, orientation, and a
band-start flag. A spare digit terminates each variable-length code.
-/
namespace BurntLimit.Rate
open Blocks

def numClasses (h : Nat) := (clocks h).cells + 1
def refinedClasses (h : Nat) := numClasses h * palette (horizon h (2*h)) (2*h)
def groupLimit (h : Nat) := 2^(256*h^3*(h.log2+1))

structure BandEntry where
  visit : Nat
  turned : Bool
  start : Bool
  deriving DecidableEq

structure BandType where
  cls : Nat
  entries : List BandEntry
  deriving DecidableEq

def ValidType (h : Nat) (t : BandType) : Prop :=
  t.cls < refinedClasses h ∧ t.entries.length ≤ 2*h ∧
  (t.entries.map BandEntry.visit).Perm (List.range t.entries.length) ∧
  ∃ x xs, t.entries = x::xs ∧ x.start = true

variable {h n : Nat} {s t : BandType} {ts : List BandType}

theorem groupLimit_pos (_hh : 4 ≤ h) : 1 ≤ groupLimit h := Nat.one_le_two_pow

theorem groupLimit_fits (_hh : 4 ≤ h)
    (room : 20000*h^3*(h.log2+1) ≤ n.log2.log2) :
    10000*h^3*(h.log2+1) + 10*(groupLimit h).log2 ≤ n.log2.log2 := by
  rw [groupLimit,Nat.log2_two_pow,Nat.mul_assoc 10000,Nat.mul_assoc 256]
  rw [Nat.mul_assoc 20000] at room
  omega

namespace BandType

private def digit (e : BandEntry) :=
  1 + e.turned.toNat + 2*e.start.toNat + 4*e.visit

private theorem digit_size {e : BandEntry} (small : e.visit < 2*h) :
    digit e < 8*h+1 := by
  unfold digit
  cases e.turned <;> cases e.start <;> simp [Bool.toNat] <;> omega

private theorem digit_unique {e f : BandEntry} (eq : digit e = digit f) : e = f := by
  obtain ⟨i,a,b⟩ := e
  obtain ⟨j,c,d⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [digit,Bool.toNat] at eq ⊢ <;> omega

private def code (h : Nat) : List BandEntry → Nat
  | [] => 0
  | e::es => digit e + (8*h+1)*code h es

private theorem code_size {es : List BandEntry} (small : ∀ e ∈ es, e.visit < 2*h) :
    code h es < (8*h+1)^es.length := by
  induction es with
  | nil => simp [code]
  | cons e es ih =>
    have step := Nat.mul_le_mul_left (8*h+1) (ih (fun _ m => small _ (.tail _ m)))
    have := digit_size (small _ (.head _))
    rw [code,List.length_cons,Nat.pow_succ']
    rw [Nat.mul_succ] at step
    omega

private theorem pair_unique {x y i j m : Nat} (hx : x < m) (hy : y < m)
    (eq : x+m*i = y+m*j) : x = y ∧ i = j := by
  have p := congrArg (· % m) eq
  have q := congrArg (· / m) eq
  dsimp only at p q
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at p
  have hp : 0 < m := by omega
  rw [Nat.add_mul_div_left _ _ hp,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy] at q
  exact ⟨p,by omega⟩

private theorem code_unique {es fs : List BandEntry} (left : ∀ e ∈ es, e.visit < 2*h)
    (right : ∀ e ∈ fs, e.visit < 2*h) (eq : code h es = code h fs) : es = fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => rfl
    | cons f fs => rw [code,code,digit] at eq; omega
  | cons e es ih =>
    cases fs with
    | nil => rw [code,code,digit] at eq; omega
    | cons f fs =>
      obtain ⟨same,rest⟩ := pair_unique (digit_size (left _ (.head _)))
        (digit_size (right _ (.head _))) eq
      rw [digit_unique same,ih (fun _ m => left _ (.tail _ m)) (fun _ m => right _ (.tail _ m)) rest]

def index (h : Nat) (t : BandType) := code h t.entries + (8*h+1)^(2*h)*t.cls

private theorem short (ok : ValidType h t) : ∀ e ∈ t.entries, e.visit < 2*h :=
  fun _ m => Nat.lt_of_lt_of_le (List.mem_range.mp (ok.2.2.1.mem_iff.mp
    (List.mem_map_of_mem m))) ok.2.1

private theorem packed (ok : ValidType h t) : code h t.entries < (8*h+1)^(2*h) :=
  Nat.lt_of_lt_of_le (code_size (short ok)) (Nat.pow_le_pow_right (by omega) ok.2.1)

theorem index_inj (one : ValidType h s) (two : ValidType h t) (eq : index h s = index h t) :
    s = t := by
  obtain ⟨codeEq,clsEq⟩ := pair_unique (packed one) (packed two) eq
  have entriesEq := code_unique (short one) (short two) codeEq
  cases s;cases t
  simp only [BandType.mk.injEq]
  exact ⟨clsEq,entriesEq⟩

private theorem radix (hh : 4 ≤ h) :
    (8*h+1)^(2*h) ≤ 2^(32*(h^3*(h.log2+1))) := by
  have digitBound := Nat.le_of_lt (Nat.lt_two_pow_self (n := 8*h+1))
  have small := Nat.le_self_pow (by decide : 2 ≠ 0) h
  have square := Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 2 ≤ 3)
  have size := Nat.le_mul_of_pos_right (h^3) (by omega : 0 < h.log2+1)
  apply Nat.le_trans (Nat.pow_le_pow_left digitBound _)
  rw [← Nat.pow_mul,show (8*h+1)*(2*h) = 16*h^2+2*h by simp only [Nat.pow_two]; grind]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem classes (hh : 4 ≤ h) :
    refinedClasses h ≤ 2^(209*(h^3*(h.log2+1))) := by
  have hs : h^2 ≤ h^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hm := Nat.mul_le_mul_right (h.log2+1) hs
  have large := cells_bound hh (by decide : 128 ≤ 128)
  have extra := palette_le (by omega : 0 < h)
  let x := h^3*(h.log2+1)
  have positive : 0 < x := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have first : numClasses h ≤ 2^(128*x+1) := by
    rw [numClasses,Nat.pow_succ]
    rw [Nat.mul_assoc 128] at large
    have := Nat.one_le_two_pow (n := 128*x)
    unfold x at *
    omega
  apply Nat.le_trans (Nat.mul_le_mul first extra)
  rw [← Nat.pow_add,Nat.mul_assoc 80]
  apply Nat.pow_le_pow_right (by decide)
  unfold x at *
  omega

theorem index_lt (hh : 4 ≤ h) (ok : ValidType h t) : index h t < groupLimit h := by
  have below := Nat.mul_le_mul_left ((8*h+1)^(2*h)) ok.1
  rw [Nat.mul_succ] at below
  have bound := Nat.mul_le_mul (radix hh) (classes hh)
  rw [← Nat.pow_add] at bound
  unfold index groupLimit
  have low := packed ok
  rw [Nat.mul_assoc 256]
  exact Nat.lt_of_lt_of_le (by omega : _ < (8*h+1)^(2*h)*refinedClasses h)
    (Nat.le_trans bound (Nat.pow_le_pow_right (by decide) (by omega)))

end BandType

/-- Distinct occupied types, ordered by refined class. -/
def groupTypes (ts : List BandType) :=
  ts.eraseDups.mergeSort (fun a b => decide (a.cls ≤ b.cls))

def groupCounts (ts : List BandType) :=
  (groupTypes ts).map (fun t => ts.count t)

theorem groupTypes_mem : t ∈ groupTypes ts ↔ t ∈ ts :=
  (List.mergeSort_perm _ _).mem_iff.trans List.mem_eraseDups

private theorem dedup_types (ts : List BandType) : ts.eraseDups.Nodup := by
  cases ts with
  | nil => exact .nil
  | cons t ts =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,dedup_types _⟩
termination_by ts.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem groupTypes_unique (ts : List BandType) : (groupTypes ts).Nodup :=
  (List.mergeSort_perm _ _).symm.nodup (dedup_types ts)

theorem groupTypes_order (ts : List BandType) :
    (groupTypes ts).Pairwise (fun a b => a.cls ≤ b.cls) := by
  unfold groupTypes
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun (a b : BandType) => decide (a.cls ≤ b.cls))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) ts.eraseDups

theorem groupCounts_positive {k : Nat} (hit : k ∈ groupCounts ts) : 0 < k := by
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hit
  exact List.count_pos_iff.mpr (groupTypes_mem.mp mt)

variable {α : Type}

/-- Within each occupied type keep the original relative order of
its rows. The permutation statement allows repeated physical rows. -/
def byType (tag : α → BandType) (rows : List α) :=
  (groupTypes (rows.map tag)).map (fun t => rows.filter (fun row => tag row == t))

theorem byType_counts (tag : α → BandType) (rows : List α) :
    (byType tag rows).map List.length = groupCounts (rows.map tag) := by
  simp only [byType,List.map_map,groupCounts,List.count_eq_countP,List.countP_map]
  simp only [List.countP_eq_length_filter,Function.comp_def]

theorem byType_perm [BEq α] [LawfulBEq α] (tag : α → BandType) (rows : List α) :
    (byType tag rows).flatten.Perm rows := by
  apply List.perm_iff_count.mpr
  intro x
  have count (ts : List BandType) :
      (ts.map (fun t => rows.filter (fun row => tag row == t))).flatten.count x =
        ts.count (tag x) * rows.count x := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.map_cons,List.flatten_cons,List.count_append,ih,List.count_cons,Nat.add_mul,
        Nat.add_comm]
      by_cases eq : t = tag x
      · rw [if_pos (beq_iff_eq.mpr eq),Nat.one_mul,List.count_filter (by simp [eq])]
      · rw [if_neg (by simp [eq]),Nat.zero_mul,List.count_eq_zero.mpr (show x ∉ rows.filter (fun row => tag row == t) by simp [Ne.symm eq])]
  rw [byType,count]
  by_cases hit : x ∈ rows
  · have hi := List.nodup_iff_count.mp (groupTypes_unique (rows.map tag)) (tag x)
    have lo := List.count_pos_iff.mpr (groupTypes_mem.mpr (List.mem_map_of_mem (f := tag) hit))
    rw [show (groupTypes (rows.map tag)).count (tag x) = 1 by omega,Nat.one_mul]
  · rw [List.count_eq_zero.mpr hit,Nat.mul_zero]

theorem groupCounts_size (hh : 4 ≤ h) (valid : ∀ t ∈ ts, ValidType h t) :
    (groupCounts ts).length ≤ groupLimit h ∧ (groupCounts ts).sum = ts.length := by
  constructor
  · have nd : ((groupTypes ts).map (BandType.index h)).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (groupTypes_unique ts)
      intro a b ma mb ne eq
      exact ne (BandType.index_inj (valid _ (groupTypes_mem.mp ma))
        (valid _ (groupTypes_mem.mp mb)) eq)
    have sub : (groupTypes ts).map (BandType.index h) ⊆ List.range (groupLimit h) := by
      intro i mi
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mi
      exact List.mem_range.mpr (BandType.index_lt hh (valid _ (groupTypes_mem.mp mt)))
    simpa [groupCounts] using Tiles.Branches.length_le nd sub
  · have size := (byType_perm id ts).length_eq
    rw [List.length_flatten,byType_counts,List.map_id] at size
    exact size

end BurntLimit.Rate
