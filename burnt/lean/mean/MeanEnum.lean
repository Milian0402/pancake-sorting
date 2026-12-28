import mean.MeanWindows
import mean.MeanCooling
import mean.MeanNamed

/-! Enumerate physical windows with each orientation counted exactly once. -/
namespace BurntMean.Coins
open Classical

private def rows (n : Nat) : Nat → Cell
  | 0 => [[]]
  | k+1 => (List.range n).flatMap fun i =>
    (rows n k).map (List.cons (i,true)) ++ (rows n k).map (List.cons (i,false))

private theorem covers {u : Row} {k n : Nat} (l : u.length = k)
    (h : ∀ m ∈ u, m.1 < n) : u ∈ rows n k := by
  induction u generalizing k with
  | nil => subst k; exact .head _
  | cons m u ih =>
    subst k
    rw [List.length_cons, rows]
    refine List.mem_flatMap.mpr ⟨m.1,List.mem_range.mpr (h _ (.head _)),?_⟩
    have recu := ih rfl (fun _ hm => h _ (.tail _ hm))
    obtain ⟨i,b⟩ := m
    cases b <;> simp [recu]

private def uniqueRows : Cell → Cell
  | [] => []
  | x :: xs => if x ∈ uniqueRows xs then uniqueRows xs else x :: uniqueRows xs

private theorem unique_nd (xs : Cell) : (uniqueRows xs).Nodup := by
  induction xs with
  | nil => simp [uniqueRows]
  | cons x xs ih =>
    rw [uniqueRows]
    split <;> simp_all

private theorem unique_mem (u : Row) (xs : Cell) : u ∈ uniqueRows xs ↔ u ∈ xs := by
  induction xs with
  | nil => simp [uniqueRows]
  | cons x xs ih =>
    rw [uniqueRows,List.mem_cons]
    split
    · rename_i h
      grind
    · simp [ih]

noncomputable def windows (w : Stack) (k : Nat) : Cell :=
  uniqueRows ((rows w.length k).filter fun u => decide (Window w k u))

@[simp] theorem mem_windows {u : Row} {w : Stack} {k : Nat} :
    u ∈ windows w k ↔ Window w k u := by
  simp only [windows,unique_mem,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨covers h.length (fun _ hm => (h.bounds _ hm).2),h⟩⟩

theorem windows_nd (w : Stack) (k : Nat) : (windows w k).Nodup := unique_nd _

end BurntMean.Coins

namespace BurntMean.Named
open Coins

noncomputable def ws (k : Nat) (zs : List State) : Cell :=
  zs.flatMap fun z => windows z.word k

end BurntMean.Named
