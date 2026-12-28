import Completions
import Exposed

/-! Finite bad-order bound in the rank exposure argument. A state
is represented by the ranks of the j pieces in a fixed indexing.
For each fixed set of remaining rows, slot x i is the index of the
piece carrying column i of row x. -/
namespace BurntLimit.Boxes
open Completions

variable {j k u B κ τ S : Nat} {pool : List Nat} {slot : Nat → Tuple}
  {bin : Nat → Nat} {bins : Bins} {states : List (List Nat)}

def readRank (slot : Nat → Tuple) (state : List Nat) (x i : Nat) := get state (slot x i)

private theorem read_full {s : List Nat} (h : s.Perm (List.range j)) :
    (List.range j).map (get s) = s := by
  have n : s.length = j := by simpa using h.length_eq
  apply List.ext_getElem (by simp [n])
  intro i hi hj
  simp [get,List.getElem?_eq_getElem hj]

private theorem front {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    ∃ tail, (xs ++ tail).Perm ys := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,.refl _⟩
  | cons x xs ih =>
    obtain ⟨nx,d⟩ := List.nodup_cons.mp nd
    have m := sub (List.mem_cons_self ..)
    have small : xs ⊆ ys.erase x := by
      intro i hi
      have ne : i ≠ x := fun e => nx (e ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (sub (.tail _ hi))
    obtain ⟨t,p⟩ := ih d small
    exact ⟨t,(p.cons x).trans (List.perm_cons_erase m).symm⟩

/-- After fixing the exposed row numbers and the set of occupied bin
tuples, there are at most (S B^k)^u (j-uk)! possible rank permutations. -/
theorem specified (nd : states.Nodup) (orders : ∀ s ∈ states, s.Perm (List.range j))
    (d : (ranks k slot pool).Nodup) (range : ranks k slot pool ⊆ List.range j)
    (cap : ∀ i < κ, (bins i).length ≤ B)
    {xs : List Nat} (sub : xs.Sublist pool)
    {ts : List Tuple} (allowed : ts ∈ choices (grid κ k)) (size : ts.length ≤ S)
    (within : ∀ s ∈ states, ranks k (readRank slot s) xs ∈ rankWords bins k u ts) :
    states.length ≤ (S*B^k)^u * fac (j-u*k) := by
  have sel := ranks_sublist sub k slot
  obtain ⟨tail,p⟩ := front (sel.nodup d) (sel.subset.trans range)
  let code := fun s => (ranks k slot xs ++ tail).map (get s)
  have bound := Nat.le_trans (rankWords_cap bins k u ts allowed cap)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ size) u)
  apply Nat.le_trans _ (Nat.mul_le_mul_right (fac (j-u*k)) bound)
  apply complete (code := code) nd
  · intro s ms t mt same
    have eq := List.map_inj_left.mp same
    rw [← read_full (orders _ ms),← read_full (orders _ mt)]
    exact List.map_inj_left.mpr (fun x hx => eq x (p.mem_iff.mpr hx))
  · intro s m
    have q := p.map (get s)
    rw [read_full (orders _ m)] at q
    exact q.trans (orders _ m)
  · intro s m
    refine ⟨_,within _ m,rankWords_length (within _ m),tail.map (get s),?_⟩
    simp [code,ranks,List.map_flatMap,Function.comp_def]
    rfl

theorem in_range {s : List Nat} (o : s.Perm (List.range j))
    (range : ranks k slot pool ⊆ List.range j) {x i : Nat} (hx : x ∈ pool) (hi : i < k) :
    readRank slot s x i < j := by
  have a : slot x i < j := List.mem_range.mp (range (List.mem_flatMap.mpr
    ⟨x,hx,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩))
  have b : slot x i < s.length := by simpa [o.length_eq]
  rw [readRank,get,List.getElem?_eq_getElem b]
  exact List.mem_range.mp (o.mem_iff.mp (List.getElem_mem b))

def active (κ k τ : Nat) (pool : List Nat) (slot : Nat → Tuple) (bin : Nat → Nat)
    (s : List Nat) := support κ k τ pool (fun x i => bin (readRank slot s x i))

/-- Union bound over all sublists of rows and all possible heavy
supports. The state determines its own support and its own witnesses. -/
theorem sparse_count (nd : states.Nodup) (orders : ∀ s ∈ states, s.Perm (List.range j))
    (distinct : pool.Nodup) (d : (ranks k slot pool).Nodup)
    (range : ranks k slot pool ⊆ List.range j)
    (fit : ∀ i < j, bin i < κ ∧ i ∈ bins (bin i))
    (cap : ∀ i < κ, (bins i).length ≤ B)
    (many : u + (2*κ)^k*τ ≤ pool.length)
    (few : ∀ s ∈ states, (active κ k τ pool slot bin s).length ≤ S) :
    states.length ≤ 2^pool.length * (2^(κ^k) * ((S*B^k)^u * fac (j-u*k))) := by
  rw [← choices_length,← (support_universe κ k).2.1]
  apply count_cases (fun xs s =>
    ranks k (readRank slot s) xs ∈ rankWords bins k u (active κ k τ pool slot bin s))
  · intro s ms
    have hg {x i : Nat} (hx : x ∈ pool) (hi : i < k) := in_range (orders s ms) range hx hi
    obtain ⟨xs,m,_,_,_,_,e⟩ := expose pool (readRank slot s) bin bins distinct
      (fun _ hx _ hi => (fit _ (hg hx hi)).1) (fun _ hx _ hi => (fit _ (hg hx hi)).2) many
    exact ⟨xs,m,e⟩
  · intro xs hx ss sub hit
    apply count_cases (fun ts s => ts.length ≤ S ∧ active κ k τ pool slot bin s = ts)
    · exact fun s m => ⟨_,(support_universe κ k).2.2 τ pool _,few s (sub.subset m),rfl⟩
    · intro ts ht zs sub' h
      by_cases ze : zs = []
      · simp [ze]
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ze
      have all := sub'.trans sub
      apply specified (all.nodup nd) (fun _ m => orders _ (all.subset m)) d range cap
        (mem_choices.mp hx) ht (h z hz).1
      intro s m
      rw [← (h s m).2]
      exact hit s (sub'.subset m)

end BurntLimit.Boxes
