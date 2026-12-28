import Circuits

/-!
Pack consecutive rows by visit count. Each nonfinal block takes just
enough complete rows to exceed h visits. Its last row costs at most h
visits, so the resulting capacity is linear in h even for long rows.
-/
namespace BurntLimit.Rate
open Blocks Pairing

variable {β : Type} {h n : Nat}

/-- Stop on the first row that takes the visit count past t. -/
private theorem chunk {t : Nat} (xs : List (List β))
    (long : t < xs.flatten.length) (row : Short h xs) :
    ∃ ys zs : List (List β), xs = ys ++ zs ∧ t < ys.flatten.length ∧
      ys.flatten.length ≤ t+h := by
  induction xs generalizing t with
  | nil => simp at long
  | cons x xs ih =>
    rw [List.flatten_cons,List.length_append] at long
    by_cases large : t < x.length
    · have bound := (row x (.head _)).2
      exact ⟨[x],xs,rfl,by simpa using large,by simp; omega⟩
    obtain ⟨ys,zs,eq,low,high⟩ := ih (t := t-x.length) (by omega)
      (fun a m => row _ (.tail _ m))
    refine ⟨x :: ys,zs,by rw [eq,List.cons_append],?_⟩
    rw [List.flatten_cons,List.length_append]
    omega

private def Fits (h : Nat) (bs : List (List (List β))) : Prop :=
  ∀ b ∈ bs, b ≠ [] ∧ b.length ≤ 2*h ∧ b.flatten.length ≤ 2*h

private theorem fits_of_size {b : List (List β)} (row : Short h b)
    (size : b.flatten.length ≤ 2*h) (ne : b ≠ []) :
    b ≠ [] ∧ b.length ≤ 2*h ∧ b.flatten.length ≤ 2*h :=
  ⟨ne,Nat.le_trans (flatten_bounds row).1 size,size⟩

private theorem pack (hp : 0 < h) (xs : List (List β)) (row : Short h xs) :
    ∃ bs : List (List (List β)), bs.flatten = xs ∧ Fits h bs ∧
      bs.length*h ≤ xs.flatten.length + h := by
  induction len : xs.flatten.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    by_cases small : n ≤ 2*h
    · by_cases ne : xs = []
      · exact ⟨[],by simp [ne],by simp [Fits],by simp⟩
      exact ⟨[xs],by simp,fun _ m => (List.mem_singleton.mp m).symm ▸
        fits_of_size row (by omega) ne,by simp⟩
    obtain ⟨ys,zs,eq,low,high⟩ := chunk (t := h) xs (by omega) row
    rw [eq,List.flatten_append,List.length_append] at len
    rw [eq] at row
    obtain ⟨bs,flat,short,cost⟩ := ih zs.flatten.length (by omega) zs
      (fun _ m => row _ (List.mem_append_right _ m)) rfl
    refine ⟨ys :: bs,by rw [List.flatten_cons,flat,eq],?_,?_⟩
    · intro b m
      rcases List.mem_cons.mp m with rfl | m
      · exact fits_of_size (fun _ m => row _ (List.mem_append_left _ m)) (by omega)
          (by intro eq; simp [eq] at low)
      · exact short b m
    · rw [List.length_cons,Nat.succ_mul]
      omega

private theorem strings (hp : 0 < h) (xs : List (List (List β))) (row : Short h xs.flatten) :
    ∃ gs : List (List (List (List β))), gs.map List.flatten = xs ∧ Fits h gs.flatten ∧
      gs.flatten.length*h ≤ xs.flatten.flatten.length + xs.length*h := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp [Fits],by simp⟩
  | cons x xs ih =>
    rw [List.flatten_cons] at row
    obtain ⟨bs,flat,short,cost⟩ := pack hp x (fun _ m => row _ (List.mem_append_left _ m))
    obtain ⟨gs,eq,ready,tail⟩ := ih (fun _ m => row _ (List.mem_append_right _ m))
    refine ⟨bs :: gs,by rw [List.map_cons,flat,eq],?_,?_⟩
    · intro b m
      rw [List.flatten_cons] at m
      rcases List.mem_append.mp m with a|a
      · exact short b a
      · exact ready b a
    · rw [List.flatten_cons,List.length_append,Nat.add_mul,List.flatten_cons,
        List.flatten_append,List.length_append,List.length_cons,Nat.succ_mul]
      omega

/-- Cut each string independently without splitting any row. At most
one extra block per cycle is charged for its opening. -/
theorem divide_groups (hp : 0 < h) (paths cycles : List (List (List β)))
    (long : ∀ c ∈ cycles, h < c.flatten.length)
    (row : ∀ x ∈ (paths ++ cycles).flatten, x ≠ [] ∧ x.length ≤ h)
    (total : (paths ++ cycles).flatten.flatten.length ≤ n) :
    ∃ gs : List (List (List (List β))), gs.map List.flatten = paths ++ cycles ∧
      (∀ b ∈ gs.flatten, b ≠ [] ∧ b.length ≤ 2*h ∧ b.flatten.length ≤ 2*h) ∧
      gs.flatten.length ≤ paths.length + 2*(n/h) := by
  obtain ⟨gs,eq,short,cost⟩ := strings hp (paths ++ cycles) row
  have cuts : gs.flatten.length - (paths ++ cycles).length ≤ n/h := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.sub_mul]
    omega
  have opened := open_cost h hp (cycles.map List.flatten) (by
    intro c m
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
    exact long _ ms)
  rw [List.length_map,← List.flatten_flatten] at opened
  have visits : cycles.flatten.flatten.length ≤ n := by
    rw [List.flatten_append,List.flatten_append,List.length_append] at total
    omega
  have := Nat.le_trans opened (Nat.div_le_div_right visits)
  rw [List.length_append] at cuts
  exact ⟨gs,eq,short,by omega⟩

theorem long_visits {f : Frame} {G : Nat} {hs : History} {c : List (List β)}
    (safe : Sparse f G hs) (room : 2*h ≤ G+1) (closed : Circuit f hs c) :
    h < c.flatten.length := by
  obtain ⟨_,_,walk,live,nd,sub⟩ := closed
  apply Nat.lt_of_not_ge
  intro small
  exact live (safe.closed walk (by omega) nd sub)

/-- The distance test only needs to exclude cycles short in total
visits. No bound on a product of row lengths is required. -/
theorem divide_circuits {f : Frame} {G : Nat} {hs : History} (hp : 0 < h)
    (safe : Sparse f G hs) (room : 2*h ≤ G+1)
    (paths cycles : List (List (List β)))
    (closed : ∀ c ∈ cycles, Circuit f hs c)
    (row : ∀ x ∈ (paths ++ cycles).flatten, x ≠ [] ∧ x.length ≤ h)
    (total : (paths ++ cycles).flatten.flatten.length ≤ n) :
    ∃ gs : List (List (List (List β))), gs.map List.flatten = paths ++ cycles ∧
      (∀ b ∈ gs.flatten, b ≠ [] ∧ b.length ≤ 2*h ∧ b.flatten.length ≤ 2*h) ∧
      gs.flatten.length ≤ paths.length + 2*(n/h) :=
  divide_groups hp paths cycles (fun _ m => long_visits safe room (closed _ m)) row total

end BurntLimit.Rate
