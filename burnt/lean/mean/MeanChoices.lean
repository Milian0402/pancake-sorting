import mean.MeanSplit

/-!
# Uniform choices for one backward step

There is one choice for each item of the old stack. In the absence
of a setup flip, a resulting stack determines its entire previous step.
-/

namespace BurntMean

private def choicesFrom (p : List Int) : List Int → List (List Int)
  | [] => []
  | a :: r => splitStep p a r :: choicesFrom (p ++ [a]) r

def choices (x : List Int) : List (List Int) := choicesFrom [] x

private theorem length_from (p x : List Int) : (choicesFrom p x).length = x.length := by
  induction x generalizing p with
  | nil => rfl
  | cons a r ih => rw [choicesFrom,List.length_cons,ih,List.length_cons]

theorem choices_length (x : List Int) : (choices x).length = x.length :=
  length_from [] x

private theorem from_mem {x y p : List Int} (m : y ∈ choicesFrom p x) :
    ∃ l a r, p ++ x = l ++ a :: r ∧ y = splitStep l a r ∧ p.length ≤ l.length := by
  induction x generalizing p with
  | nil => simp [choicesFrom] at m
  | cons a r ih =>
    rw [choicesFrom,List.mem_cons] at m
    rcases m with rfl | m
    · exact ⟨p,a,r,rfl,rfl,Nat.le_refl _⟩
    · obtain ⟨l,b,t,e,f,h⟩ := ih m
      simp only [List.length_append,List.length_cons,List.length_nil] at h
      exact ⟨l,b,t,by simpa using e,f,by omega⟩

variable {n : Nat} {x y z : List Int}

theorem mem_choices (m : y ∈ choices x) :
    ∃ l a r, x = l ++ a :: r ∧ y = splitStep l a r := by
  obtain ⟨l,a,r,e,f,_⟩ := from_mem (p := []) (x := x) m
  exact ⟨l,a,r,e,f⟩

theorem choices_sample (h : x ∈ sample n) (m : y ∈ choices x) : y ∈ sample (n+1) := by
  obtain ⟨l,a,r,rfl,rfl⟩ := mem_choices m
  exact split_sample h

theorem choices_distance (h : x ∈ sample n) (m : y ∈ choices x) :
    distance y ≤ distance x + 1 := by
  obtain ⟨l,a,r,rfl,rfl⟩ := mem_choices m
  exact split_distance h

private theorem from_nodup {p : List Int} (h : p ++ x ∈ sample n) :
    (choicesFrom p x).Nodup := by
  induction x generalizing p with
  | nil => simp [choicesFrom]
  | cons a r ih =>
    rw [choicesFrom,List.nodup_cons]
    refine ⟨?_, ih (by simpa using h)⟩
    intro m
    obtain ⟨l,b,t,e,f,len⟩ := from_mem m
    have hy : l ++ b :: t ∈ sample n := by rw [← e]; simpa using h
    have eq := (split_injective h hy f).1
    simp [eq] at len
    omega

theorem choices_nodup (h : x ∈ sample n) : (choices x).Nodup :=
  from_nodup (p := []) (x := x) h

theorem choices_injective (h : x ∈ sample n) (g : y ∈ sample n)
    (i : z ∈ choices x) (j : z ∈ choices y) : x = y := by
  obtain ⟨l,a,r,rfl,rfl⟩ := mem_choices i
  obtain ⟨s,b,t,rfl,e⟩ := mem_choices j
  obtain ⟨rfl,rfl,rfl⟩ := split_injective h g e
  rfl

end BurntMean
