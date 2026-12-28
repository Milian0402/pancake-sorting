import mean.MeanChoices
import mean.MeanSteps

/-!
# One block of backward generation

A block makes l insertions, followed by one unrestricted setup flip.
The histories of one initial stack are equally likely. Their common
count is degree s l at size s. Across all initial stacks, an output
can be explained at most once per possible final setup length.
-/

namespace BurntMean

open BurntLimit

def block : Nat → List Int → List (List Int)
  | 0, x => children x
  | l+1, x => (choices x).flatMap (block l)

def degree : Nat → Nat → Nat
  | s, 0 => s
  | s, l+1 => s * degree (s+1) l

def ways (s l : Nat) (y : List Int) : Nat :=
  ((sample s).flatMap (block l)).count y

variable {l s : Nat} {x y : List Int}

private theorem word_size (hx : x ∈ sample s) : x.length = s := by
  simpa using (mem_sample.mp hx).length_eq

theorem degree_pos (hs : 0 < s) (l : Nat) : 0 < degree s l := by
  induction l generalizing s with
  | zero => exact hs
  | succ l ih => exact Nat.mul_pos hs (ih (Nat.succ_pos s))

private theorem uniform_flat {xs : List (List Int)} {f : List Int → List (List Int)} {a : Nat}
    (eq : ∀ x ∈ xs, (f x).length = a) : (xs.flatMap f).length = xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,eq x (.head _),ih (fun y hy => eq y (.tail _ hy)),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem block_length (hx : x ∈ sample s) : (block l x).length = degree s l := by
  induction l generalizing x s with
  | zero => rw [block,children_length,degree,word_size hx]
  | succ l ih =>
    rw [block,degree,uniform_flat (a := degree (s+1) l) (fun _ m => ih (choices_sample hx m)),
      choices_length,word_size hx]

theorem degree_ratio (s l : Nat) :
    degree s l * (sample s).length * 2^l = (sample (s+l)).length * s := by
  induction l generalizing s with
  | zero => simp [degree,Nat.mul_comm]
  | succ l ih =>
    rw [degree, Nat.pow_succ, show s + (l+1) = s+1+l by omega]
    have eq := ih (s+1)
    rw [sample_length (s+1),fac,Nat.pow_succ] at eq
    apply Nat.eq_of_mul_eq_mul_right (show 0 < s+1 by omega)
    rw [Nat.mul_right_comm _ s (s+1),← eq,sample_length s]
    ac_rfl

theorem block_ratio (hx : x ∈ sample s) :
    (block l x).length * (sample s).length * 2^l = (sample (s+l)).length * s := by
  rw [block_length hx,degree_ratio]

private theorem setup_path (m : y ∈ children x) : Path y x 1 := by
  obtain ⟨a,b,ne,rfl,rfl⟩ := mem_children m
  exact (Path.step a b ne (.done _)).reverse

theorem child_sample (hx : x ∈ sample s) (m : y ∈ children x) : y ∈ sample s :=
  mem_sample.mpr ((setup_path m).keeps_labels.trans (mem_sample.mp hx))

theorem block_sample (hx : x ∈ sample s) (m : y ∈ block l x) : y ∈ sample (s+l) := by
  induction l generalizing s x with
  | zero => exact child_sample hx m
  | succ l ih =>
    rw [block,List.mem_flatMap] at m
    obtain ⟨z,hz,h⟩ := m
    rw [show s + (l+1) = s+1+l by omega]
    exact ih (choices_sample hx hz) h

theorem block_distance (hx : x ∈ sample s) (m : y ∈ block l x) :
    distance y ≤ distance x + (l+1) := by
  induction l generalizing s x with
  | zero =>
    rw [block] at m
    have h := (distance_spec (child_sample hx m)).2 _ ((setup_path m).trans (distance_spec hx).1)
    omega
  | succ l ih =>
    rw [block,List.mem_flatMap] at m
    obtain ⟨z,hz,h⟩ := m
    have step := choices_distance hx hz
    have tail := ih (choices_sample hx hz) h
    omega

private theorem setup_reverse (m : y ∈ children x) : x ∈ children y := by
  obtain ⟨a,b,ne,rfl,rfl⟩ := mem_children m
  have f : BurntLimit.flip a ≠ [] := by simp [BurntLimit.flip,ne]
  simpa only [BurntLimit.flip_flip] using cut_child _ b f

private theorem setup_symmetry (hx : x ∈ sample s) (hy : y ∈ sample s) :
    (children x).count y = (children y).count x := by
  have ndx := (mem_sample.mp hx).symm.nodup List.nodup_range'
  have ndy := (mem_sample.mp hy).symm.nodup List.nodup_range'
  rw [(children_nodup ndx).count, (children_nodup ndy).count]
  simp only [show y ∈ children x ↔ x ∈ children y from ⟨setup_reverse,setup_reverse⟩]

private theorem count_flat {xs : List (List Int)} (f : List Int → List (List Int)) (y : List Int) :
    (xs.flatMap f).count y = mass xs (fun x => (f x).count y) := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons,List.count_append,ih,mass_cons]

private theorem count_split (xs S : List (List Int)) (x : List Int) :
    mass S (fun y => (x :: xs).count y) = mass S (fun y => xs.count y) + S.count x := by
  induction S with
  | nil => simp
  | cons y ys ih =>
    rw [mass_cons,mass_cons,ih,List.count_cons,List.count_cons (b := y)]
    by_cases eq : x = y
    · subst x
      simp
      omega
    · simp [eq,Ne.symm eq,Nat.add_assoc]

theorem mass_count_full {xs S : List (List Int)} (nd : S.Nodup) (sub : xs ⊆ S) :
    mass S (fun y => xs.count y) = xs.length := by
  induction xs with
  | nil =>
    have z : (fun y : List Int => ([] : List (List Int)).count y) = fun _ => 0 := by
      funext y
      simp
    rw [z,mass_const,Nat.mul_zero,List.length_nil]
  | cons x xs ih =>
    rw [count_split,ih (fun _ m => sub (.tail _ m)),nd.count,if_pos (sub (.head _)),
        List.length_cons]

private theorem injective_choices {S : List (List Int)} (sub : S ⊆ sample s) (nd : S.Nodup) :
    (S.flatMap choices).Nodup := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp nd
    have old := sub (.head _)
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨choices_nodup old,ih (fun _ h => sub (.tail _ h)) d,?_⟩
    rintro z i y j rfl
    obtain ⟨w,hw,m⟩ := List.mem_flatMap.mp j
    exact fresh ((choices_injective old (sub (.tail _ hw)) i m).symm ▸ hw)

private theorem choices_subset {S : List (List Int)} (sub : S ⊆ sample s) :
    S.flatMap choices ⊆ sample (s+1) := by
  intro z hz
  obtain ⟨w,hw,m⟩ := List.mem_flatMap.mp hz
  exact choices_sample (sub hw) m

/-- Stacks allowing l productive steps down to size s, before undoing
the final setup. Each such stack has a unique backward history. -/
def productive (s : Nat) : Nat → List (List Int)
  | 0 => sample s
  | l+1 => (productive s l).flatMap choices

theorem productive_subset (s l : Nat) : productive s l ⊆ sample (s+l) := by
  induction l with
  | zero => exact fun _ m => m
  | succ l ih => exact choices_subset ih

theorem productive_nodup (s l : Nat) : (productive s l).Nodup := by
  induction l with
  | zero => exact sample_nodup s
  | succ l ih => exact injective_choices (productive_subset s l) ih

private theorem block_terminal (s l k : Nat) :
    (productive s k).flatMap (block l) = (productive s (k+l)).flatMap children := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih =>
    have eq : block (l+1) = fun x => (choices x).flatMap (block l) := by funext; rfl
    rw [eq,← List.flatMap_assoc,← productive,ih,show k+1+l = k+(l+1) by omega]

private theorem mass_filter {S : List (List Int)} (nd : S.Nodup) (xs : List (List Int)) :
    mass S (fun y => xs.count y) = (xs.filter (fun y => decide (y ∈ S))).length := by
  induction xs with
  | nil => simpa using mass_count_full (xs := []) nd (by simp)
  | cons x xs ih =>
    rw [count_split,ih,nd.count,List.filter_cons]
    by_cases hx : x ∈ S <;> simp [hx]

/-- Exact interpretation of the multiplicity in terms of the forward trials.
Each successful setup leads to one and only one possible chain of contractions. -/
theorem ways_eq (hy : y ∈ sample (s+l)) :
    ways s l y = ((children y).filter (fun z => decide (z ∈ productive s l))).length := by
  have eq := block_terminal s l 0
  rw [productive,Nat.zero_add] at eq
  rw [ways,eq,count_flat,← mass_filter (productive_nodup s l)]
  unfold mass
  exact congrArg List.sum (List.map_congr_left fun x h =>
    setup_symmetry (productive_subset s l h) hy)

/-- There is at most one explanation for each last setup length. -/
theorem ways_le (s l : Nat) (y : List Int) : ways s l y ≤ s+l := by
  by_cases hy : y ∈ sample (s+l)
  · rw [ways_eq hy]
    exact Nat.le_trans (List.length_filter_le _ _)
      (Nat.le_of_eq ((children_length y).trans (word_size hy)))
  · have absent : y ∉ (sample s).flatMap (block l) := by
      intro m
      obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp m
      exact hy (block_sample hx h)
    rw [ways,List.count_eq_zero.mpr absent]
    omega

theorem ways_mass (s l : Nat) :
    mass (sample (s+l)) (ways s l) = (sample s).length * degree s l := by
  unfold ways
  rw [mass_count_full (sample_nodup _) ?_]
  · exact uniform_flat (fun _ hx => block_length hx)
  · intro y m
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp m
    exact block_sample hx hy

theorem ways_ratio (s l : Nat) :
    mass (sample (s+l)) (ways s l) * 2^l = (sample (s+l)).length * s := by
  rw [ways_mass, Nat.mul_comm (sample s).length, degree_ratio]

end BurntMean
