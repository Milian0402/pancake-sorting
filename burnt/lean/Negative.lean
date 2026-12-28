import Sorting

/-!
The 15-pancake construction combined repeatedly with the three-pancake
seed (arXiv:1601.06278, Section IIIa). We use five paths with variable
middle blocks instead of asking the kernel to trace a growing flip word.
Every extension inserts six labels on either side of the middle pair.
-/

namespace BurntLimit

private theorem turn (p s : List Int) (ne : p ≠ []) : Path (p ++ s) (flip p ++ s) 1 :=
  .step p s ne (.done _)

private theorem flip_cons_neg (a : Int) (xs : List Int) :
    flip (a :: xs) = flip xs ++ [-a] := by simp [flip]

private theorem flip_empty_neg : flip [] = [] := rfl

/-- Expose the middle of the descending stack. -/
private theorem exposeMiddle (a b c d e f g h i j k l : Int) (C : List Int) :
    Path ([l, k, j, i, h, g] ++ C ++ [f, e, d, c, b, a])
      (C ++ [f, e, -g, -h, -i, -j, -k, -l, d, c, b, a]) 2 := by
  have m1 := turn ([l, k, j, i, h, g] ++ C ++ [f, e]) ([d, c, b, a]) (by simp)
  have m2 := turn ([-e, -f] ++ flip C) ([-g, -h, -i, -j, -k, -l, d, c, b, a]) (by simp)
  simp only [flip_append, flip_flip, flip_cons_neg, flip_empty_neg, Int.neg_neg,
    List.append_assoc, List.cons_append, List.nil_append] at m1 m2 ⊢
  exact m1.trans (m2)

/-- One move before the smaller first path. -/
private theorem startFirst (a b c d e f g h i j k l : Int) (C : List Int) :
    Path (C ++ [f, e, -g, -h, -i, -j, -k, -l, d, c, b, a])
      ([h, g, -e, -f] ++ flip C ++ [-i, -j, -k, -l, d, c, b, a]) 1 := by
  have m1 := turn (C ++ [f, e, -g, -h]) ([-i, -j, -k, -l, d, c, b, a]) (by simp)
  simp only [flip_append, flip_cons_neg, flip_empty_neg, Int.neg_neg,
    List.append_assoc, List.cons_append, List.nil_append] at m1 ⊢
  exact m1

/-- Three moves after that path. -/
private theorem endFirst (a b c d e f g h i j k l : Int) (C : List Int) :
    Path ([-a, -b, -c, -d, l, k, j, i] ++ C ++ [f, e, -g, -h])
      (flip C ++ [-i, -j, -a, -b, -k, -l, d, c, f, e, -g, -h]) 3 := by
  have m1 := turn ([-a, -b, -c, -d, l, k]) ([j, i] ++ C ++ [f, e, -g, -h]) (by simp)
  have m2 := turn ([-k, -l, d, c]) ([b, a, j, i] ++ C ++ [f, e, -g, -h]) (by simp)
  have m3 := turn ([-c, -d, l, k, b, a, j, i] ++ C) ([f, e, -g, -h]) (by simp)
  simp only [flip_cons_neg, flip_empty_neg, Int.neg_neg,
    List.append_assoc, List.cons_append, List.nil_append] at m1 m2 m3 ⊢
  exact m1.trans (m2.trans (m3))

/-- Three moves extend the approach to the middle cut. -/
private theorem startSecond (a b c d e f g h i j k l : Int) (T : List Int) :
    Path (T ++ [h, g, -e, -f, -c, -d, l, k, b, a, j, i])
      ([-f, -c, -b, -k, -l, d, e, -g, -h] ++ flip T ++ [a, j, i]) 3 := by
  have m1 := turn (T ++ [h, g, -e, -f, -c, -d, l, k, b]) ([a, j, i]) (by simp)
  have m2 := turn ([-b, -k, -l, d]) ([c, f, e, -g, -h] ++ flip T ++ [a, j, i]) (by simp)
  have m3 := turn ([-d, l, k, b, c, f]) ([e, -g, -h] ++ flip T ++ [a, j, i]) (by simp)
  simp only [flip_append, flip_cons_neg, flip_empty_neg, Int.neg_neg,
    List.append_assoc, List.cons_append, List.nil_append] at m1 m2 m3 ⊢
  exact m1.trans (m2.trans (m3))

/-- Three moves leave the old core with an expanded middle. -/
private theorem endSecond (a b c d e f g h i j k l : Int) (Y T : List Int) :
    Path (flip Y ++ [-i, -j, -a] ++ T ++ [h, g, -e, -d, l, k, b, c, f])
      ([-l, d, e, -g] ++ flip Y ++ [-i, -h] ++ flip T ++ [a, j, k, b, c, f]) 3 := by
  have m1 := turn (flip Y ++ [-i, -j, -a] ++ T ++ [h]) ([g, -e, -d, l, k, b, c, f]) (by simp)
  have m2 := turn ([-h] ++ flip T ++ [a, j]) ([i] ++ Y ++ [g, -e, -d, l, k, b, c, f]) (by simp)
  have m3 := turn ([-j, -a] ++ T ++ [h, i] ++ Y ++ [g, -e, -d, l]) ([k, b, c, f]) (by simp)
  simp only [flip_append, flip_flip, flip_cons_neg, flip_empty_neg, Int.neg_neg,
    List.append_assoc, List.cons_append, List.nil_append] at m1 m2 m3 ⊢
  exact m1.trans (m2.trans (m3))

/-- Six moves in the final segment around an arbitrary middle word. -/
private theorem finishThird (a b c d e f g h i j k l : Int) (W C : List Int) :
    Path ([-i, -h] ++ W ++ [a, j, k, b, c, f] ++ C ++ [g, -e, -d, l])
      (W ++ [a, b, c, d, e, f] ++ C ++ [g, h, i, j, k, l]) 6 := by
  have m1 := turn ([-i, -h] ++ W ++ [a]) ([j, k, b, c, f] ++ C ++ [g, -e, -d, l]) (by simp)
  have m2 := turn ([-a] ++ flip W ++ [h, i, j, k]) ([b, c, f] ++ C ++ [g, -e, -d, l]) (by simp)
  have m3 := turn ([-k, -j, -i, -h] ++ W ++ [a, b, c, f] ++ C ++ [g, -e, -d]) ([l]) (by simp)
  have m4 := turn ([d, e, -g] ++ flip C ++ [-f]) ([-c, -b, -a] ++ flip W ++ [h, i, j, k, l]) (by simp)
  have m5 := turn ([f] ++ C ++ [g]) ([-e, -d, -c, -b, -a] ++ flip W ++ [h, i, j, k, l]) (by simp)
  have m6 := turn ([-g] ++ flip C ++ [-f, -e, -d, -c, -b, -a] ++ flip W) ([h, i, j, k, l]) (by simp)
  simp only [flip_append, flip_flip, flip_cons_neg, flip_empty_neg, Int.neg_neg,
    List.append_assoc, List.cons_append, List.nil_append] at m1 m2 m3 m4 m5 m6 ⊢
  exact m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6)))))

/-- For outer words L and H in target order, the five intermediate words
R, S, T, V, W do not depend on the middle word C. The first two segments
expose and turn C, the next two surround the flip dividing its two labels,
and the last segment restores the whole target after their reunion. -/
private def Stages (t : Nat) (L H : List Int) : Prop :=
  ∃ R S T V W : List Int,
    (∀ C : List Int, Path (H.reverse ++ C ++ L.reverse) (C ++ R) (2 * t)) ∧
    (∀ C : List Int, C ≠ [] → Path (C ++ R) (flip C ++ S) (4 * t + 1)) ∧
    Path (flip S) T (3 * t) ∧
    (∀ Y : List Int, Path (Y ++ flip T) (V ++ Y ++ W) (3 * t)) ∧
    (∀ C : List Int, Path (W ++ C ++ flip V) (L ++ C ++ H) (6 * t))

private theorem seed (z : Int) : Stages 0 [z] [] := by
  refine ⟨[z], [z], [-z], [], [z], ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    simpa using Path.done (C ++ [z])
  · intro C ne
    exact turn C [z] ne
  · exact .done _
  · intro Y
    simp only [flip_cons_neg, flip_empty_neg, Int.neg_neg, List.nil_append]
    exact .done _
  · intro C
    exact .done _

private theorem grow {t : Nat} {L H : List Int} (prev : Stages t L H)
    (a b c d e f g h i j k l : Int) :
    Stages (t + 1) (L ++ [a,b,c,d,e,f]) ([g,h,i,j,k,l] ++ H) := by
  obtain ⟨R, S, T, V, W, expose, first, left, right, finish⟩ := prev
  refine ⟨[f,e,-g,-h,-i,-j,-k,-l,d,c,b,a] ++ R,
    [-i,-j,-a,-b,-k,-l,d,c,f,e,-g,-h] ++ S,
    [-f,-c,-b,-k,-l,d,e,-g,-h] ++ flip T ++ [a,j,i],
    V ++ [-l,d,e,-g], [-i,-h] ++ W ++ [a,j,k,b,c,f], ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    have q := (expose ([l,k,j,i,h,g] ++ C ++ [f,e,d,c,b,a])).trans
      ((exposeMiddle a b c d e f g h i j k l C).append R)
    simpa [List.reverse_append, Nat.mul_succ] using q
  · intro C _
    have p := (startFirst a b c d e f g h i j k l C).append R
    have q := first ([h,g,-e,-f] ++ flip C ++ [-i,-j,-k,-l,d,c,b,a]) (by simp)
    have r := (endFirst a b c d e f g h i j k l C).append S
    simp only [flip_append, flip_flip, flip_cons_neg, flip_empty_neg, Int.neg_neg,
      List.append_assoc, List.cons_append, List.nil_append] at p q r ⊢
    rw [show 4*(t+1)+1 = 1 + (4*t+1) + 3 by omega]
    exact (p.trans q).trans r
  · have q := (left.append [h,g,-e,-f,-c,-d,l,k,b,a,j,i]).trans
      (startSecond a b c d e f g h i j k l T)
    simpa [flip_append, flip_cons_neg, flip_empty_neg, Nat.mul_succ] using q
  · intro Y
    have p := endSecond a b c d e f g h i j k l (flip Y) T
    have q := (right ([-l,d,e,-g] ++ Y ++ [-i,-h])).append [a,j,k,b,c,f]
    simp only [flip_append, flip_flip, flip_cons_neg, flip_empty_neg, Int.neg_neg,
      List.append_assoc, List.cons_append, List.nil_append] at p q ⊢
    rw [show 3*(t+1) = 3 + 3*t by omega]
    exact p.trans q
  · intro C
    have p := (finishThird a b c d e f g h i j k l W C).append (flip V)
    have q := finish ([a,b,c,d,e,f] ++ C ++ [g,h,i,j,k,l])
    simp only [flip_append, flip_cons_neg, flip_empty_neg, Int.neg_neg,
      List.append_assoc, List.cons_append, List.nil_append] at p q ⊢
    rw [show 6*(t+1) = 6 + 6*t by omega]
    exact p.trans q

private theorem takeSix (xs : List Int) (h : 6 ≤ xs.length) :
    ∃ (a b c d e f : Int) (ys : List Int), xs = [a,b,c,d,e,f] ++ ys := by
  obtain ⟨a, xs, rfl⟩ := List.exists_cons_of_ne_nil (l := xs) (by intro eq; simp [eq] at h)
  obtain ⟨b, xs, rfl⟩ := List.exists_cons_of_ne_nil (l := xs) (by intro eq; simp [eq] at h)
  obtain ⟨c, xs, rfl⟩ := List.exists_cons_of_ne_nil (l := xs) (by intro eq; simp [eq] at h)
  obtain ⟨d, xs, rfl⟩ := List.exists_cons_of_ne_nil (l := xs) (by intro eq; simp [eq] at h)
  obtain ⟨e, xs, rfl⟩ := List.exists_cons_of_ne_nil (l := xs) (by intro eq; simp [eq] at h)
  obtain ⟨f, xs, rfl⟩ := List.exists_cons_of_ne_nil (l := xs) (by intro eq; simp [eq] at h)
  exact ⟨a,b,c,d,e,f,xs,rfl⟩

private theorem buildStages (t : Nat) (L H : List Int)
    (lo : L.length = 6*t + 1) (hi : H.length = 6*t) : Stages t L H := by
  induction t generalizing L H with
  | zero =>
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp lo
    have empty : H = [] := List.length_eq_zero_iff.mp hi
    rw [empty]
    exact seed z
  | succ t ih =>
    obtain ⟨f,e,d,c,b,a,L',hl⟩ := takeSix L.reverse (by rw [List.length_reverse]; omega)
    obtain ⟨g,h,i,j,k,l,H',rfl⟩ := takeSix H (by omega)
    have split : L = L'.reverse ++ [a,b,c,d,e,f] := by
      simpa using congrArg List.reverse hl
    rw [split] at lo ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at lo hi
    exact grow (ih L'.reverse H' (by omega) (by omega)) a b c d e f g h i j k l

private theorem fullTurn (xs : List Int) (ne : xs ≠ []) : Path xs (flip xs) 1 := by
  simpa only [List.append_nil] using turn xs [] ne

private theorem runStages (t : Nat) (L H : List Int) (x y : Int)
    (plan : Stages t L H) :
    Path (H.reverse ++ [y,x] ++ L.reverse) (L ++ [x,y] ++ H) (18*t + 5) := by
  obtain ⟨R, S, T, V, W, expose, first, left, right, finish⟩ := plan
  have p := expose [y,x]
  have q := first [y,x] (by simp)
  have f₁ := fullTurn ([-x,-y] ++ S) (by simp)
  have r := left.append [y,x]
  have cut := turn (T ++ [y]) [x] (by simp)
  have s := (right [-y]).append [x]
  have f₂ := fullTurn (V ++ [-y] ++ W ++ [x]) (by simp)
  have join := turn ([-x] ++ flip W) ([y] ++ flip V) (by simp)
  have u := finish [x,y]
  simp only [flip_append, flip_cons_neg, flip_empty_neg, Int.neg_neg,
    List.append_assoc, List.cons_append, List.nil_append, flip_flip] at p q f₁ r cut s f₂ join u ⊢
  rw [show 18*t + 5 =
    2*t + (4*t+1) + 1 + 3*t + 1 + 3*t + 1 + 1 + 6*t by omega]
  exact (((((((p.trans q).trans f₁).trans r).trans cut).trans s).trans f₂).trans join).trans u

/-- Reverse any word of length 12t + 3 without changing its signs. -/
theorem reverse_family (t : Nat) (xs : List Int) (size : xs.length = 12*t + 3) :
    Path xs.reverse xs (18*t + 5) := by
  let L := xs.take (6*t + 1)
  let rest := xs.drop (6*t + 1)
  have lo : L.length = 6*t + 1 := by simp [L, size]; omega
  have len : rest.length = 6*t + 2 := by rw [List.length_drop, size]; omega
  have shape : xs = L ++ rest := (List.take_append_drop _ _).symm
  obtain ⟨x, ys, p⟩ := List.exists_cons_of_ne_nil (l := rest) (by intro e; simp [e] at len)
  rw [p, List.length_cons] at len
  obtain ⟨y, H, rfl⟩ := List.exists_cons_of_ne_nil (l := ys) (by intro e; simp [e] at len)
  rw [List.length_cons] at len
  have split : xs = L ++ [x,y] ++ H := by rw [shape, p, List.append_assoc]; rfl
  rw [split]
  simpa using runStages t L H x y (buildStages t L H lo (by omega))

/-- The all-negative identity admits a path of length 3(n+1)/2 for
every n = 12t + 3. This result concerns one stack at each size. -/
theorem fortuitous (t : Nat) :
    Path (negative (12*t + 3)) (sorted (12*t + 3)) (18*t + 6) := by
  let n := 12*t + 3
  have size : (sorted n).length = 12*t + 3 := by simp [sorted, n]
  have ne : negative n ≠ [] := by
    intro e
    have h := congrArg List.length e
    simp [negative, size] at h
  have f := fullTurn (negative n) ne
  have eq : flip (negative n) = (sorted n).reverse := by
    simp [flip, negative, List.map_reverse, Function.comp_def]
  rw [eq] at f
  rw [show 18*t + 6 = 1 + (18*t + 5) by omega]
  exact f.trans (reverse_family t (sorted n) size)

end BurntLimit
