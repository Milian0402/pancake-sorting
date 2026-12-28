import Std

/-!
Physical alternation of arrow tails.

Each entry in a piece is an arrow ID at its tail, in physical order.
Vertices with no tails have already been skipped. A dummy tail can be
recorded in a separate singleton piece and blocked. Blocking never shifts
the parity of later positions. Repeated outcomes carry their multiplicity.
-/

namespace BurntLimit

/-- Take one parity of the original piece, then discard blocked arrows. -/
def alternate (bad : Nat → Bool) : Bool → List Nat → List Nat
  | _, [] => []
  | take, x :: xs =>
    if take && !(bad x) then x :: alternate bad (!take) xs
    else alternate bad (!take) xs

/-- Each independent choice of one fair bit per piece contributes one list. -/
def picks (bad : Nat → Bool) : List (List Nat) → List (List Nat)
  | [] => [[]]
  | p :: ps =>
    let rest := picks bad ps
    rest.map (alternate bad true p ++ ·) ++ rest.map (alternate bad false p ++ ·)

/-- Total number of selected contacts across a list of trials. -/
def mass (xs : List (List Nat)) := (xs.map List.length).sum

theorem picks_length (bad : Nat → Bool) (pieces : List (List Nat)) :
    (picks bad pieces).length = 2 ^ pieces.length := by
  induction pieces with
  | nil => rfl
  | cons p ps ih => simp [picks, ih, Nat.pow_succ, Nat.mul_two]

theorem alternate_count (bad : Nat → Bool) (xs : List Nat) :
    (alternate bad true xs).length + (alternate bad false xs).length =
      (xs.filter (fun x => !(bad x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : bad x <;> simp [h, alternate] <;> omega

private theorem mass_map (p : List Nat) (xs : List (List Nat)) :
    mass (xs.map (p ++ ·)) = xs.length * p.length + mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    simp only [mass, List.map_cons, List.sum_cons, List.length_append,
      List.length_cons, Nat.succ_mul] at ih ⊢
    omega

private theorem mass_append (xs ys : List (List Nat)) :
    mass (xs ++ ys) = mass xs + mass ys := by
  simp [mass]

/-- Every unblocked tail is taken on exactly one of the two parities. -/
theorem contact_count (bad : Nat → Bool) (pieces : List (List Nat)) :
    2 * mass (picks bad pieces) =
      (picks bad pieces).length * (pieces.flatten.filter (fun x => !(bad x))).length := by
  induction pieces with
  | nil => rfl
  | cons p ps ih =>
    rw [picks, mass_append, mass_map, mass_map, List.length_append,
      List.length_map, List.length_map, List.flatten_cons, List.filter_append,
      List.length_append, ← alternate_count]
    simp only [Nat.mul_add, Nat.add_mul]
    omega

private theorem replicated_count (bad : Nat → Bool) (pieces before : List (List Nat))
    (copies : Nat) (fair : before.Perm (List.replicate copies (picks bad pieces)).flatten) :
    2 * mass before = before.length * (pieces.flatten.filter (fun x => !(bad x))).length := by
  have move : mass before = mass (List.replicate copies (picks bad pieces)).flatten :=
    (fair.map List.length).sum_nat
  rw [move, fair.length_eq]
  clear move fair
  induction copies with
  | zero => simp [mass]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, mass_append, List.length_append,
      Nat.mul_add, contact_count, ih, Nat.add_mul]

private theorem split_count (bad : Nat → Bool) (xs : List Nat) :
    (xs.filter bad).length + (xs.filter (fun x => !(bad x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : bad x <;> simp [h] <;> omega

/-- Equation (6), without division. The fixed blocked set may include up to
4N/h arrows meeting dummies and N/h periodic exclusions. The expected
trimming loss may be 2N/h. The extra randomness can affect trimming, but
before trimming each parity vector must occur equally often. -/
theorem trimmed_contacts (bad : Nat → Bool) (pieces before kept : List (List Nat))
    (N h F s copies : Nat) (live : pieces.flatten.length + 2 * F + s + 1 = N)
    (splits : s ≤ 2) (blocked : h * (pieces.flatten.filter bad).length ≤ 5 * N)
    (fair : before.Perm (List.replicate copies (picks bad pieces)).flatten)
    (cost : h * (mass before - mass kept) ≤ 2 * N * before.length) :
    h * N * before.length ≤
      2 * h * (mass kept + before.length * F) + (3 * h + 10 * N) * before.length := by
  have cnt := replicated_count bad pieces before copies fair
  have split := split_count bad pieces.flatten
  have trim : h * mass before ≤ 2 * N * before.length + h * mass kept := by
    rw [Nat.mul_sub] at cost
    omega
  have basic : before.length * N ≤ 2 * mass before + before.length *
      (pieces.flatten.filter bad).length + 2 * (before.length * F) + 3 * before.length := by
    have := Nat.mul_le_mul_left before.length splits
    rw [cnt, ← live, ← split]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm before.length 2,
      Nat.mul_comm before.length 2] at *
    omega
  have total := Nat.mul_le_mul_left h basic
  have denied := Nat.mul_le_mul_right before.length blocked
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm h 2,
    Nat.mul_left_comm h 3,
    Nat.mul_assoc, Nat.mul_comm before.length] at total denied trim ⊢
  omega

theorem alternate_sublist (bad : Nat → Bool) (take : Bool) (xs : List Nat) :
    (alternate bad take xs).Sublist (xs.filter (fun x => !(bad x))) := by
  induction xs generalizing take with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    cases h : bad x
    · cases take
      · simpa [alternate, h] using (ih true).cons x
      · simpa [alternate, h] using (ih false).cons_cons x
    · simpa [alternate, h] using ih (!take)

private theorem picked_cons {bad : Nat → Bool} {p chosen : List Nat} {ps : List (List Nat)}
    (choice : chosen ∈ picks bad (p :: ps)) :
    ∃ (take : Bool) (rest : List Nat), rest ∈ picks bad ps ∧
      chosen = alternate bad take p ++ rest := by
  simp only [picks, List.mem_append, List.mem_map] at choice
  rcases choice with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact ⟨true, r, hr, rfl⟩
  · exact ⟨false, r, hr, rfl⟩

theorem picks_sublist {bad : Nat → Bool} {pieces : List (List Nat)} {chosen : List Nat}
    (choice : chosen ∈ picks bad pieces) :
    chosen.Sublist (pieces.flatten.filter (fun x => !(bad x))) := by
  induction pieces generalizing chosen with
  | nil =>
    simp [picks] at choice
    subst chosen
    exact List.Sublist.refl _
  | cons p ps ih =>
    obtain ⟨take, r, hr, rfl⟩ := picked_cons choice
    rw [List.flatten_cons, List.filter_append]
    exact (alternate_sublist bad take p).append (ih hr)

private theorem near_exclusion (bad : Nat → Bool) (take : Bool)
    (a b : Nat) (pre post : List Nat) (nd : (pre ++ a :: b :: post).Nodup)
    (left : a ∈ alternate bad take (pre ++ a :: b :: post))
    (right : b ∈ alternate bad take (pre ++ a :: b :: post)) : False := by
  induction pre generalizing take with
  | nil =>
    simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or] at nd
    rcases nd with ⟨⟨ab, ax⟩, bx, _⟩
    cases take
    · have h : a ∈ b :: post :=
        List.filter_sublist.mem ((alternate_sublist bad true (b :: post)).mem
          (by simpa [alternate] using left))
      exact (List.mem_cons.mp h).elim ab ax
    · have h : b ∈ alternate bad true post := by
        cases e : bad a <;> simpa [alternate, e, Ne.symm ab] using right
      exact bx (List.filter_sublist.mem ((alternate_sublist bad true post).mem h))
  | cons c pre ih =>
    rw [List.cons_append, List.nodup_cons] at nd
    have ca : a ≠ c := by intro e; subst c; exact nd.1 (by simp)
    have cb : b ≠ c := by intro e; subst c; exact nd.1 (by simp)
    apply ih (!take) nd.2
    · rw [List.cons_append, alternate] at left
      split at left <;> simpa [ca] using left
    · rw [List.cons_append, alternate] at right
      split at right <;> simpa [cb] using right

/-- Distinct IDs ensure no other piece can reintroduce a neighboring tail.
Arbitrary trimming, including after the parity coins are known, preserves
the exclusion. -/
theorem picks_separated {bad : Nat → Bool} {pieces : List (List Nat)} {chosen kept : List Nat}
    (nd : pieces.flatten.Nodup) (choice : chosen ∈ picks bad pieces)
    (trim : kept.Sublist chosen) (a b : Nat) (pre post : List Nat)
    (piece : pre ++ a :: b :: post ∈ pieces) (left : a ∈ kept) (right : b ∈ kept) : False := by
  replace left := trim.mem left
  replace right := trim.mem right
  clear trim kept
  induction pieces generalizing chosen with
  | nil => simp at piece
  | cons p ps ih =>
    rw [List.flatten_cons, List.nodup_append] at nd
    obtain ⟨take, r, hr, rfl⟩ := picked_cons choice
    have here := (alternate_sublist bad take p).trans List.filter_sublist
    have there := (picks_sublist hr).trans List.filter_sublist
    rcases List.mem_cons.mp piece with h | h
    · subst p
      have ha : a ∈ alternate bad take (pre ++ a :: b :: post) :=
        (List.mem_append.mp left).resolve_right (fun m => nd.2.2 a (by simp) a (there.mem m) rfl)
      have hb : b ∈ alternate bad take (pre ++ a :: b :: post) :=
        (List.mem_append.mp right).resolve_right (fun m => nd.2.2 b (by simp) b (there.mem m) rfl)
      exact near_exclusion bad take a b pre post nd.1 ha hb
    · have ha : a ∈ ps.flatten := List.mem_flatten.mpr ⟨_, h, by simp⟩
      have hb : b ∈ ps.flatten := List.mem_flatten.mpr ⟨_, h, by simp⟩
      exact ih nd.2.1 hr h
        ((List.mem_append.mp left).resolve_left (fun m => nd.2.2 a (here.mem m) a ha rfl))
        ((List.mem_append.mp right).resolve_left (fun m => nd.2.2 b (here.mem m) b hb rfl))

end BurntLimit
