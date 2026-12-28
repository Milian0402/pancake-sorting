import Contacts

/-!
Independent marks for selecting rows. All probabilities
are counts in an explicit finite product, with multiplicity. Row IDs
are indices below N, and each outgoing arc names the sender whose
selected arrow is deleted if the arc is cut.
-/

namespace BurntLimit.Trimming

abbrev Mark := Nat → Bool

private def set (i : Nat) (b : Bool) (c : Mark) : Mark :=
  fun j => if j = i then b else c j

/-- One marked and h - 1 unmarked extensions for every coordinate. -/
def marks (h : Nat) : List Nat → List Mark
  | [] => [fun _ => false]
  | i :: is =>
    let ws := marks h is
    ws.map (set i true) ++ (List.replicate (h - 1) (ws.map (set i false))).flatten

private def tally {α : Type} (ws : List α) (f : α → Nat) : Nat := (ws.map f).sum

private theorem tally_add {α : Type} (ws : List α) (f g : α → Nat) :
    tally ws (fun c => f c + g c) = tally ws f + tally ws g := by
  induction ws with
  | nil => rfl
  | cons c ws ih =>
    simp only [tally, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem tally_const {α : Type} (ws : List α) (k : Nat) :
    tally ws (fun _ => k) = ws.length * k := by
  induction ws with
  | nil => simp [tally]
  | cons c ws ih =>
    simp only [tally, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

private theorem tally_mono {α : Type} (ws : List α) {f g : α → Nat}
    (le : ∀ c, f c ≤ g c) : tally ws f ≤ tally ws g := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons c ws ih => exact Nat.add_le_add (le c) ih

private theorem tally_repeat {α : Type} (ws : List α) (f : α → Nat) (k : Nat) :
    tally (List.replicate k ws).flatten f = k * tally ws f := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    simp only [tally, List.replicate_succ, List.flatten_cons, List.map_append,
      List.sum_append, Nat.succ_mul] at ih ⊢
    omega

private theorem tally_cons (h i : Nat) (is : List Nat) (f : Mark → Nat) :
    tally (marks h (i :: is)) f =
      tally (marks h is) (fun c => f (set i true c)) +
      (h-1) * tally (marks h is) (fun c => f (set i false c)) := by
  simp only [marks, tally, List.map_append, List.sum_append, List.map_map]
  have r := tally_repeat ((marks h is).map (set i false)) f (h-1)
  simp only [tally, List.map_map] at r
  rw [r]
  rfl

theorem marks_length (h : Nat) (hp : 0 < h) (ids : List Nat) :
    (marks h ids).length = h ^ ids.length := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    have t := tally_cons h i is (fun _ => 1)
    simp only [tally_const, Nat.mul_one, ih, Nat.sub_mul, Nat.one_mul] at t
    have le := Nat.mul_le_mul_right (h ^ is.length) hp
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    omega

private def miss (rows : List Nat) (c : Mark) : Nat :=
  if rows.all (fun i => !(c i)) then 1 else 0

private theorem miss_set {i : Nat} {rows : List Nat} (hi : i ∉ rows)
    (b : Bool) (c : Mark) : miss rows (set i b c) = miss rows c := by
  have eq : rows.all (fun k => !(set i b c k)) = rows.all (fun k => !(c k)) := by
    simp only [List.all_eq]
    congr 1
    apply propext
    constructor <;> intro ok k hk
    · simpa [set, show k ≠ i by intro e; subst k; contradiction] using ok k hk
    · simpa [set, show k ≠ i by intro e; subst k; contradiction] using ok k hk
  unfold miss
  rw [eq]

/-- Every distinct list of tested coordinates has the product law,
independently of its order and of the number of untested coordinates. -/
private theorem miss_count (h : Nat) (hp : 0 < h) (ids rows : List Nat)
    (distinct : rows.Nodup) (valid : rows ⊆ ids) :
    h ^ rows.length * tally (marks h ids) (miss rows) =
      (h-1) ^ rows.length * (marks h ids).length := by
  induction ids generalizing rows with
  | nil =>
    have : rows = [] := by cases rows <;> simp_all
    subst rows
    simp [miss, tally, marks]
  | cons i is ih =>
    rw [tally_cons, marks_length h hp, List.length_cons, Nat.pow_succ, ← marks_length h hp is]
    by_cases hi : i ∈ rows
    · have perm := List.perm_cons_erase hi
      have disj : i ∉ rows.erase i := distinct.not_mem_erase
      have sub : rows.erase i ⊆ is := by
        intro j hj
        have yes := valid (List.erase_subset hj)
        rcases List.mem_cons.mp yes with hji | hj'
        · subst j; contradiction
        · exact hj'
      have eqRec := ih (rows.erase i) (distinct.erase i) sub
      have f (b : Bool) (c : Mark) :
          miss rows (set i b c) = if b then 0 else miss (rows.erase i) c := by
        rw [← miss_set disj b c]
        unfold miss
        rw [perm.all_eq]
        cases b <;> simp [set]
      simp only [f, ↓reduceIte, Bool.false_eq_true, tally_const, Nat.mul_zero,
        Nat.zero_add, perm.length_eq, List.length_cons, Nat.pow_succ]
      calc
        _ = (h ^ (rows.erase i).length * tally (marks h is) (miss (rows.erase i))) *
            (h * (h-1)) := by ac_rfl
        _ = _ := by rw [eqRec]; ac_rfl
    · have sub : rows ⊆ is := by
        intro j hj
        exact (List.mem_cons.mp (valid hj)).resolve_left (by intro eq; subst j; contradiction)
      have eqRec := ih rows distinct sub
      simp only [miss_set hi]
      have ident (x : Nat) : x + (h-1)*x = h*x := by
        have y := Nat.mul_le_mul_right x hp
        rw [Nat.sub_mul, Nat.one_mul]
        omega
      rw [ident, Nat.mul_left_comm, eqRec]
      ac_rfl

/-- A Bernoulli inequality, with no division or real arithmetic. -/
theorem long_run (h : Nat) (hp : 0 < h) : h * (h-1) ^ (h*h) ≤ h ^ (h*h) := by
  have bound (k : Nat) : (h+k) * (h-1)^k ≤ h * h^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have le : (h+k+1) * (h-1) ≤ (h+k) * h := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one]
        have := Nat.mul_le_mul_left (h+k) hp
        omega
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.add_assoc, Nat.mul_comm ((h-1)^k),
        ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ le)
        (by simpa only [Nat.mul_assoc, Nat.mul_left_comm h, Nat.mul_comm h] using
          Nat.mul_le_mul_right h ih)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) (bound (h*h))

private theorem marked_count (h : Nat) (hp : 0 < h) (ids : List Nat)
    {i : Nat} (hi : i ∈ ids) :
    h * tally (marks h ids) (fun c => if c i then 1 else 0) = (marks h ids).length := by
  have one := miss_count h hp ids [i] (by simp) (by simpa using hi)
  have both := tally_add (marks h ids) (fun c => if c i then 1 else 0) (miss [i])
  have eq : (fun c : Mark => (if c i then 1 else 0) + miss [i] c) = (fun _ => 1) := by
    funext c
    cases t : c i <;> simp [miss, t]
  rw [eq, tally_const, Nat.mul_one] at both
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_one, Nat.sub_mul, Nat.one_mul] at one
  have z := congrArg (h * ·) both
  simp only [Nat.mul_add] at z
  have := Nat.mul_le_mul_right (marks h ids).length hp
  omega

private theorem misses_rare (h : Nat) (hp : 0 < h) (ids rows : List Nat)
    (distinct : rows.Nodup) (valid : rows ⊆ ids) (full : rows.length = h*h) :
    h * tally (marks h ids) (miss rows) ≤ (marks h ids).length := by
  have eq := miss_count h hp ids rows distinct valid
  rw [full] at eq
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := h*h) hp)
  rw [Nat.mul_left_comm, eq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (long_run h hp)

/-- An arc of the functional dependency graph. Its sender is an arrow
in the selection made before the mark experiment. -/
structure Arc where
  dst : Nat
  sender : Nat

abbrev Graph := Nat → Option Arc

/-- Up to k consecutive origins from the starting row. -/
def origins (g : Graph) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, i => match g i with
    | none => []
    | some a => i :: origins g k a.dst

def cut (h : Nat) (ids : List Nat) (g : Graph) (c : Mark) (i : Nat) : Bool :=
  let w := origins g (h*h) i
  c i || (decide (w.length = h*h ∧ w.Nodup ∧ w ⊆ ids) && w.all (fun r => !(c r)))

private theorem cut_rare (h : Nat) (hp : 0 < h) (ids : List Nat)
    (g : Graph) {i : Nat} (hi : i ∈ ids) :
    h * tally (marks h ids) (fun c => if cut h ids g c i then 1 else 0) ≤
      2 * (marks h ids).length := by
  let w := origins g (h*h) i
  have one := marked_count h hp ids hi
  by_cases ok : w.length = h*h ∧ w.Nodup ∧ w ⊆ ids
  · have two := misses_rare h hp ids w ok.2.1 ok.2.2 ok.1
    have le : tally (marks h ids) (fun c => if cut h ids g c i then 1 else 0) ≤
        tally (marks h ids) (fun c => (if c i then 1 else 0) + miss w c) := by
      apply tally_mono
      intro c
      change (if c i || (decide (w.length = h*h ∧ w.Nodup ∧ w ⊆ ids) &&
        w.all (fun r => !(c r))) then 1 else 0) ≤ _
      cases ci : c i <;> simp [miss, ok]
    rw [tally_add] at le
    have t := Nat.mul_le_mul_left h le
    rw [Nat.mul_add] at t
    omega
  · unfold w at ok
    simp only [cut, decide_eq_false ok, Bool.false_and, Bool.or_false]
    omega

/-- A directed walk is represented by its list of consecutive arc
origins, with an outgoing arc required even at the last entry. -/
inductive Walk (g : Graph) : Nat → List Nat → Prop
  | stop (i : Nat) : Walk g i []
  | step {i : Nat} {a : Arc} {rest : List Nat}
      (edge : g i = some a) (tail : Walk g a.dst rest) : Walk g i (i :: rest)

def remaining (h : Nat) (ids : List Nat) (g : Graph) (c : Mark) : Graph :=
  fun i => if cut h ids g c i then none else g i

variable {g : Graph} {h : Nat} {ids : List Nat} {c : Mark} {i : Nat} {w : List Nat}

private theorem walk_origin (p : Walk (remaining h ids g c) i w) :
    origins g w.length i = w ∧ ∀ j ∈ w, cut h ids g c j = false := by
  induction p with
  | stop => exact ⟨rfl, by simp⟩
  | @step i a rest edge _ ih =>
    unfold remaining at edge
    split at edge
    · contradiction
    · rename_i uncut
      simp only [origins, edge, ih.1, List.mem_cons]
      refine ⟨trivial, ?_⟩
      intro j hj
      rcases hj with rfl | m
      · exact Bool.eq_false_iff.mpr uncut
      · exact ih.2 j m

/-- No outcome of the marks admits h² distinct consecutive origins
inside the row universe after cutting. -/
theorem no_long_walk (hp : 0 < h) (p : Walk (remaining h ids g c) i w)
    (valid : w ⊆ ids) (nd : w.Nodup) (long : w.length = h*h) : False := by
  obtain ⟨path, uncut⟩ := walk_origin p
  rw [long] at path
  have start : i ∈ w := by
    cases p with
    | stop =>
      have := Nat.mul_pos hp hp
      simp only [List.length_nil] at long
      omega
    | step => simp
  have clear : w.all (fun r => !(c r)) = true := by
    refine List.all_eq_true.mpr ?_
    intro j hj
    have t := uncut j hj
    simp only [cut, Bool.or_eq_false_iff] at t
    simp [t.1]
  have first := uncut i start
  simp only [cut, path, decide_eq_true (show w.length = h*h ∧ w.Nodup ∧ w ⊆ ids from
      ⟨long,nd,valid⟩), clear, Bool.true_and, Bool.or_true] at first
  contradiction

/-- Delete the sender associated to each cut arc, without changing
the preliminary dependency graph during this pass. -/
def prune (h : Nat) (ids : List Nat) (g : Graph) (c : Mark) :
    List Nat → List Nat → List Nat
  | [], chosen => chosen
  | j :: js, chosen =>
    let rest := prune h ids g c js chosen
    match g j with
    | none => rest
    | some a => if cut h ids g c j then rest.erase a.sender else rest

theorem prune_sublist (h : Nat) (ids : List Nat) (g : Graph) (c : Mark)
    (js chosen : List Nat) : (prune h ids g c js chosen).Sublist chosen := by
  induction js with
  | nil => exact List.Sublist.refl _
  | cons j js ih =>
    rw [prune]
    cases g j with
    | none => exact ih
    | some a =>
      dsimp
      split
      · exact List.erase_sublist.trans ih
      · exact ih

theorem sender_retains_arc {js chosen : List Nat} {a : Arc} (nd : chosen.Nodup)
    (here : i ∈ js) (edge : g i = some a)
    (alive : a.sender ∈ prune h ids g c js chosen) : remaining h ids g c i = some a := by
  induction js with
  | nil => contradiction
  | cons j js ih =>
    rw [prune] at alive
    rcases List.mem_cons.mp here with eq | later
    · subst j
      simp only [edge] at alive
      unfold remaining
      split
      · rename_i dropped
        rw [if_pos dropped] at alive
        exact False.elim (((prune_sublist _ _ _ _ _ _).nodup nd).not_mem_erase alive)
      · exact edge
    · apply ih later
      cases e : g j with
      | none => simpa only [e] using alive
      | some b =>
        simp only [e] at alive
        split at alive
        · exact List.erase_subset alive
        · exact alive

private theorem lost_le (h : Nat) (ids : List Nat) (g : Graph)
    (c : Mark) (js chosen : List Nat) :
    chosen.length ≤ (prune h ids g c js chosen).length +
      tally js (fun j => if cut h ids g c j then 1 else 0) := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    have er (xs : List Nat) (k : Nat) : xs.length ≤ (xs.erase k).length + 1 := by
      by_cases mm : k ∈ xs
      · rw [List.length_erase_of_mem mm]; omega
      · rw [List.erase_of_not_mem mm]; omega
    rw [prune]
    simp only [tally, List.map_cons, List.sum_cons] at ih ⊢
    cases g j with
    | none => dsimp; omega
    | some a =>
      have := er (prune h ids g c js chosen) a.sender
      dsimp
      split <;> omega

private theorem tally_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    tally xs (fun x => tally ys (f x)) = tally ys (fun y => tally xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (show 0 = tally ys (fun _ => 0) by rw [tally_const, Nat.mul_zero])
  | cons x xs ih =>
    have cons {γ : Type} (l : List γ) (a : γ) (t : γ → Nat) :
        tally (a :: l) t = t a + tally l t := rfl
    simp only [cons, tally_add, ih]

private theorem tally_mul {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    k * tally xs f = tally xs (fun x => k * f x) := by
  induction xs with
  | nil => exact Nat.mul_zero _
  | cons x xs ih =>
    simp only [tally, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    rw [ih]

/-- At fixed preliminary choices, the total loss scaled by h is
at most twice the row budget per outcome. -/
theorem prune_cost (h : Nat) (hp : 0 < h) (ids : List Nat)
    (g : Graph) (chosen : List Nat) :
    h * ((marks h ids).length * chosen.length) ≤
      h * mass ((marks h ids).map (fun c => prune h ids g c ids chosen)) +
      2 * ids.length * (marks h ids).length := by
  have t := tally_mono (marks h ids) (fun c => lost_le h ids g c ids chosen)
  rw [tally_const, tally_add, tally_swap] at t
  have r := Nat.mul_le_mul_left h t
  rw [Nat.mul_add, tally_mul ids] at r
  have local_bound (js : List Nat) (sub : js ⊆ ids) :
      tally js (fun j => h * tally (marks h ids) (fun c => if cut h ids g c j then 1 else 0)) ≤
        2 * js.length * (marks h ids).length := by
    induction js with
    | nil => simp [tally]
    | cons j js ih =>
      have rc := cut_rare h hp ids g (sub (by simp : j ∈ j :: js))
      have step := ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))
      simp only [tally, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ,
        Nat.add_mul] at rc step ⊢
      omega
  have eq : mass ((marks h ids).map (fun c => prune h ids g c ids chosen)) =
      tally (marks h ids) (fun c => (prune h ids g c ids chosen).length) := by
    simp [mass, tally, Function.comp_def]
  rw [eq]
  exact Nat.le_trans r (Nat.add_le_add_left (local_bound ids (by intro j hj; exact hj)) _)

abbrev Trial := List Nat × Mark

/-- Each parity vector is paired with all mark outcomes. The row
graph may be an arbitrary function of the selected arrows. -/
def samples (h : Nat) (ids : List Nat) (choices : List (List Nat)) : List Trial :=
  (marks h ids).flatMap (fun c => choices.map (fun xs => (xs, c)))

def keep (h : Nat) (ids : List Nat) (graph : List Nat → Graph) (t : Trial) : List Nat :=
  prune h ids (graph t.1) t.2 ids t.1

theorem samples_fair (h : Nat) (ids : List Nat) (choices : List (List Nat)) :
    (samples h ids choices).map Prod.fst =
      (List.replicate (marks h ids).length choices).flatten := by
  unfold samples
  induction marks h ids with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.map_append, List.map_map, ih]
    simp [Function.comp_def, List.replicate_succ]

private theorem sample_mass (h : Nat) (ids : List Nat) (choices : List (List Nat))
    (f : Trial → List Nat) :
    mass ((samples h ids choices).map f) =
      tally choices (fun xs => tally (marks h ids) (fun c => (f (xs,c)).length)) := by
  rw [tally_swap]
  unfold samples
  induction marks h ids with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, mass, List.map_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, tally, List.sum_cons] at ih ⊢
    rw [ih]

/-- The expected contact loss bound for *all* choices at once. -/
theorem samples_cost (h : Nat) (hp : 0 < h) (ids : List Nat)
    (choices : List (List Nat)) (graph : List Nat → Graph) :
    h * (mass ((samples h ids choices).map Prod.fst) -
      mass ((samples h ids choices).map (keep h ids graph))) ≤
      2 * ids.length * (samples h ids choices).length := by
  have len : (samples h ids choices).length = choices.length * (marks h ids).length := by
    unfold samples
    induction marks h ids with
    | nil => simp
    | cons c cs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
        Nat.mul_succ, Nat.add_comm]
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add, sample_mass, sample_mass, len]
  clear len
  induction choices with
  | nil => simp [tally]
  | cons xs rest ih =>
    have one := prune_cost h hp ids (graph xs) xs
    rw [← tally_const (marks h ids) xs.length] at one
    simp only [tally, mass, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, keep, List.length_cons, Nat.succ_mul, Nat.mul_add] at ih one ⊢
    omega

/-- Natural-number indexing, as used in the diameter reduction. -/
def trialAt (ts : List Trial) (j : Nat) : Trial :=
  ts[j]?.getD ([], fun _ => false)

theorem trials_map (ts : List Trial) (f : Trial → List Nat) :
    (List.range ts.length).map (fun j => f (trialAt ts j)) = ts.map f := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  have hu : j < ts.length := by simpa using hj'
  simp [trialAt, List.getElem?_eq_getElem hu]

/-- Instantiate positivity, fairness and trimming in the diameter
reduction directly from the independent experiment. -/
theorem sample_fields (h N : Nat) (hp : 0 < h) (bad : Nat → Bool)
    (pieces : List (List Nat)) (graph : List Nat → Graph) :
    let ts := samples h (List.range N) (picks bad pieces)
    let trials := List.range ts.length
    let before := fun i => (trialAt ts i).1
    let kept := fun i => keep h (List.range N) graph (trialAt ts i)
    trials ≠ [] ∧
    (trials.map before).Perm (List.replicate (h ^ N) (picks bad pieces)).flatten ∧
    h * (mass (trials.map before) - mass (trials.map kept)) ≤ 2 * N * trials.length ∧
    ∀ i, (kept i).Sublist (before i) := by
  intro ts trials before kept
  have fair := samples_fair h (List.range N) (picks bad pieces)
  rw [marks_length h hp, List.length_range] at fair
  have eq : trials.map before = ts.map Prod.fst := trials_map ts Prod.fst
  have eq' : trials.map kept = ts.map (keep h (List.range N) graph) := trials_map ts _
  rw [eq, eq']
  refine ⟨?_, List.Perm.of_eq fair, ?_, fun _ => prune_sublist _ _ _ _ _ _⟩
  · intro empty
    have length := congrArg List.length (eq.trans fair)
    rw [empty, List.map_nil, List.length_nil] at length
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.pow_pos (n := N) hp))
    rw [hk, List.replicate_succ, List.flatten_cons, List.length_append, picks_length] at length
    have := Nat.pow_pos (n := pieces.length) (show 0 < 2 by decide)
    omega
  · have cost := samples_cost h hp (List.range N) (picks bad pieces) graph
    rw [List.length_range] at cost
    unfold trials
    rw [List.length_range]
    exact cost

/-! ### Size of a dependency component -/

/-- A connection may traverse dependencies in either direction. -/
inductive Connected (g : Graph) : Nat → Nat → Prop
  | refl (i : Nat) : Connected g i i
  | forward {i j : Nat} {a : Arc} :
      Connected g i j → g j = some a → Connected g i a.dst
  | backward {i j : Nat} {a : Arc} :
      Connected g i a.dst → g j = some a → Connected g i j

private inductive Reach (g : Graph) : Nat → Nat → Prop
  | refl (i : Nat) : Reach g i i
  | step {i j : Nat} {a : Arc} :
      g i = some a → Reach g a.dst j → Reach g i j

variable {j k : Nat} {a : Arc}

private theorem Reach.trans (p : Reach g i j) (q : Reach g j k) : Reach g i k := by
  induction p with
  | refl => exact q
  | step e _ ih => exact .step e (ih q)

private theorem Reach.compare (p : Reach g i j) (q : Reach g i k) :
    Reach g j k ∨ Reach g k j := by
  induction p with
  | refl => exact .inl q
  | step e r ih =>
    cases q with
    | refl => exact .inr (.step e r)
    | step e' s =>
      obtain rfl := Option.some.inj (e.symm.trans e')
      exact ih s

/-- Two vertices in a functional graph component have a common
descendant, even when the component contains a cycle. -/
private theorem meet (p : Connected g i j) : ∃ t, Reach g i t ∧ Reach g j t := by
  induction p with
  | refl => exact ⟨i,.refl i,.refl i⟩
  | @forward j a _ e ih =>
    obtain ⟨t, x, y⟩ := ih
    rcases y.compare (.step e (.refl a.dst)) with ahead | behind
    · exact ⟨a.dst, x.trans ahead, .refl _⟩
    · exact ⟨t, x, behind⟩
  | backward _ e ih =>
    obtain ⟨t,x,y⟩ := ih
    exact ⟨t,x,.step e y⟩

private inductive Route (g : Graph) : Nat → Nat → List Nat → Prop
  | refl (i : Nat) : Route g i i []
  | step {i j : Nat} {a : Arc} {xs : List Nat} :
      g i = some a → Route g a.dst j xs → Route g i j (i :: xs)

private theorem Route.suffix (p : Route g i j w) (nd : w.Nodup) (hit : k ∈ w) :
    ∃ ys, Route g k j ys ∧ ys.Nodup := by
  induction p with
  | refl => contradiction
  | step e r ih =>
    rcases List.mem_cons.mp hit with rfl | m
    · exact ⟨_, .step e r, nd⟩
    · exact ih (List.nodup_cons.mp nd).2 m

private theorem Reach.simple (p : Reach g i j) : ∃ w, Route g i j w ∧ w.Nodup := by
  induction p with
  | refl => exact ⟨[], .refl _, by simp⟩
  | @step i j a e _ ih =>
    obtain ⟨w,r,nd⟩ := ih
    by_cases hit : i ∈ w
    · exact r.suffix nd hit
    · exact ⟨_, .step e r, List.nodup_cons.mpr ⟨hit,nd⟩⟩

private theorem Route.prefixWalk (p : Route g i j w) (r : Nat) :
    Walk g i (w.take r) := by
  induction p generalizing r with
  | refl => simpa using (Walk.stop (g := g) _)
  | step e _ ih =>
    cases r with
    | zero => exact .stop _
    | succ r => exact .step e (ih r)

private theorem Route.valid (p : Route g i j w) (inside : ∀ x a, g x = some a → x ∈ ids) :
    w ⊆ ids := by
  induction p with
  | refl => simp
  | step e _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact inside _ _ e
    · exact ih hm

private theorem short (hp : 0 < h) (inside : ∀ x a, g x = some a → x ∈ ids)
    (p : Reach (remaining h ids g c) i j) :
    ∃ w, Route (remaining h ids g c) i j w ∧ w.length < h*h := by
  obtain ⟨w,r,nd⟩ := p.simple
  refine ⟨w, r, ?_⟩
  apply Nat.lt_of_not_ge
  intro long
  have good : w ⊆ ids := r.valid (by
    intro x a edge
    unfold remaining at edge
    split at edge
    · contradiction
    · exact inside x a edge)
  exact no_long_walk hp (r.prefixWalk (h*h))
    (List.Subset.trans (List.take_subset _ _) good) ((List.take_sublist _ _).nodup nd)
    (by rw [List.length_take, Nat.min_eq_left long])

private def ball (neighbors : Nat → List Nat) : Nat → Nat → List Nat
  | 0, i => [i]
  | r+1, i => (i :: neighbors i).flatMap (ball neighbors r)

private theorem ball_small (neighbors : Nat → List Nat) (d : Nat)
    (degree : ∀ x, (neighbors x).length ≤ d) (r i : Nat) :
    (ball neighbors r i).length ≤ (d+1)^r := by
  induction r generalizing i with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    have step (xs : List Nat) :
        (xs.flatMap (ball neighbors r)).length ≤ xs.length * (d+1)^r := by
      induction xs with
      | nil => simp
      | cons x xs recHyp =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
        exact Nat.add_le_add recHyp (ih x)
    rw [ball, Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans (step _) (Nat.mul_le_mul_right _ (Nat.succ_le_succ (degree i)))

variable {neighbors : Nat → List Nat} {x r : Nat}

private theorem ball_self (r : Nat) : i ∈ ball neighbors r i := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    rw [ball]
    exact List.mem_flatMap.mpr ⟨i, by simp, ih⟩

private theorem ball_next (adj : j ∈ neighbors i) (hit : x ∈ ball neighbors r j) :
    x ∈ ball neighbors (r+1) i := by
  rw [ball]
  exact List.mem_flatMap.mpr ⟨j, by simp [adj], hit⟩

private theorem ball_mono (hit : x ∈ ball neighbors r i) (le : r ≤ k) :
    x ∈ ball neighbors k i := by
  induction le with
  | refl => exact hit
  | step _ ih =>
    rw [ball]
    exact List.mem_flatMap.mpr ⟨i, by simp, ih⟩

private theorem Route.outward (p : Route g i j w)
    (touch : ∀ y b, g y = some b → b.dst ∈ neighbors y ∧ y ∈ neighbors b.dst)
    (hit : x ∈ ball neighbors r j) : x ∈ ball neighbors (r + w.length) i := by
  induction p with
  | refl => exact hit
  | step e _ ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    exact ball_next (touch _ _ e).1 (ih hit)

private theorem Route.inward (p : Route g i j w)
    (touch : ∀ y b, g y = some b → b.dst ∈ neighbors y ∧ y ∈ neighbors b.dst)
    (hit : x ∈ ball neighbors r i) : x ∈ ball neighbors (r + w.length) j := by
  induction p generalizing r with
  | refl => exact hit
  | step e _ ih =>
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]
    exact ih (ball_next (touch _ _ e).2 hit)

/-- For any realization, a bounded indegree and the functional
outgoing arc rule suffice to cover the entire remaining component by
a list of length bounded solely in terms of h. No acyclicity needed. -/
theorem component_bound (hp : 0 < h) (inside : ∀ y b, g y = some b → y ∈ ids)
    (incoming : Nat → List Nat) (bound : ∀ y, (incoming y).length ≤ h)
    (preds : ∀ y b, g y = some b → y ∈ incoming b.dst) (c : Mark) (i : Nat) :
    ∃ vs : List Nat, vs.length ≤ (h+2)^(h*h+h*h) ∧
      ∀ j, Connected (remaining h ids g c) i j → j ∈ vs := by
  let adj := fun y => match g y with
    | none => incoming y
    | some b => b.dst :: incoming y
  have degree (y : Nat) : (adj y).length ≤ h + 1 := by
    unfold adj
    cases g y with
    | none => exact Nat.le_succ_of_le (bound y)
    | some b => exact Nat.succ_le_succ (bound y)
  have touch (y : Nat) (b : Arc) (e : remaining h ids g c y = some b) :
      b.dst ∈ adj y ∧ y ∈ adj b.dst := by
    unfold remaining at e
    split at e
    · contradiction
    · have pred := preds y b e
      refine ⟨by simp [adj, e], ?_⟩
      unfold adj
      cases g b.dst <;> simp [pred]
  refine ⟨_, ball_small adj (h+1) degree (h*h+h*h) i, ?_⟩
  intro j connected
  obtain ⟨t, p, q⟩ := meet connected
  obtain ⟨u, up, ul⟩ := short hp inside p
  obtain ⟨v, vp, vl⟩ := short hp inside q
  exact ball_mono (up.outward touch (vp.inward touch (ball_self 0))) (by omega)

/-- Recomputing dependencies may split old rows into fragments.
An edge between fragments must correspond to an old dependency whose
responsible sender survived. Such an edge connects old rows that are
still connected in the trimmed graph. -/
def Refines (ids kept : List Nat) (g fresh : Graph) (old : Nat → Nat) : Prop :=
  ∀ y b, fresh y = some b →
    old y ∈ ids ∧ ∃ a, g (old y) = some a ∧ a.dst = old b.dst ∧ a.sender ∈ kept

private theorem project {chosen : List Nat} {fresh : Graph} {old : Nat → Nat}
    (nd : chosen.Nodup) (refineRows : Refines ids (prune h ids g c ids chosen) g fresh old)
    (p : Connected fresh i j) :
    Connected (remaining h ids g c) (old i) (old j) := by
  induction p with
  | refl => exact .refl _
  | forward _ edge ih =>
    obtain ⟨hit,a,e,dst,alive⟩ := refineRows _ _ edge
    rw [← dst]
    exact .forward ih (sender_retains_arc nd hit e alive)
  | backward _ edge ih =>
    obtain ⟨hit,a,e,dst,alive⟩ := refineRows _ _ edge
    rw [← dst] at ih
    exact .backward ih (sender_retains_arc nd hit e alive)

/-- The same bound up to the maximum number of fragments per row
holds for the recomputed graph under the local edge projection rule. -/
theorem fragment_bound (hp : 0 < h) (inside : ∀ y b, g y = some b → y ∈ ids)
    (incoming : Nat → List Nat) (bound : ∀ y, (incoming y).length ≤ h)
    (preds : ∀ y b, g y = some b → y ∈ incoming b.dst)
    {chosen : List Nat} {fresh : Graph} {old : Nat → Nat} (nd : chosen.Nodup)
    (refineRows : Refines ids (prune h ids g c ids chosen) g fresh old)
    (frags : Nat → List Nat) (few : ∀ y, (frags y).length ≤ h) (i : Nat) :
    ∃ vs : List Nat, vs.length ≤ (h+2)^(h*h+h*h) * h ∧
      ∀ j, j ∈ frags (old j) → Connected fresh i j → j ∈ vs := by
  obtain ⟨rows, size, cover⟩ := component_bound hp inside incoming bound preds c (old i)
  have length (xs : List Nat) : (xs.flatMap frags).length ≤ xs.length * h := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (few x)
  refine ⟨rows.flatMap frags, Nat.le_trans (length rows) (Nat.mul_le_mul_right h size), ?_⟩
  intro j hit connected
  exact List.mem_flatMap.mpr ⟨old j, cover _ (project nd refineRows connected), hit⟩

/-- Equation (6) for the concrete parity-and-mark experiment, with
no further hypothesis about the expected number of cuts. -/
theorem contact_gain (h N F s : Nat) (hp : 0 < h) (bad : Nat → Bool)
    (pieces : List (List Nat)) (graph : List Nat → Graph)
    (live : pieces.flatten.length + 2 * F + s + 1 = N) (splits : s ≤ 2)
    (blocked : h * (pieces.flatten.filter bad).length ≤ 5 * N) :
    let ts := samples h (List.range N) (picks bad pieces)
    h * N * ts.length ≤
      2 * h * (mass (ts.map (keep h (List.range N) graph)) + ts.length * F) +
        (3 * h + 10 * N) * ts.length := by
  intro ts
  have fair := samples_fair h (List.range N) (picks bad pieces)
  have cost := samples_cost h hp (List.range N) (picks bad pieces) graph
  rw [List.length_range] at cost
  have t := trimmed_contacts bad pieces (ts.map Prod.fst)
    (ts.map (keep h (List.range N) graph)) N h F s (marks h (List.range N)).length
    live splits blocked (List.Perm.of_eq fair) (by rw [List.length_map]; exact cost)
  rw [List.length_map] at t
  exact t

end BurntLimit.Trimming
