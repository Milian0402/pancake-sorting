import Std
/-!
The role calculation for the signed two-phase construction.

All sums are unnormalised integer counts over equiprobable outcomes. A path
runs between inactive slots A and B. Its interior rows may have arbitrary
orientations. Early opening at A is optional. Only the orientation of a
singleton at B may still need choosing. A fixed coin at each endpoint gives
exact compensation for all finite lists of trials.

The balance theorem takes the physical decomposition into paths and the
availability of a singleton on at least half the outcomes as hypotheses.
It does not prove the geometry, collision bounds, or the joining lemma.
-/
namespace Balance

/-- A positive role is an output. A negative role is an input. -/
def sign (s : Bool) : Int := if s then 1 else -1

@[simp] theorem sign_not (s : Bool) : sign (!s) = -sign s := by
  cases s <;> decide

/-- A target role and its class. -/
structure Port where
  win : Nat
  dir : Bool

def Port.flip (a : Port) : Port := ⟨a.win, !a.dir⟩

/-- A single incidence of an input row with a target row. -/
structure Slot where
  early : Bool
  p : Bool
  q : Port

inductive Side | P | Q

/-- Sample the signed contribution of one incidence to one cell. -/
def read (side : Side) (early : Bool) (win : Nat) (x : Slot) : Int :=
  if x.early = early ∧ x.q.win = win then
    match side with
    | .P => sign x.p
    | .Q => sign x.q.dir
  else 0

def cell (side : Side) (early : Bool) (win : Nat) (xs : List Slot) : Int :=
  (xs.map (read side early win)).sum

theorem cell_append (side : Side) (e : Bool) (w : Nat) (xs ys : List Slot) :
    cell side e w (xs ++ ys) = cell side e w xs + cell side e w ys := by
  simp [cell, List.sum_append]

/-- Every intervening target singleton uses the window of A.
The pair (r,s) stores the right sign of a late input row and the sign
there of its incident target singleton. The latter flips for the next row. -/
def late (a b : Port) (last : Bool) : List (Bool × Bool) → List Slot
  | [] => [⟨false, !last, a⟩, ⟨false, last, b⟩]
  | (r,s) :: tail =>
    ⟨false, !r, a⟩ :: ⟨false, r, ⟨a.win, s⟩⟩ ::
      late ⟨a.win, !s⟩ b last tail

def charge (w : Nat) (q : Port) : Int := if q.win = w then sign q.dir else 0

def residual (a b : Port) (w : Nat) (z : Int) : Int :=
  (if b.win = w then z else 0) - (if a.win = w then z else 0)

/-- At any target window, intermediate signs telescope on both sides. -/
theorem late_cells (a b : Port) (last : Bool) (inner : List (Bool × Bool))
    (e : Bool) (w : Nat) :
    cell .P e w (late a b last inner) = (if e then 0 else residual a b w (sign last)) ∧
    cell .Q e w (late a b last inner) = (if e then 0 else charge w a + charge w b) := by
  induction inner generalizing a with
  | nil =>
    cases e <;> by_cases ha : a.win = w <;> by_cases hb : b.win = w <;>
      simp [late, cell, read, residual, charge, ha, hb] <;> omega
  | cons pair tail ih =>
    obtain ⟨r,s⟩ := pair
    obtain ⟨hp,hq⟩ := ih ⟨a.win,!s⟩
    unfold cell at hp hq ⊢
    rw [late, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hp,
        List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hq]
    cases e <;> by_cases ha : a.win = w <;>
      simp [read, charge, residual, ha] <;> omega

/-- A trial fixes the early choice and all nonterminal row directions.
A missing last direction means B belongs to a freely orientable singleton. -/
structure Trial where
  early : Option Bool
  inner : List (Bool × Bool)
  fixed : Option Bool

structure World where
  trial : Trial
  last : Bool

/-- If the first input singleton opens early, the first target singleton
uses the opposite role at that cut. Its partner inherits A's original role. -/
def trace (a b : Port) (x : World) : List Slot :=
  match x.trial.early with
  | none => late a b x.last x.trial.inner
  | some r =>
    ⟨true, !r, a⟩ :: ⟨true, r, a.flip⟩ :: late a b x.last x.trial.inner

theorem path_cells (a b : Port) (x : World) (e : Bool) (w : Nat) :
    cell .P e w (trace a b x) = (if e then 0 else residual a b w (sign x.last)) ∧
    cell .Q e w (trace a b x) = (if e then 0 else charge w a + charge w b) := by
  have h := late_cells a b x.last x.trial.inner e w
  unfold trace
  cases x.trial.early with
  | none => exact h
  | some r =>
    obtain ⟨hp,hq⟩ := h
    unfold cell at hp hq ⊢
    simp only [List.map_cons, List.sum_cons, hp, hq]
    by_cases hw : a.win = w <;> cases e <;>
      simp [read, Port.flip, hw] <;> omega

def free (ts : List Trial) : Nat := ts.countP (fun t => t.fixed.isNone)

/-- Pair the outcomes differing only in the parity coin at the last
arrow's tail. The arrow cannot survive on both trials of a pair.
Any further trimming preserves the required lower bound. -/
theorem fair_offsets (ts : List Trial) (pairs : List (Trial × Trial))
    (p : ts.Perm (pairs.flatMap fun q => [q.1,q.2]))
    (one : ∀ q ∈ pairs, q.1.fixed = none ∨ q.2.fixed = none) :
    ts.length ≤ 2 * free ts := by
  unfold free
  rw [p.length_eq, p.countP_eq]
  clear p
  induction pairs with
  | nil => simp
  | cons q qs ih =>
    have rest := ih (fun w hw => one w (List.mem_cons_of_mem _ hw))
    have step := one q (List.mem_cons_self ..)
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, List.countP_cons]
    rcases step with left | right
    · simp [left] at rest ⊢; omega
    · simp [right] at rest ⊢; omega

def forced (ts : List Trial) : Int :=
  (ts.map (fun t => (t.fixed.map sign).getD 0)).sum

def terminal (xs : List World) : Int := (xs.map (fun x => sign x.last)).sum

theorem forced_bound (ts : List Trial) :
    forced ts + free ts ≤ ts.length ∧ -forced ts + free ts ≤ ts.length := by
  induction ts with
  | nil => decide
  | cons t ts ih =>
    unfold forced free at ih ⊢
    cases h : t.fixed with
    | none => simp [h]; omega
    | some b => cases b <;> simp [h, sign] <;> omega

/-- The same a positive tickets and b negative tickets for every free trial.
Forced trials keep their direction on all a+b tickets. -/
def tickets (a b : Nat) (t : Trial) : List World :=
  match t.fixed with
  | none => List.replicate a ⟨t,true⟩ ++ List.replicate b ⟨t,false⟩
  | some d => List.replicate (a+b) ⟨t,d⟩

theorem ticket_count (a b : Nat) (t : Trial) : (tickets a b t).length = a+b := by
  cases h : t.fixed <;> simp [tickets, h]

theorem copies (n : Nat) (x : World) :
    terminal (List.replicate n x) = (n : Int) * sign x.last := by
  induction n with
  | zero => simp [terminal]
  | succ n ih =>
    unfold terminal at ih ⊢
    rw [List.replicate_succ, List.map_cons, List.sum_cons, ih]
    simp [Int.add_mul, Int.add_comm]

theorem terminal_append (xs ys : List World) :
    terminal (xs ++ ys) = terminal xs + terminal ys := by
  simp [terminal, List.sum_append]

theorem ticket_sum (a b : Nat) (ts : List Trial) :
    terminal (ts.flatMap (tickets a b)) =
      ((a : Int)+b) * forced ts + ((a : Int)-b) * free ts := by
  induction ts with
  | nil => simp [terminal, forced, free]
  | cons t ts ih =>
    rw [List.flatMap_cons, terminal_append, ih]
    cases h : t.fixed with
    | none =>
      have equal : tickets a b t = List.replicate a ⟨t,true⟩ ++ List.replicate b ⟨t,false⟩ := by
        simp [tickets,h]
      rw [equal]
      rw [terminal_append, copies, copies]
      simp [free, forced, h, sign, Int.mul_add]
      omega
    | some d =>
      have equal : tickets a b t = List.replicate (a+b) ⟨t,d⟩ := by simp [tickets,h]
      rw [equal, copies]
      simp [free, forced, h, Int.mul_add]
      omega

theorem local_coin (ts : List Trial) (h : ts.length ≤ 2 * free ts) :
    ∃ a b : Nat, a+b = 2*free ts ∧
      (a : Int)-b = -2 * forced ts ∧ terminal (ts.flatMap (tickets a b)) = 0 := by
  have limits := forced_bound ts
  let a := ((free ts : Int) - forced ts).toNat
  let b := ((free ts : Int) + forced ts).toNat
  have count : a+b = 2*free ts := by unfold a b; omega
  have bias : (a : Int)-b = -2 * forced ts := by unfold a b; omega
  refine ⟨a,b,count,bias,?_⟩
  rw [ticket_sum, bias, ← Int.natCast_add, count, Int.natCast_mul]
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (forced ts) (free ts)]
  simp
  omega

theorem ticket_mass (a b : Nat) (ts : List Trial) :
    (ts.flatMap (tickets a b)).length = (a+b)*ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ticket_count, ih, Nat.mul_add, Nat.add_comm]

/-- Scale the local coin to any common denominator. Its bias is unchanged. -/
theorem compensate (ts : List Trial) (d : Nat)
    (room : ts.length ≤ 2 * free ts) (scale : 2 * free ts ∣ d) :
    ∃ a b : Nat, a+b = d ∧ terminal (ts.flatMap (tickets a b)) = 0 := by
  obtain ⟨a,b,count,_,zero⟩ := local_coin ts room
  obtain ⟨r,rfl⟩ := scale
  refine ⟨r*a,r*b, by rw [← Nat.mul_add,count,Nat.mul_comm],?_⟩
  have scaled := congrArg (fun z : Int => (r : Int) * z) zero
  rw [ticket_sum] at scaled ⊢
  simp only [Int.natCast_mul, ← Int.mul_add, ← Int.mul_sub, Int.mul_assoc, Int.mul_zero] at scaled ⊢
  exact scaled

theorem summed_path (a b : Port) (xs : List World) (e : Bool) (w : Nat) :
    cell .P e w (xs.flatMap (trace a b)) =
      (if e then 0 else residual a b w (terminal xs)) ∧
    cell .Q e w (xs.flatMap (trace a b)) =
      (if e then 0 else (xs.length : Int) * (charge w a + charge w b)) := by
  induction xs with
  | nil => simp [terminal, cell, residual]
  | cons x xs ih =>
    obtain ⟨hp,hq⟩ := path_cells a b x e w
    rw [List.flatMap_cons, cell_append, hp, ih.1, cell_append, hq, ih.2]
    cases e <;> by_cases hw : a.win = w <;> by_cases hv : b.win = w <;>
      simp [residual, hw, hv, terminal, Int.add_mul] <;> omega

/-- All paths are indexed by the same finite sample space of trials.
Correlations between their choices are allowed. -/
structure Path where
  a : Port
  b : Port
  trials : List Trial

def Path.ends (p : Path) : List Port := [p.a, p.b]

theorem denominator {n : Nat} (pos : 0 < n) (ps : List Path)
    (h : ∀ p ∈ ps, p.trials.length = n ∧ n ≤ 2 * free p.trials) :
    ∃ d : Nat, 0 < d ∧ ∀ p ∈ ps, 2 * free p.trials ∣ d := by
  induction ps with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons p ps ih =>
    obtain ⟨d,positive,scales⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have enough := (h p (List.mem_cons_self ..)).2
    refine ⟨2 * free p.trials * d, Nat.mul_pos (by omega) positive, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | old
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (scales q old) (Nat.dvd_mul_left _ _)

/-- The path and a coin used identically at every free trial. The local
coin may be sampled independently, as only its marginal is relevant. -/
structure Solved (d : Nat) where
  path : Path
  yes : Nat
  no : Nat
  count : yes + no = d

def Solved.slots {d : Nat} (s : Solved d) : List Slot :=
  (s.path.trials.flatMap (tickets s.yes s.no)).flatMap (trace s.path.a s.path.b)

/-- The only possible aggregate contribution after filling the free
orientations is the original target charge at the ends. -/
theorem sum_all (n d : Nat) (ps : List Path)
    (h : ∀ p ∈ ps, p.trials.length = n ∧ n ≤ 2 * free p.trials)
    (scales : ∀ p ∈ ps, 2 * free p.trials ∣ d) :
    ∃ ys : List (Solved d), ys.map Solved.path = ps ∧ ∀ (e : Bool) (w : Nat),
      cell .P e w (ys.flatMap Solved.slots) = 0 ∧
      cell .Q e w (ys.flatMap Solved.slots) =
       (if e then 0 else ((d*n : Nat) : Int) * ((ps.flatMap Path.ends).map (charge w)).sum) := by
  induction ps with
  | nil => exact ⟨[], rfl, by intros; simp [cell]⟩
  | cons p ps ih =>
    obtain ⟨size, room⟩ := h p (List.mem_cons_self ..)
    obtain ⟨a,b,count,amount⟩ := compensate p.trials d (size ▸ room) (scales p (List.mem_cons_self ..))
    obtain ⟨ys, mapped, rest⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      (fun q hq => scales q (List.mem_cons_of_mem _ hq))
    refine ⟨⟨p,a,b,count⟩ :: ys, by simp [mapped], ?_⟩
    intro e w
    have result := summed_path p.a p.b (p.trials.flatMap (tickets a b)) e w
    rw [amount, ticket_mass, count, size] at result
    obtain ⟨hp,hq⟩ := rest e w
    simp only [List.flatMap_cons, cell_append, Solved.slots] at hp hq ⊢
    rw [result.1, result.2, hp, hq]
    cases e <;> simp [Path.ends, residual, Int.mul_add] <;> omega

theorem charges_perm (w : Nat) {xs ys : List Port} (h : xs.Perm ys) :
    (xs.map (charge w)).sum = (ys.map (charge w)).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap _ _ _ => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem paired_zero (w : Nat) (rows : List Port) :
    ((rows.flatMap (fun x => [x,x.flip])).map (charge w)).sum = 0 := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    by_cases hw : r.win = w <;> simp [Port.flip, charge, hw] <;> omega

/-- Joint role cancellation at every input phase and target window.
It suffices for the inactive endpoints, in any order, to be the pairs of
opposite roles from the fixed target rows. Only the last singleton
of a path may receive a compensating bias. -/
theorem balance (n : Nat) (pos : 0 < n) (ps : List Path) (rows : List Port)
    (h : ∀ p ∈ ps, p.trials.length = n ∧ n ≤ 2 * free p.trials)
    (paired : (ps.flatMap Path.ends).Perm (rows.flatMap fun x => [x,x.flip])) :
    ∃ d : Nat, 0 < d ∧ ∃ ys : List (Solved d), ys.map Solved.path = ps ∧
      ∀ (e : Bool) (w : Nat),
        cell .P e w (ys.flatMap Solved.slots) = 0 ∧
        cell .Q e w (ys.flatMap Solved.slots) = 0 := by
  obtain ⟨d,positive,scales⟩ := denominator pos ps h
  obtain ⟨ys, mapped, hys⟩ := sum_all n d ps h scales
  refine ⟨d,positive,ys, mapped, ?_⟩
  intro e w
  obtain ⟨hp,hq⟩ := hys e w
  exact ⟨hp, by rw [hq, charges_perm w paired, paired_zero]; simp⟩

/-! Uniform marginal ticks. Each incidence may have its own shift,
including repeated incidences with identical signs and windows.
Fixing a target tick leaves one target offset at each incidence.
With J uniform input starts the incidence contributes at input tick i
exactly when shift ≤ i < J + shift. Thus these are integer numerators,
with denominator J² times the number of outcomes. -/

abbrev Key := Bool × Nat

def discrepancy (side : Side) (keys : List Key) (xs : List Slot) : Nat :=
  (keys.map (fun k => (cell side k.1 k.2 xs).natAbs)).sum

structure Timed where
  slot : Slot
  shift : Nat

def bucket (y : Timed) : Key := (y.slot.early, y.slot.q.win)

def mass (k : Key) (ys : List Timed) : Nat :=
  ys.countP (fun y => decide (bucket y = k))

def visit (side : Side) (k : Key) (J i : Nat) (y : Timed) : Int :=
  if y.shift ≤ i ∧ i < J + y.shift then read side k.1 k.2 y.slot else 0

def tick (side : Side) (k : Key) (J i : Nat) (ys : List Timed) : Int :=
  (ys.map (visit side k J i)).sum

theorem tick_bound (side : Side) (k : Key) (J i : Nat) (ys : List Timed) :
    (tick side k J i ys).natAbs ≤ mass k ys := by
  induction ys with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    have hv : (visit side k J i y).natAbs ≤ if bucket y = k then 1 else 0 := by
      obtain ⟨e,w⟩ := k
      by_cases visible : y.shift ≤ i ∧ i < J + y.shift
      · by_cases visibleCell : y.slot.early = e ∧ y.slot.q.win = w
        · cases side <;> simp [visit, visible, read, bucket, visibleCell, sign] <;> split <;> decide
        · simp [visit, visible, read, visibleCell]
      · simp [visit, visible]
    unfold tick mass at ih ⊢
    rw [List.map_cons, List.sum_cons]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    simp only [List.countP_cons, decide_eq_true_eq]
    omega

theorem interior (side : Side) (k : Key) (J K i : Nat) (ys : List Timed)
    (bound : ∀ y ∈ ys, y.shift ≤ K) (lo : K ≤ i) (hi : i < J) :
    tick side k J i ys = cell side k.1 k.2 (ys.map Timed.slot) := by
  unfold tick cell
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  have lower := bound y hy
  simp [visit, show y.shift ≤ i ∧ i < J + y.shift by omega]

/-- At most K lost left ticks and K new right ticks per cell incidence. -/
theorem one_cell_cost (side : Side) (k : Key) (J K : Nat) (ys : List Timed)
    (bound : ∀ y ∈ ys, y.shift ≤ K) :
    ((List.range (J+K)).map (fun i => (tick side k J i ys).natAbs)).sum ≤
      (2*K) * mass k ys + J * (cell side k.1 k.2 (ys.map Timed.slot)).natAbs := by
  let ideal := (cell side k.1 k.2 (ys.map Timed.slot)).natAbs
  have prefixBound (n : Nat) :
      ((List.range n).map (fun i => (tick side k J i ys).natAbs)).sum ≤
        (min n K + (n-J)) * mass k ys + min n J * ideal := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      by_cases mid : K ≤ n ∧ n < J
      · rw [interior side k J K n ys bound mid.1 mid.2]
        apply Nat.le_trans (Nat.add_le_add_right ih ideal)
        rw [Nat.add_assoc, ← Nat.succ_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      · apply Nat.le_trans (Nat.add_le_add ih (tick_bound side k J n ys))
        rw [Nat.add_right_comm, ← Nat.succ_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_trans (prefixBound (J+K))
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))

theorem mass_cons (y : Timed) (ys : List Timed) (keys : List Key) (nd : keys.Nodup) :
    (keys.map (fun k => mass k (y::ys))).sum =
      (keys.map (fun k => mass k ys)).sum + if bucket y ∈ keys then 1 else 0 := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih rest]
    by_cases hit : bucket y = k
    · simp [mass, hit, fresh]; omega
    · simp [mass, hit]; omega

theorem mass_disjoint (ys : List Timed) (keys : List Key) (nd : keys.Nodup) :
    (keys.map (fun k => mass k ys)).sum ≤ ys.length := by
  induction ys with
  | nil =>
    induction keys with
    | nil => exact Nat.le_refl 0
    | cons k ks ih =>
      have h := ih (List.nodup_cons.mp nd).2
      simpa [mass] using h
  | cons y ys ih =>
    rw [mass_cons y ys keys nd, List.length_cons]
    split <;> omega

def cost (side : Side) (J K : Nat) (ys : List Timed) (k : Key) : Nat :=
  ((List.range (J+K)).map (fun i => (tick side k J i ys).natAbs)).sum

/-- Summing all windows costs 2K per incidence in each coordinate for
one fixed target tick. The bound is independent of the number of cells. -/
theorem shifted_clock (side : Side) (J K : Nat) (ys : List Timed)
    (bound : ∀ y ∈ ys, y.shift ≤ K) (keys : List Key) (nd : keys.Nodup) :
    (keys.map (cost side J K ys)).sum ≤
      2*K * ys.length + J * discrepancy side keys (ys.map Timed.slot) := by
  apply Nat.le_trans _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left (2*K) (mass_disjoint ys keys nd)) _)
  clear nd
  induction keys with
  | nil => simp [discrepancy]
  | cons k ks ih =>
    unfold discrepancy cost at ih ⊢
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have := one_cell_cost side k J K ys bound
    omega

/-! Missing roles and discarded rows. Ghost incidences permit a path
with an absent endpoint to use the same algebra. Each extra or deleted
incidence has total discrepancy at most one per coordinate over all cells. -/

theorem discrepancy_bound (side : Side) (keys : List Key) (xs : List Slot)
    (nd : keys.Nodup) : discrepancy side keys xs ≤ xs.length := by
  let ys : List Timed := xs.map (fun x => ⟨x,0⟩)
  have noShift : ∀ y ∈ ys, y.shift ≤ 0 := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact Nat.le_refl _
  have untime : ys.map Timed.slot = xs := by simp [ys, Function.comp_def]
  have size : ys.length = xs.length := by simp [ys]
  refine Nat.le_trans ?_ (size ▸ mass_disjoint ys keys nd : _ ≤ xs.length)
  clear nd
  induction keys with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    unfold discrepancy at ih ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have h := tick_bound side k 1 0 ys
    rw [interior side k 1 0 0 ys noShift (by decide) (by decide), untime] at h
    exact Nat.add_le_add h ih

theorem cell_perm (side : Side) (e : Bool) (w : Nat) {xs ys : List Slot}
    (p : xs.Perm ys) : cell side e w xs = cell side e w ys := by
  unfold cell
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap _ _ _ => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem erase_bound (side : Side) (keys : List Key) {xs ys zs : List Slot}
    (nd : keys.Nodup) (p : xs.Perm (ys ++ zs)) :
    discrepancy side keys ys ≤ discrepancy side keys xs + zs.length := by
  refine Nat.le_trans ?_ (Nat.add_le_add_left (discrepancy_bound side keys zs nd) _)
  clear nd
  induction keys with
  | nil => exact Nat.le_refl 0
  | cons k ks ih =>
    have h := cell_perm side k.1 k.2 p
    rw [cell_append] at h
    have single := Int.natAbs_sub_le (cell side k.1 k.2 xs) (cell side k.1 k.2 zs)
    rw [show cell side k.1 k.2 xs - cell side k.1 k.2 zs = cell side k.1 k.2 ys by omega] at single
    unfold discrepancy at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    omega

def ghost (x : Port) : Slot := ⟨false,false,x⟩

theorem ghost_sum (e : Bool) (w : Nat) (ps : List Port) :
    cell .Q e w (ps.map ghost) = if e then 0 else (ps.map (charge w)).sum := by
  induction ps with
  | nil => simp [cell]
  | cons p ps ih =>
    unfold cell at ih ⊢
    cases e <;> simp only [List.map_cons, List.sum_cons, ih] <;> simp [ghost, read, charge]

/-- If the ends that do not belong to paired target roles are listed
in missing, they contribute at most one unit per trial per end. -/
theorem incomplete (n : Nat) (pos : 0 < n) (ps : List Path) (rows missing : List Port)
    (h : ∀ p ∈ ps, p.trials.length = n ∧ n ≤ 2 * free p.trials)
    (paired : (ps.flatMap Path.ends).Perm
      ((rows.flatMap fun x => [x,x.flip]) ++ missing)) :
    ∃ d : Nat, 0 < d ∧ ∃ ys : List (Solved d), ys.map Solved.path = ps ∧
       ∀ keys : List Key, keys.Nodup →
         discrepancy .P keys (ys.flatMap Solved.slots) = 0 ∧
         discrepancy .Q keys (ys.flatMap Solved.slots) ≤ d*n * missing.length := by
  obtain ⟨d,positive,scales⟩ := denominator pos ps h
  obtain ⟨ys, mapped, hys⟩ := sum_all n d ps h scales
  refine ⟨d,positive,ys, mapped, ?_⟩
  intro keys nd
  have count : (missing.map ghost).length = missing.length := by simp
  rw [← count]
  refine And.imp_right (fun v => Nat.le_trans v (Nat.mul_le_mul_left _
      (discrepancy_bound .Q keys (missing.map ghost) nd))) ?_
  clear nd
  induction keys with
  | nil => simp [discrepancy]
  | cons k ks ih =>
    have ⟨hp,hq⟩ := hys k.1 k.2
    rw [charges_perm _ paired, List.map_append, List.sum_append, paired_zero] at hq
    have one : (cell .Q k.1 k.2 (ys.flatMap Solved.slots)).natAbs =
        d*n * (cell .Q k.1 k.2 (missing.map ghost)).natAbs := by
      rw [hq, ghost_sum]
      cases k.1 <;> simp [Int.natAbs_mul]
    unfold discrepancy at ih ⊢
    simp only [List.map_cons, List.sum_cons, one, hp, Int.natAbs_zero, Nat.zero_add,
      Nat.mul_add]
    omega

/-- The two-coordinate discrepancy bound in integer units at a fixed
target tick. There are J target ticks, each with this bound. Divide by
J²*d*n to recover expected cell charges. The error is independent of
the lengths of the paths and the number of cells.

Missing denotes extra unmatched target roles in a completed list of
endpoints. Erased slots are the incidences to remove from this artificial
completion, or visits lost before the clocks are assigned. -/
theorem molecular (n : Nat) (pos : 0 < n) (ps : List Path) (rows missing : List Port)
    (h : ∀ p ∈ ps, p.trials.length = n ∧ n ≤ 2 * free p.trials)
    (paired : (ps.flatMap Path.ends).Perm
      ((rows.flatMap fun x => [x,x.flip]) ++ missing)) :
    ∃ d : Nat, 0 < d ∧ ∃ ys : List (Solved d), ys.map Solved.path = ps ∧
      ∀ (keys : List Key) (J K : Nat) (timed : List Timed) (erased : List Slot),
        keys.Nodup → (∀ y ∈ timed, y.shift ≤ K) →
        (ys.flatMap Solved.slots).Perm (timed.map Timed.slot ++ erased) →
        (keys.map (cost .P J K timed)).sum + (keys.map (cost .Q J K timed)).sum ≤
          4*K * timed.length + J * (d*n * missing.length + 2 * erased.length) := by
  obtain ⟨d,positive,ys,mapped,both⟩ := incomplete n pos ps rows missing h paired
  refine ⟨d,positive,ys,mapped,?_⟩
  intro keys J K timed erased nd bound perm
  obtain ⟨hp,hq⟩ := both keys nd
  have p := erase_bound .P keys nd perm
  have q := erase_bound .Q keys nd perm
  have total : discrepancy .P keys (timed.map Timed.slot) +
      discrepancy .Q keys (timed.map Timed.slot) ≤ d*n * missing.length + 2*erased.length := by
    omega
  apply Nat.le_trans (Nat.add_le_add (shifted_clock .P J K timed bound keys nd)
    (shifted_clock .Q J K timed bound keys nd))
  rw [Nat.add_add_add_comm, ← Nat.add_mul, ← Nat.mul_add J]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ total)

end Balance
