import Contacts

/-!
Target-pair selection. A request joins two slots of
distinct live blue cuts. Slot names stay fixed when the display changes.
We derive the degree bound from the absence of repeated slots, extract
a large monochromatic matching and bound the length of the resulting
adaptive schedule. The argument permits an arbitrary new display after
each phase. Executing a phase on physical pieces is a separate task.
-/

namespace BurntLimit.Phases

abbrev Slot := Nat × Bool

structure Request where
  a : Slot
  b : Slot
  distinct : a.1 ≠ b.1

def slots (e : Request) := [e.a, e.b]
def cuts (e : Request) := [e.a.1, e.b.1]
def touches (i : Nat) (e : Request) := (i == e.a.1 || i == e.b.1)

def Degree (es : List Request) := ∀ i, es.countP (touches i) ≤ 2

private theorem slot_once (s : Slot) (xs : List Slot) (h : xs.Nodup) :
    xs.countP (· == s) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.countP_cons]
    by_cases e : x = s
    · subst x
      have z : xs.countP (· == s) = 0 := List.countP_eq_zero.mpr (by
        intro a ha he
        rw [beq_iff_eq] at he
        exact h.1 (he ▸ ha))
      simp [z]
    · simpa [e] using ih h.2

private theorem incident_count (i : Nat) (es : List Request) :
    es.countP (touches i) ≤ (es.flatMap slots).countP (· == (i,false)) +
        (es.flatMap slots).countP (· == (i,true)) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨⟨a,s⟩, ⟨b,t⟩, ne⟩
    simp only [List.flatMap_cons, List.countP_append, slots,
      List.countP_cons, List.countP_nil, touches]
    by_cases ea : i = a
    · subst a
      cases s <;> simp <;> omega
    · by_cases eb : i = b
      · subst b
        cases t <;> simp <;> omega
      · simp [ea, eb]
        omega

theorem degree_two {es : List Request} (h : (es.flatMap slots).Nodup) : Degree es := by
  intro i
  exact Nat.le_trans (incident_count i es)
    (Nat.add_le_add (slot_once _ _ h) (slot_once _ _ h))

theorem Degree.sub {es fs : List Request} (h : Degree es) (sub : fs.Sublist es) : Degree fs :=
  fun i => Nat.le_trans sub.countP_le (h i)

private def free (e f : Request) := !(touches e.a.1 f || touches e.b.1 f)

private theorem loss (e : Request) (es : List Request) :
    es.length ≤ (es.filter (free e)).length +
      es.countP (touches e.a.1) + es.countP (touches e.b.1) := by
  induction es with
  | nil => simp
  | cons f es ih =>
    cases a : touches e.a.1 f <;> cases b : touches e.b.1 f <;>
      simp [free, a, b] at * <;> omega

/-- Greedy selection discards at most two other requests per edge. -/
theorem matching (es : List Request) (d : Degree es) :
    ∃ ms : List Request, ms.Sublist es ∧ (ms.flatMap cuts).Nodup ∧
      es.length ≤ 3 * ms.length := by
  cases hx : es with
  | nil => exact ⟨[], .slnil, by simp⟩
  | cons e es =>
    rw [hx] at d
    have inc := d e.a.1
    have out := d e.b.1
    have tra : touches e.a.1 e = true := by simp [touches]
    have trb : touches e.b.1 e = true := by simp [touches]
    rw [List.countP_cons, tra, if_pos rfl] at inc
    rw [List.countP_cons, trb, if_pos rfl] at out
    have sub : (es.filter (free e)).Sublist (e :: es) := List.Sublist.cons _ List.filter_sublist
    obtain ⟨ms, sm, nd, len⟩ := matching _ (d.sub sub)
    refine ⟨e :: ms, List.Sublist.cons_cons _ (sm.trans List.filter_sublist), ?_, ?_⟩
    · rw [List.flatMap_cons, List.nodup_append]
      refine ⟨by simp [cuts, e.distinct], nd, ?_⟩
      intro i hi j hj eq
      subst j
      obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp hj
      have avail := (List.mem_filter.mp (sm.mem hf)).2
      simp [free, touches] at avail
      simp [cuts] at hi hit
      rcases hi with rfl | rfl <;> rcases hit with h | h <;> simp_all
    · have := loss e es
      simp only [List.length_cons]
      omega
termination_by es.length
decreasing_by
  rw [hx]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A display indexes pieces in concatenation order and gives each cut
its position in the piece and the local side of its original right slot. -/
structure Display where
  piece : Nat → Nat
  pos : Nat → Nat
  reversed : Nat → Bool

abbrev Setting := Nat → Bool

inductive Kind where
  | inward | outward | left | right
  deriving DecidableEq, BEq

open Kind

def pairKind (a b : Bool) : Kind :=
  match a, b with
  | true, false => inward
  | false, true => outward
  | false, false => left
  | true, true => right

def onRight (v : Display) (s : Slot) (turn : Bool) :=
  (s.2 ^^ v.reversed s.1) ^^ turn

def localKind (v : Display) (e : Request) (x y : Bool) : Kind :=
  let i := v.piece e.a.1
  let j := v.piece e.b.1
  let first := if i = j then decide (v.pos e.a.1 < v.pos e.b.1) ^^ x else decide (i < j)
  let a := onRight v e.a x
  let b := onRight v e.b y
  if first then pairKind a b else pairKind b a

def kind (v : Display) (w : Setting) (e : Request) : Kind :=
  localKind v e (w (v.piece e.a.1)) (w (v.piece e.b.1))

def eligible (v : Display) (e : Request) :=
  v.piece e.a.1 != v.piece e.b.1 || decide (localKind v e false false ≠ inward)

private def set (i : Nat) (b : Bool) (x : Setting) : Setting :=
  fun j => if j = i then b else x j

private def settings : List Nat → List Setting
  | [] => [fun _ => false]
  | i :: is => (settings is).map (set i false) ++ (settings is).map (set i true)

private theorem settings_pos (ids : List Nat) : 0 < (settings ids).length := by
  induction ids with
  | nil => simp [settings]
  | cons i ids ih => simp [settings]; omega

private def score {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem score_const {α : Type} (xs : List α) (c : Nat) :
    score xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih => simp [score, Nat.succ_mul] at *; omega

private theorem score_cons (is : List Nat) (i : Nat) (f : Setting → Nat) :
    score (settings (i :: is)) f =
      score (settings is) (fun x => f (set i false x)) +
      score (settings is) (fun x => f (set i true x)) := by
  simp [score, settings, Function.comp_def]

private theorem mean_one (ids : List Nat) (i : Nat) (hi : i ∈ ids) (f : Bool → Nat) :
    2 * score (settings ids) (fun x => f (x i)) =
      (settings ids).length * (f false + f true) := by
  induction ids with
  | nil => contradiction
  | cons j ids ih =>
    rw [score_cons]
    by_cases h : i = j
    · simp [settings, set, h, score_const, Nat.mul_add, Nat.add_mul]
      omega
    · have eq := ih ((List.mem_cons.mp hi).resolve_left h)
      simp [settings, set, h, Nat.add_mul]
      omega

private theorem mean_two (ids : List Nat) (i j : Nat) (hi : i ∈ ids) (hj : j ∈ ids)
    (ne : i ≠ j) (f : Bool → Bool → Nat) :
    4 * score (settings ids) (fun x => f (x i) (x j)) =
      (settings ids).length * (f false false + f false true + (f true false + f true true)) := by
  induction ids with
  | nil => contradiction
  | cons k ks ih =>
    rw [score_cons]
    by_cases a : i = k
    · subst k
      have jmem := (List.mem_cons.mp hj).resolve_left (Ne.symm ne)
      have := mean_one ks j jmem (f false)
      have := mean_one ks j jmem (f true)
      simp [set, Ne.symm ne, settings, Nat.add_mul, Nat.mul_add] at *
      omega
    · have imem := (List.mem_cons.mp hi).resolve_left a
      by_cases b : j = k
      · subst k
        have := mean_one ks i imem (fun x => f x false)
        have := mean_one ks i imem (fun x => f x true)
        simp [set, ne, settings, Nat.add_mul, Nat.mul_add] at *
        omega
      · have := ih imem ((List.mem_cons.mp hj).resolve_left b)
        simp [set, a, b, settings, Nat.add_mul]
        omega

private def pay (k : Kind) := if k = inward then 0 else 1

private theorem slot_average (v : Display) (e : Request) (ids : List Nat)
    (hi : v.piece e.a.1 ∈ ids) (hj : v.piece e.b.1 ∈ ids) (he : eligible v e = true) :
    3 * (settings ids).length ≤ 4 * score (settings ids) (fun w => pay (kind v w e)) := by
  by_cases same : v.piece e.a.1 = v.piece e.b.1
  · have one := mean_one ids _ hj (fun x => pay (localKind v e x x))
    have sum : pay (localKind v e false false) + pay (localKind v e true true) = 2 := by
      simp only [eligible, same, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at he
      simp only [localKind, same, if_pos, onRight] at he ⊢
      revert he
      cases decide (v.pos e.a.1 < v.pos e.b.1) <;>
        cases e.a.2 ^^ v.reversed e.a.1 <;> cases e.b.2 ^^ v.reversed e.b.1 <;>
          decide
    rw [sum] at one
    simp only [kind, same]
    omega
  · have two := mean_two ids _ _ hi hj same (fun x y => pay (localKind v e x y))
    have sum : pay (localKind v e false false) + pay (localKind v e false true) +
        (pay (localKind v e true false) + pay (localKind v e true true)) = 3 := by
      simp only [localKind, if_neg same, onRight]
      cases decide (v.piece e.a.1 < v.piece e.b.1) <;>
        cases e.a.2 ^^ v.reversed e.a.1 <;> cases e.b.2 ^^ v.reversed e.b.1 <;> decide
    rw [sum] at two
    exact Nat.le_of_eq (by rw [Nat.mul_comm]; exact two.symm)

private theorem score_add {α : Type} (xs : List α) (f g : α → Nat) :
    score xs (fun x => f x + g x) = score xs f + score xs g := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih => simp [score] at *; omega

private def usable (v : Display) (w : Setting) (e : Request) :=
  decide (kind v w e ≠ inward)

private theorem all_average (v : Display) (ids : List Nat) (es : List Request)
    (bound : ∀ e ∈ es, v.piece e.a.1 ∈ ids ∧ v.piece e.b.1 ∈ ids)
    (ok : ∀ e ∈ es, eligible v e = true) :
    es.length * (3 * (settings ids).length) ≤
      4 * score (settings ids) (fun w => es.countP (usable v w)) := by
  induction es with
  | nil => simp [score_const]
  | cons e es ih =>
    have avg := slot_average v e ids (bound e (by simp)).1 (bound e (by simp)).2 (ok e (by simp))
    have := ih (fun a h => bound a (by simp [h])) (fun a h => ok a (by simp [h]))
    have eq (w : Setting) : (e :: es).countP (usable v w) =
        es.countP (usable v w) + pay (kind v w e) := by
      simp [usable, pay, List.countP_cons]
    rw [List.length_cons, Nat.succ_mul]
    simp only [eq, score_add]
    omega

private theorem attain {α : Type} (xs : List α) (pos : 0 < xs.length)
    (f : α → Nat) (b : Nat) (avg : b * xs.length ≤ 4 * score xs f) :
    ∃ x ∈ xs, b ≤ 4 * f x := by
  apply Classical.byContradiction
  intro fail
  have bad : ∀ x ∈ xs, 4 * f x < b := by
    intro x h
    exact Nat.lt_of_not_ge (fun ge => fail ⟨x, h, ge⟩)
  suffices 4 * score xs f + xs.length ≤ b * xs.length by omega
  clear avg pos fail
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    have := ih (fun y hy => bad y (by simp [hy]))
    have := bad x (by simp)
    simp [score, Nat.mul_succ] at *
    omega

/-- Averaging over orientations of individual pieces preserves at least
three quarters of the eligible requests as noninward contacts. -/
theorem orient (v : Display) (es : List Request)
    (ok : ∀ e ∈ es, eligible v e = true) :
    ∃ w, 3 * es.length ≤ 4 * es.countP (usable v w) := by
  let ids := es.flatMap (fun e => [v.piece e.a.1, v.piece e.b.1])
  have bound : ∀ e ∈ es, v.piece e.a.1 ∈ ids ∧ v.piece e.b.1 ∈ ids := by
    intro e he
    constructor <;> exact List.mem_flatMap.mpr ⟨e, he, by simp⟩
  have avg := all_average v ids es bound ok
  rw [← Nat.mul_assoc, Nat.mul_comm es.length] at avg
  obtain ⟨w, _, good⟩ := attain _ (settings_pos ids) _ _ avg
  exact ⟨w, good⟩

private def ofKind (v : Display) (w : Setting) (k : Kind) (e : Request) :=
  decide (kind v w e = k)

private theorem classify (v : Display) (w : Setting) (es : List Request) :
    es.countP (usable v w) = es.countP (ofKind v w outward) +
      es.countP (ofKind v w left) + es.countP (ofKind v w right) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.countP_cons, ih]
    cases h : kind v w e <;> simp [h, usable, ofKind] <;> omega

private theorem monochrome (v : Display) (es : List Request)
    (ok : ∀ e ∈ es, eligible v e = true) :
    ∃ w k, k ≠ inward ∧ es.length ≤ 4 * es.countP (ofKind v w k) := by
  obtain ⟨w, good⟩ := orient v es ok
  rw [classify] at good
  by_cases a : es.length ≤ 4 * es.countP (ofKind v w outward)
  · exact ⟨w, outward, by decide, a⟩
  by_cases b : es.length ≤ 4 * es.countP (ofKind v w left)
  · exact ⟨w, left, by decide, b⟩
  exact ⟨w, right, by decide, by omega⟩

structure Phase where
  turn : Setting
  style : Kind
  pairs : List Request

def Phase.used (p : Phase) := p.pairs.flatMap cuts

theorem Phase.used_length (p : Phase) : p.used.length = 2 * p.pairs.length := by
  unfold Phase.used
  induction p.pairs with
  | nil => simp
  | cons e es ih => simp [cuts, Nat.mul_succ] at *; omega

structure Selected (v : Display) (es : List Request) (p : Phase) : Prop where
  sub : p.pairs.Sublist es
  disjoint : p.used.Nodup
  good : p.style ≠ inward
  uniform : ∀ e ∈ p.pairs, kind v p.turn e = p.style
  gain : es.countP (eligible v) ≤ 12 * p.pairs.length

/-- Select one of the three useful types with a common display, then
take pairwise disjoint requests of that type. -/
theorem extract (v : Display) (es : List Request) (d : Degree es) :
    ∃ p, Selected v es p := by
  let avail := es.filter (eligible v)
  obtain ⟨w, k, hk, gain⟩ := monochrome v avail (fun _ m => (List.mem_filter.mp m).2)
  have sub : (avail.filter (ofKind v w k)).Sublist es :=
    List.filter_sublist.trans List.filter_sublist
  obtain ⟨ms, sm, nd, len⟩ := matching _ (d.sub sub)
  refine ⟨⟨w,k,ms⟩, sm.trans sub, nd, hk, ?_, ?_⟩
  · intro e he
    exact of_decide_eq_true (List.mem_filter.mp (sm.mem he)).2
  · rw [List.countP_eq_length_filter] at gain ⊢
    change avail.length ≤ 12 * ms.length
    omega

/-- The newest phase is at the head. -/
def spent (past : List Phase) := past.flatMap Phase.used

def remaining (es : List Request) (past : List Phase) :=
  es.filter (fun e => decide (e.a.1 ∉ spent past ∧ e.b.1 ∉ spent past))

def live (start : List Nat) (past : List Phase) :=
  start.filter (fun i => decide (i ∉ spent past))

def On (start : List Nat) (es : List Request) :=
  ∀ e ∈ es, e.a.1 ∈ start ∧ e.b.1 ∈ start

private theorem used_mem {es : List Request} {past : List Phase} {v : Display} {p : Phase}
    (sel : Selected v (remaining es past) p) {start : List Nat} (valid : On start es) :
    ∀ i ∈ p.used, i ∈ start ∧ i ∉ spent past := by
  intro i hi
  obtain ⟨e, he, mem⟩ := List.mem_flatMap.mp hi
  obtain ⟨h, unused⟩ := List.mem_filter.mp (sel.sub.mem he)
  have both := of_decide_eq_true unused
  rcases List.mem_cons.mp mem with rfl | m
  · exact ⟨(valid e h).1, both.1⟩
  · have eq := List.mem_singleton.mp m
    subst i
    exact ⟨(valid e h).2, both.2⟩

private theorem length_subset {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    have mem : x ∈ ys := sub (by simp)
    have rest : xs ⊆ ys.erase x := by
      intro y hy
      have ne : y ≠ x := fun eq => nd.1 (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hy]))
    have len := ih nd.2 rest
    rw [List.length_erase_of_mem mem] at len
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

/-- At each step read the current display from the previous history.
Only take a step when at least N/h eligible red requests remain. -/
inductive Trace (display : List Phase → Display) (es : List Request) (N h : Nat) :
    List Phase → Prop where
  | nil : Trace display es N h []
  | next {past : List Phase} {p : Phase}
      (prev : Trace display es N h past)
      (many : N ≤ h * (remaining es past).countP (eligible (display past)))
      (sel : Selected (display past) (remaining es past) p) :
      Trace display es N h (p :: past)

variable {display : List Phase → Display} {es : List Request} {N h : Nat}
  {past : List Phase} {start : List Nat}

theorem Trace.fresh (t : Trace display es N h past) (valid : On start es) :
    (spent past).Nodup ∧ spent past ⊆ start := by
  induction t with
  | nil => simp [spent]
  | @next old p _ _ sel ih =>
    have use := used_mem sel valid
    change (p.used ++ spent old).Nodup ∧ p.used ++ spent old ⊆ start
    refine ⟨List.nodup_append.mpr ⟨sel.disjoint, ih.1, ?_⟩, ?_⟩
    · intro i hi j hj eq
      subst j
      exact (use i hi).2 hj
    · intro i hi
      rcases List.mem_append.mp hi with a | b
      · exact (use i a).1
      · exact ih.2 b

theorem Trace.charge (t : Trace display es N h past) :
    N * past.length ≤ (6 * h) * (spent past).length := by
  induction t with
  | nil => simp
  | @next old p _ many sel ih =>
    have len := Nat.le_trans many (Nat.mul_le_mul_left h sel.gain)
    rw [Nat.mul_left_comm h 12, Nat.mul_comm h] at len
    change N * (p :: old).length ≤ 6 * h * (p.used ++ spent old).length
    rw [List.length_cons, Nat.mul_succ, List.length_append, Phase.used_length, Nat.mul_add,
      Nat.mul_left_comm (6*h) 2, Nat.mul_assoc 6 h p.pairs.length,
      Nat.mul_comm h p.pairs.length]
    omega

theorem Trace.bound (t : Trace display es N h past)
    (valid : On start es) (size : start.length ≤ N) (pos : 0 < N) : past.length ≤ 6*h := by
  have fresh := t.fresh valid
  have len := Nat.le_trans (length_subset fresh.1 fresh.2) size
  have full := Nat.le_trans t.charge (Nat.mul_le_mul_left (6*h) len)
  rw [Nat.mul_comm (6*h)] at full
  exact Nat.le_of_mul_le_mul_left full pos

private theorem extend (display : List Phase → Display) (valid : On start es)
    (d : Degree es) (size : start.length ≤ N) (pos : 0 < N)
    (fuel : Nat) (t : Trace display es N h past) (room : 6*h ≤ past.length + fuel) :
    ∃ done, Trace display es N h done ∧
        h * (remaining es done).countP (eligible (display done)) < N := by
  induction fuel generalizing past with
  | zero =>
    by_cases small : h * (remaining es past).countP (eligible (display past)) < N
    · exact ⟨past, t, small⟩
    obtain ⟨p, sel⟩ := extract (display past) (remaining es past) (d.sub List.filter_sublist)
    have bound := (t.next (Nat.le_of_not_gt small) sel).bound valid size pos
    rw [List.length_cons] at bound
    omega
  | succ fuel ih =>
    by_cases small : h * (remaining es past).countP (eligible (display past)) < N
    · exact ⟨past, t, small⟩
    obtain ⟨p, sel⟩ := extract (display past) (remaining es past) (d.sub List.filter_sublist)
    exact ih (t.next (Nat.le_of_not_gt small) sel) (by rw [List.length_cons]; omega)

/-- For any evolution of the reference display, at most 6h phases leave
fewer than N/h cross-piece or noninward requests. No cut is reused. -/
theorem schedule (display : List Phase → Display) (h : Nat) (valid : On start es)
    (unique : (es.flatMap slots).Nodup) (size : start.length ≤ N) (pos : 0 < N) :
    ∃ done, Trace display es N h done ∧ done.length ≤ 6*h ∧
      (spent done).Nodup ∧ spent done ⊆ start ∧
      h * (remaining es done).countP (eligible (display done)) < N := by
  obtain ⟨done, t, small⟩ := extend (h := h) display valid (degree_two unique) size pos
    (6*h) .nil (by simp)
  have f := t.fresh valid
  exact ⟨done, t, t.bound valid size pos, f.1, f.2, small⟩

def countPairs (done : List Phase) := (done.map (fun p => p.pairs.length)).sum

theorem spent_length (done : List Phase) : (spent done).length = 2 * countPairs done := by
  induction done with
  | nil => simp [spent, countPairs]
  | cons p done ih =>
    change (p.used ++ spent done).length = _
    rw [List.length_append, Phase.used_length, ih]
    simp [countPairs, Nat.mul_add]

private theorem left_count (xs ys : List Nat) (dx : xs.Nodup) (dy : ys.Nodup)
    (sub : ys ⊆ xs) :
    (xs.filter (fun i => decide (i ∉ ys))).length + ys.length = xs.length := by
  let a := xs.filter (fun i => decide (i ∉ ys))
  have da : a.Nodup := List.filter_sublist.nodup dx
  have ds : (a ++ ys).Nodup := by
    refine List.nodup_append.mpr ⟨da, dy, ?_⟩
    intro i hi j hj eq
    subst j
    exact of_decide_eq_true (List.mem_filter.mp hi).2 hj
  have l : a ++ ys ⊆ xs := by
    intro i hi
    rcases List.mem_append.mp hi with m | m
    · exact (List.mem_filter.mp m).1
    · exact sub m
  have r : xs ⊆ a ++ ys := by
    intro i hi
    by_cases h : i ∈ ys <;> simp [a, h, hi]
  have eq := Nat.le_antisymm (length_subset ds l) (length_subset dx r)
  exact (List.length_append.symm.trans eq)

/-- Equation (1) after an arbitrary prefix of the phase construction. -/
theorem Trace.live_count (t : Trace display es N h past) (valid : On start es)
    (distinct : start.Nodup) :
    (live start past).length + 2 * countPairs past = start.length := by
  obtain ⟨nd, sub⟩ := t.fresh valid
  rw [← spent_length]
  exact left_count start _ distinct nd sub

def headSlot (v : Display) (i : Nat) : Slot := (i, v.reversed i)
def tailSlot (v : Display) (i : Nat) : Slot := (i, !v.reversed i)

/-- A retained request takes the incoming head to the next outgoing tail. -/
def Link (v : Display) (es : List Request) (i j : Nat) :=
  ∃ e ∈ es, eligible v e = false ∧
    ((e.a = headSlot v i ∧ e.b = tailSlot v j) ∨
     (e.b = headSlot v i ∧ e.a = tailSlot v j))

def Positioned (v : Display) :=
  ∀ i j, i ≠ j → v.piece i = v.piece j → v.pos i ≠ v.pos j

private theorem slot_side (v : Display) (i : Nat) :
    onRight v (headSlot v i) false = false ∧ onRight v (tailSlot v i) false = true := by
  cases h : v.reversed i <;> simp [onRight, headSlot, tailSlot, h]

/-- At every remaining double cut the incoming label exceeds the outgoing
one, in the same reference piece. -/
theorem decreases {v : Display} (pos : Positioned v) {i j : Nat} (l : Link v es i j) :
    v.piece i = v.piece j ∧ v.pos j < v.pos i := by
  obtain ⟨e, _, he, dir⟩ := l
  have ne := e.distinct
  simp only [eligible, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
    decide_eq_false_iff_not, Classical.not_not] at he
  rcases dir with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b] at he ne
    change i ≠ j at ne
    have same : v.piece i = v.piece j := he.1
    have lt := pos i j ne same
    have k := he.2
    simp [localKind, a, b, (slot_side v i).1, (slot_side v j).2, he.1] at k
    refine ⟨same, ?_⟩
    by_cases h : v.pos i < v.pos j
    · simp [headSlot, tailSlot, h, pairKind] at k
    · omega
  · rw [a,b] at he ne
    have same : v.piece j = v.piece i := he.1
    have k := he.2
    simp [localKind, a, b, (slot_side v i).1, (slot_side v j).2, he.1] at k
    refine ⟨same.symm, ?_⟩
    by_cases h : v.pos j < v.pos i
    · exact h
    · simp [headSlot, tailSlot, h, pairKind] at k

/-- Every residual request outside the exceptional set is a link. -/
theorem linked {v : Display} {e : Request} (mem : e ∈ es) (kept : eligible v e = false) :
    Link v es e.a.1 e.b.1 ∨ Link v es e.b.1 e.a.1 := by
  have he := kept
  simp only [eligible, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
    decide_eq_false_iff_not, Classical.not_not] at he
  have kindeq := he.2
  simp only [localKind, he.1, if_pos, Bool.xor_false, onRight] at kindeq
  have aux (a b c d t : Bool)
      (k : (if t then pairKind (a ^^ b) (c ^^ d) else pairKind (c ^^ d) (a ^^ b)) = inward) :
      a = b ∧ c = !d ∨ c = d ∧ a = !b := by
    revert k
    cases t <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
  rcases aux _ _ _ _ _ kindeq with ⟨a,b⟩ | ⟨a,b⟩
  · left
    exact ⟨e, mem, kept, Or.inl ⟨Prod.ext rfl a, Prod.ext rfl b⟩⟩
  · right
    exact ⟨e, mem, kept, Or.inr ⟨Prod.ext rfl a, Prod.ext rfl b⟩⟩

private theorem slot_unique (nd : (es.flatMap slots).Nodup) {e f : Request}
    (he : e ∈ es) (hf : f ∈ es) {a : Slot} (u : a ∈ slots e) (w : a ∈ slots f) : e = f := by
  induction es with
  | nil => contradiction
  | cons r rs ih =>
    rw [List.flatMap_cons, List.nodup_append] at nd
    rcases List.mem_cons.mp he with rfl | m <;> rcases List.mem_cons.mp hf with rfl | n
    · rfl
    · exact False.elim (nd.2.2 _ u _ (List.mem_flatMap.mpr ⟨_, n, w⟩) rfl)
    · exact False.elim (nd.2.2 _ w _ (List.mem_flatMap.mpr ⟨_, m, u⟩) rfl)
    · exact ih nd.2.1 m n

theorem functional {v : Display} {i j k : Nat} (nd : (es.flatMap slots).Nodup)
    (u : Link v es i j) (w : Link v es i k) : j = k := by
  obtain ⟨e, he, _, a⟩ := u
  obtain ⟨f, hf, _, b⟩ := w
  have eq := slot_unique nd he hf (a := headSlot v i)
    (by rcases a with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [slots, x])
    (by rcases b with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [slots, x])
  subst f
  rcases a with ⟨a,t⟩ | ⟨a,t⟩ <;> rcases b with ⟨b,r⟩ | ⟨b,r⟩
  · exact congrArg Prod.fst (t.symm.trans r)
  · exact False.elim (e.distinct (congrArg Prod.fst (a.trans b.symm)))
  · exact False.elim (e.distinct (congrArg Prod.fst (b.trans a.symm)))
  · exact congrArg Prod.fst (t.symm.trans r)

open Classical in
noncomputable def rank (v : Display) (pos : Positioned v) (es : List Request)
    (i : Nat) : Nat :=
  if existsNext : ∃ j, Link v es i j then rank v pos es existsNext.choose + 1 else 0
termination_by v.pos i
decreasing_by exact (decreases pos existsNext.choose_spec).2

private theorem rank_step {v : Display} (pos : Positioned v) (nd : (es.flatMap slots).Nodup)
    {i j : Nat} (l : Link v es i j) :
    rank v pos es i = rank v pos es j + 1 := by
  have someNext : ∃ j, Link v es i j := ⟨j,l⟩
  rw [rank, dif_pos someNext, functional nd someNext.choose_spec l]

/-- Every surviving subsequence of consecutive arrows forms such a walk.
The length counts arrows, so the corresponding row has one more visit. -/
inductive Walk (v : Display) (es : List Request) (blocked : Nat → Bool) : Nat → Nat → Prop where
  | single {i} (ok : blocked i = false) : Walk v es blocked i 1
  | cons {i j m} (ok : blocked i = false) (edge : Link v es i j)
      (rest : Walk v es blocked j m) : Walk v es blocked i (m+1)

private def residue (r : Nat → Nat) (h k i : Nat) := decide (r i % h = k)

private theorem paid_once (xs : List Nat) (r : Nat → Nat) (h : Nat) (hp : 0 < h) :
    score (List.range h) (fun k => xs.countP (residue r h k)) = xs.length := by
  induction xs with
  | nil => simp [score_const]
  | cons i xs ih =>
    simp only [List.countP_cons, score_add, ih, List.length_cons]
    have once (ds : List Nat) (nd : ds.Nodup) :
        score ds (fun k => if residue r h k i then 1 else 0) =
          if r i % h ∈ ds then 1 else 0 := by
      induction ds with
      | nil => simp [score]
      | cons d ds ihd =>
        rw [List.nodup_cons] at nd
        change (if residue r h d i then 1 else 0) +
            score ds (fun k => if residue r h k i then 1 else 0) = _
        rw [ihd nd.2]
        by_cases e : r i % h = d
        · simp [residue, e, nd.1]
        · simp [residue, e]
    rw [once _ List.nodup_range]
    simp [Nat.mod_lt _ hp]

private theorem light (xs : List Nat) (r : Nat → Nat) (h : Nat) (hp : 0 < h) :
    ∃ k < h, h * xs.countP (residue r h k) ≤ xs.length := by
  apply Classical.byContradiction
  intro fail
  have lower (ks : List Nat) (sub : ks ⊆ List.range h) :
      ks.length * (xs.length + 1) ≤ h * score ks (fun k => xs.countP (residue r h k)) := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have bad : xs.length < h * xs.countP (residue r h k) := by
        apply Nat.lt_of_not_ge
        exact fun le => fail ⟨k, List.mem_range.mp (sub (by simp)), le⟩
      have := ih (fun _ m => sub (by simp [m]))
      simp only [score, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
        Nat.mul_add] at this ⊢
      omega
  have fin := lower _ (List.Subset.refl _)
  rw [List.length_range, paid_once _ _ _ hp, Nat.mul_succ] at fin
  omega

private def dist (h k n : Nat) :=
  if k ≤ n % h then n % h - k else n % h + h - k

private theorem next_dist {k n : Nat} (hk : k < h) (ne : (n+1) % h ≠ k) :
    dist h k (n+1) = dist h k n + 1 := by
  have hp : 0 < h := by omega
  have small := Nat.mod_lt n hp
  unfold dist
  rw [← Nat.mod_add_mod n h 1] at ne ⊢
  by_cases lt : n % h + 1 < h
  · rw [Nat.mod_eq_of_lt lt] at ne ⊢
    split <;> split <;> omega
  · have eq : n % h + 1 = h := by omega
    rw [eq, Nat.mod_self] at ne ⊢
    split <;> split <;> omega

private theorem short {v : Display} (pos : Positioned v) (nd : (es.flatMap slots).Nodup)
    {k : Nat} (hk : k < h) {blocked : Nat → Bool}
    (drop : ∀ i, blocked i = false → rank v pos es i % h ≠ k)
    {i m : Nat} (w : Walk v es blocked i m) : m + 1 ≤ h := by
  have lim : dist h k (rank v pos es i) < h := by
    have := Nat.mod_lt (rank v pos es i) (show 0 < h by omega)
    unfold dist
    split <;> omega
  suffices m ≤ dist h k (rank v pos es i) by omega
  clear lim
  induction w with
  | @single i keep =>
    have ne := drop i keep
    have := Nat.mod_lt (rank v pos es i) (show 0 < h by omega)
    unfold dist
    split <;> omega
  | @cons i j m keep edge rest ih =>
    have ne := drop i keep
    rw [rank_step pos nd edge] at ne ⊢
    rw [next_dist hk ne]
    omega

/-- Thin all maximal chains at a single light residue of their heights.
This holds for walks in every further subset of the surviving arrows. -/
theorem thin {v : Display} (pos : Positioned v) (nd : (es.flatMap slots).Nodup)
    (xs : List Nat) (hp : 0 < h) :
    ∃ remove : Nat → Bool, h * xs.countP remove ≤ xs.length ∧
      ∀ blocked : Nat → Bool, (∀ i, blocked i = false → remove i = false) →
        ∀ i m, Walk v es blocked i m → m + 1 ≤ h := by
  obtain ⟨k, hk, c⟩ := light xs (rank v pos es) h hp
  refine ⟨residue (rank v pos es) h k, c, ?_⟩
  intro blocked drop i m walk
  apply short pos nd hk _ walk
  intro j hj
  simpa [residue] using drop j hj

/-- Each red position lists its zero, one or two incident live arrows.
Splitting every h-th position leaves runs shorter than h. -/
inductive Every (h : Nat) : List (List Nat) → List Nat → Prop where
  | last {xs} (small : xs.length < h) : Every h xs []
  | mark {xs x ys zs} (full : xs.length + 1 = h) (more : Every h ys zs) :
      Every h (xs ++ x :: ys) (x ++ zs)

theorem periodic (xs : List (List Nat)) (hp : 0 < h)
    (pairs : ∀ x ∈ xs, x.length ≤ 2) :
    ∃ zs, Every h xs zs ∧ h * zs.length ≤ 2 * xs.length := by
  by_cases lt : xs.length < h
  · exact ⟨[], .last lt, by simp⟩
  let pre := xs.take (h-1)
  have eq : pre ++ xs.drop (h-1) = xs := List.take_append_drop _ _
  have full : pre.length + 1 = h := by simp [pre]; omega
  cases hd : xs.drop (h-1) with
  | nil =>
    rw [hd, List.append_nil] at eq
    rw [eq] at full
    omega
  | cons x ys =>
    rw [hd] at eq
    have rest : ∀ y ∈ ys, y.length ≤ 2 := by
      intro y hy
      exact pairs _ (by rw [← eq]; simp [hy])
    obtain ⟨zs, done, len⟩ := periodic ys hp rest
    have hdlen := Nat.mul_le_mul_left h (pairs x (by rw [← eq]; simp))
    rw [← eq]
    refine ⟨x ++ zs, .mark full done, ?_⟩
    rw [List.length_append, Nat.mul_add, List.length_append, List.length_cons]
    omega
termination_by xs.length
decreasing_by
  rw [← eq, hd, List.length_append, List.length_cons]
  omega

def exceptional (v : Display) (rs : List Request) :=
  (rs.filter (eligible v)).flatMap cuts

private theorem exceptional_length (v : Display) (rs : List Request) :
    (exceptional v rs).length = 2 * rs.countP (eligible v) := by
  rw [List.countP_eq_length_filter]
  exact Phase.used_length ⟨fun _ => false, left, rs.filter (eligible v)⟩

private theorem count_exclusions (xs zs : List Nat) (dx : xs.Nodup)
    (remove : Nat → Bool) :
    (xs.filter (fun x => remove x || decide (x ∈ zs))).length ≤
        xs.countP remove + zs.length := by
  have bound : (xs.filter (fun x => decide (x ∈ zs))).length ≤ zs.length :=
    length_subset (List.filter_sublist.nodup dx)
      (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  apply Nat.le_trans _ (Nat.add_le_add_left bound _)
  clear dx bound
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases a : remove x <;> by_cases b : x ∈ zs <;> simp [a,b] at * <;> omega

private theorem remaining_unique (unique : (es.flatMap slots).Nodup) :
    ((remaining es past).flatMap slots).Nodup := by
  apply List.Sublist.nodup _ unique
  clear unique
  unfold remaining
  induction es with
  | nil => exact .slnil
  | cons e es ih =>
    rw [List.filter_cons, List.flatMap_cons]
    split
    · rw [List.flatMap_cons]
      exact ih.append_left _
    · exact ih.trans (List.sublist_append_right _ _)

/-- Exclude arrows at either kind of split as well as periodic chain
exclusions. The length bound applies even after further deletions. -/
structure EligibleBlock (v : Display) (rs : List Request) (xs : List Nat)
    (red : List (List Nat)) (h N : Nat) (blocked : Nat → Bool) : Prop where
  fixed : ∀ i ∈ exceptional v rs, blocked i = true
  regular : ∃ zs, Every h red zs ∧ ∀ i ∈ zs, blocked i = true
  few : h * (xs.filter blocked).length ≤ 5 * N
  rows : ∀ bad : Nat → Bool, (∀ i, bad i = false → blocked i = false) →
    ∀ i m, Walk v rs bad i m → m + 1 ≤ h

/-- Fix one admissible set of exclusions before the trials. The initial
split list and the clocks must consult the same exclusions. -/
noncomputable def blockedFor (v : Display) (rs : List Request) (xs : List Nat)
    (red : List (List Nat)) (h N : Nat) : Nat → Bool := by
  classical
  exact if e : ∃ blocked, EligibleBlock v rs xs red h N blocked then e.choose else fun _ => false

structure Prepared (v : Display) (rs : List Request) (xs : List Nat)
    (red : List (List Nat)) (h N : Nat) (blocked : Nat → Bool) : Prop
    extends EligibleBlock v rs xs red h N blocked where
  canonical : blocked = blockedFor v rs xs red h N

private theorem prepare {v : Display} {rs : List Request} {xs : List Nat}
    (pos : Positioned v) (unique : (rs.flatMap slots).Nodup) (hp : 0 < h)
    (few : h * rs.countP (eligible v) < N) (nd : xs.Nodup) (size : xs.length ≤ N)
    (red : List (List Nat)) (num : red.length ≤ N) (ends : ∀ x ∈ red, x.length ≤ 2) :
    ∃ blocked, Prepared v rs xs red h N blocked := by
  have possible : ∃ blocked, EligibleBlock v rs xs red h N blocked := by
    obtain ⟨zs, split, small⟩ := periodic red hp ends
    obtain ⟨remove, cheap, rows⟩ := thin pos unique xs hp
    let dead := exceptional v rs ++ zs
    let blocked (x : Nat) := remove x || decide (x ∈ dead)
    refine ⟨blocked, ?_, ⟨zs, split, ?_⟩, ?_, ?_⟩
    · intro i hi
      simp [blocked, dead, hi]
    · intro i hi
      simp [blocked, dead, hi]
    · have total := Nat.mul_le_mul_left h (count_exclusions xs dead nd remove)
      unfold dead at total
      rw [List.length_append, exceptional_length, Nat.mul_add h, Nat.mul_add h,
        Nat.mul_left_comm h 2] at total
      exact Nat.le_trans total (by omega)
    · intro bad larger
      apply rows bad
      intro i hi
      exact (Bool.or_eq_false_iff.mp (larger i hi)).1
  refine ⟨blockedFor v rs xs red h N, ?_, rfl⟩
  rw [blockedFor,dif_pos possible]
  exact possible.choose_spec

/-- At most 6h phases, the exact number of live arrows, and the 5N/h
exclusion budget on the final reference display. The positions of the
remaining red cuts can be supplied *after* the phases have been chosen. -/
theorem plan (display : List Phase → Display) (ordered : ∀ past, Positioned (display past))
    (valid : On start es) (unique : (es.flatMap slots).Nodup) (distinct : start.Nodup)
    {s : Nat} (size : start.length + s + 1 = N) (hp : 0 < h) :
    ∃ done, Trace display es N h done ∧ done.length ≤ 6*h ∧
      (live start done).length + 2 * countPairs done + s + 1 = N ∧
      ∀ red : List (List Nat), red.length ≤ N → (∀ x ∈ red, x.length ≤ 2) →
        ∃ blocked, Prepared (display done) (remaining es done) (live start done)
          red h N blocked := by
  obtain ⟨done, t, len, _, _, few⟩ := schedule display h valid unique
    (show start.length ≤ N by omega) (by omega)
  have liveEq := t.live_count valid distinct
  refine ⟨done, t, len, by omega, ?_⟩
  intro red num ends
  have room : (live start done).length ≤ N := by omega
  exact prepare (ordered done) (remaining_unique unique) hp few
    (List.filter_sublist.nodup distinct) room red num ends

variable {v : Display} {red pieces : List (List Nat)} {blocked : Nat → Bool}

/-- The actual parity experiment, followed by arbitrary deletions, cannot
leave a row of more than h visits. -/
theorem Prepared.picked_rows {xs chosen kept : List Nat}
    (p : Prepared v es xs red h N blocked)
    (pick : chosen ∈ picks blocked pieces) (trim : kept.Sublist chosen)
    {i m : Nat} (w : Walk v es (fun x => decide (x ∉ kept)) i m) : m + 1 ≤ h := by
  apply p.rows _ _ i m w
  intro j hj
  have mem : j ∈ kept := by simpa using hj
  have good := List.mem_filter.mp ((picks_sublist pick).mem (trim.mem mem))
  simpa using good.2

/-- Feed the exact live count and derived exclusion budget into (6).
Only the order of the surviving arrows, rather than their membership,
is chosen when assembling the physical lists for alternation. -/
theorem Trace.trimmed (t : Trace display es N h past)
    (valid : On start es) (distinct : start.Nodup)
    {s : Nat} (size : start.length + s + 1 = N) (splits : s ≤ 2)
    (p : Prepared (display past) (remaining es past) (live start past) red h N blocked)
    (order : pieces.flatten.Perm (live start past))
    {before kept : List (List Nat)} {copies : Nat}
    (fair : before.Perm (List.replicate copies (picks blocked pieces)).flatten)
    (cost : h * (mass before - mass kept) ≤ 2 * N * before.length) :
    h * N * before.length ≤
      2 * h * (mass kept + before.length * countPairs past) + (3 * h + 10 * N) * before.length := by
  apply trimmed_contacts blocked pieces before kept N h (countPairs past) s copies _ splits _ fair cost
  · rw [order.length_eq, t.live_count valid distinct, size]
  · rw [(order.filter blocked).length_eq]
    exact p.few

end BurntLimit.Phases
