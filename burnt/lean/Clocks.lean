import Assembly
import Balance

/-!
Product clocks for the mixed-sign argument. Each coin has a finite
list of equiprobable faces. A cell coordinate reads a set of coins,
and each coin may affect several coordinates. We derive the covariance
and collision estimates by summation over the full finite product.

The constructor clocks supplies Assembly.Clocks. Its main geometric
inputs are the end incidence lists, neighborhoods affecting those ends,
window balance before assigning ticks, and conflicts. The additional
loss estimate can be obtained from thinning for an independent layer
of target marks. The theorem sample_choice identifies the coordinates
of the parity and marking coins with the original pool experiment.
The theorem free_terminal provides the hypothesis for Balance.local_coin
when forced directions require the final arrow to survive.

This file leaves the physical construction of the role lists, the proof
of their locality, and their use in low-cost schedules to other arguments.
-/

namespace BurntLimit.Clocks

open Assembly

abbrev State := Nat → Nat
abbrev Wheel := Nat × Nat

def put (v : State) (i x : Nat) : State :=
  fun j => if j = i then x else v j

/-- A wheel (i,d) assigns face 0 through d-1 to coordinate i. In the
event of repeated indices the first assigned face takes precedence. -/
def draw : List Wheel → List State
  | [] => [fun _ => 0]
  | (i,d) :: ws => (List.range d).flatMap fun x => (draw ws).map (fun v => put v i x)

variable {α β : Type}

private theorem sum_map (xs : List α) (f : α → β) (g : β → Int) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  simp [total,Function.comp_def]

private theorem sum_flat (xs : List α) (f : α → List β) (g : β → Int) :
    total (xs.flatMap f) g = total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, total_cons, ← ih]
    simp [total]

private theorem sum_congr {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left h]

private theorem sum_comm (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    simp [total_const]
  | cons x xs ih =>
    simp only [total_cons, total_add, ih]

theorem draw_sum (i d : Nat) (ws : List Wheel) (f : State → Int) :
    total (draw ((i,d) :: ws)) f =
      total (List.range d) (fun x => total (draw ws) (fun v => f (put v i x))) := by
  simp only [draw, sum_flat, sum_map]

theorem draw_length (i d : Nat) (ws : List Wheel) :
    (draw ((i,d)::ws)).length = d * (draw ws).length := by
  have t := draw_sum i d ws (fun _ => 1)
  simp [total_const] at t
  exact Int.ofNat_inj.mp (by simpa using t)

/-- A contribution only uses the listed coordinates. -/
def Reads (s : List Nat) (f : State → Int) : Prop :=
  ∀ v w, (∀ i ∈ s, v i = w i) → f v = f w

private theorem fixed {s : List Nat} {f : State → Int} (h : Reads s f)
    (i x : Nat) : Reads s (fun v => f (put v i x)) := by
  intro v w e
  apply h
  intro j hj
  simp [put,e j hj]

private theorem factor (xs : List α) (ys : List β) (f : α → Int) (g : β → α → Int)
    (ih : ∀ y, cov xs f (g y) = 0) :
    ((ys.length : Int) * xs.length) *
        total ys (fun y => total xs (fun a => f a * g y a)) =
      total ys (fun _ => total xs f) * total ys (fun y => total xs (g y)) := by
  rw [Int.mul_assoc, ← total_scale]
  have z (y : β) : (xs.length : Int) * total xs (fun a => f a * g y a) =
      total xs f * total xs (g y) := by
    have := ih y
    unfold cov at this
    omega
  simp only [z, total_scale, total_const, Int.mul_assoc]

theorem independent (ws : List Wheel) {s t : List Nat} {f g : State → Int}
    (hf : Reads s f) (hg : Reads t g) (apart : ∀ i ∈ s, i ∉ t) :
    cov (draw ws) f g = 0 := by
  induction ws generalizing f g with
  | nil => simp [draw,cov,total]
  | cons p ws ih =>
    obtain ⟨i,d⟩ := p
    have step (x : Nat) := ih (fixed hf i x) (fixed hg i x)
    unfold cov
    rw [draw_length, Int.natCast_mul, draw_sum, draw_sum, draw_sum]
    apply Int.sub_eq_zero.mpr
    by_cases mem : i ∈ s
    · have eq (x : Nat) (v : State) : g (put v i x) = g v := by
        apply hg
        intro j hj
        have ne : j ≠ i := fun e => apart i mem (e ▸ hj)
        simp [put,ne]
      have h := factor (draw ws) (List.range d) g (fun x v => f (put v i x)) (by
        intro x
        have z := step x
        simp only [cov,eq] at z
        unfold cov
        rw [Int.mul_comm (total _ g)]
        simpa only [Int.mul_comm (g _) (f _)] using z)
      rw [Int.mul_comm (total _ _) (total _ _)]
      simpa only [List.length_range,eq,Int.mul_comm (g _) (f _)] using h
    · have eq (x : Nat) (v : State) : f (put v i x) = f v := by
        apply hf
        intro j hj
        have ne : j ≠ i := fun e => mem (e ▸ hj)
        simp [put,ne]
      have h := factor (draw ws) (List.range d) f (fun x v => g (put v i x)) (by
        intro x
        simpa only [eq] using step x)
      simpa only [List.length_range,eq] using h

/-- Local observables used to form either coordinate of a cell. -/
structure Entry where
  scope : List Nat
  value : State → Int
  uses : Reads scope value
  unit : ∀ v, (value v).natAbs ≤ 1

def uses (i : Nat) (e : Entry) : Bool := decide (i ∈ e.scope)

/-- A list weight may count each coin several times. -/
private theorem count_union (xs : List α) (ps : List Nat) (f : α → Bool)
    (g : Nat → α → Bool) (R : Nat)
    (cover : ∀ x ∈ xs, f x = true → ∃ i ∈ ps, g i x = true)
    (cap : ∀ i, xs.countP (g i) ≤ R) :
    xs.countP f ≤ ps.length * R := by
  induction ps generalizing f with
  | nil =>
    rw [List.countP_eq_zero.mpr (by
      intro x hx hit
      obtain ⟨i,hi,_⟩ := cover x hx hit
      contradiction)]
    omega
  | cons i ps ih =>
    let rest x := f x && !(g i x)
    have cut : xs.countP f ≤ xs.countP (g i) + xs.countP rest := by
      clear cover cap ih
      induction xs with
      | nil => simp
      | cons x xs ih =>
        cases h : f x <;> cases k : g i x <;>
          simp [rest,h,k] at ih ⊢ <;> omega
    have le := ih rest (by
      intro x hx yes
      obtain ⟨hit,miss⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨k,hk,h⟩ := cover x hx hit
      rcases List.mem_cons.mp hk with rfl | m
      · simp [h] at miss
      · exact ⟨k,m,h⟩)
    rw [List.length_cons,Nat.succ_mul]
    have := cap i
    omega

def atTrial (ws : List Wheel) (j : Nat) : State :=
  ((draw ws)[j]?).getD (fun _ => 0)

def indexed (ws : List Wheel) (e : Entry) (j : Nat) : Int :=
  e.value (atTrial ws j)

theorem index_map (ws : List Wheel) (f : State → α) :
    (List.range (draw ws).length).map (fun i => f (atTrial ws i)) = (draw ws).map f := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  have hu : j < (draw ws).length := by simpa using hj'
  simp [atTrial,List.getElem?_eq_getElem hu]

private theorem index_cov (ws : List Wheel) (a b : Entry) :
    cov (List.range (draw ws).length) (indexed ws a) (indexed ws b) =
      cov (draw ws) a.value b.value := by
  unfold cov indexed total
  rw [List.length_range, index_map ws a.value, index_map ws b.value,
    index_map ws (fun v => a.value v * b.value v)]

/-- At most S reads per end and R incidences per coin imply D = S·R.
The proof permits repeated end contributions and nonidentical radices. -/
theorem local_cell (ws : List Wheel) (es : List Entry) (S R : Nat)
    (footprint : ∀ e ∈ es, e.scope.length ≤ S)
    (load : ∀ i, es.countP (uses i) ≤ R) :
    LocalCell (List.range (draw ws).length) (S * R) (es.map (indexed ws)) := by
  constructor
  · intro f hf x _
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hf
    exact e.unit _
  · intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    rw [List.countP_map]
    refine Nat.le_trans (count_union es e.scope _ uses R ?_ load)
      (Nat.mul_le_mul_right _ (footprint e he))
    intro a _ hit
    change decide (cov _ (indexed ws e) (indexed ws a) ≠ 0) = true at hit
    rw [index_cov] at hit
    apply Classical.byContradiction
    intro no
    apply of_decide_eq_true hit
    apply independent ws e.uses a.uses
    intro i hi ha
    exact no ⟨i,hi,by simp [uses,ha]⟩

/-- Marginal law without division, valid even for empty products. -/
theorem one_coin (ws : List Wheel) (i J : Nat) (f : Nat → Int)
    (hi : ws.lookup i = some J) :
    (J : Int) * total (draw ws) (fun v => f (v i)) =
      (draw ws).length * total (List.range J) f := by
  induction ws with
  | nil => simp at hi
  | cons p ws ih =>
    obtain ⟨k,d⟩ := p
    rw [draw_sum,draw_length,Int.natCast_mul]
    by_cases h : i = k
    · subst k
      simp only [List.lookup_cons,beq_self_eq_true,Option.some.injEq] at hi
      subst d
      simp only [put,ite_true,total_const, total_scale,Int.mul_assoc]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr h] at hi
      simp only [put,h,ite_false,total_const,List.length_range]
      rw [Int.mul_left_comm, ih hi, Int.mul_assoc]

/-- Joint law of two distinct clocks, with all other coins integrated out. -/
theorem two_coins (ws : List Wheel) (i j J : Nat) (f : Nat → Nat → Int)
    (ne : i ≠ j) (hi : ws.lookup i = some J) (hj : ws.lookup j = some J) :
    (J : Int) * J * total (draw ws) (fun v => f (v i) (v j)) =
      (draw ws).length * total (List.range J) (fun x => total (List.range J) (f x)) := by
  induction ws with
  | nil => simp at hi
  | cons p ws ih =>
    obtain ⟨k,d⟩ := p
    rw [draw_sum,draw_length,Int.natCast_mul]
    by_cases h : i = k
    · subst k
      simp at hi
      subst d
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne)] at hj
      simp only [put,Ne.symm ne,ite_false,ite_true]
      rw [Int.mul_assoc,← total_scale]
      have fac (x : Nat) := one_coin ws j J (f x) hj
      simp only [fac,total_scale, Int.mul_assoc]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr h] at hi
      by_cases a : j = k
      · subst k
        simp at hj
        subst d
        simp only [put,ne,ite_false,ite_true]
        rw [Int.mul_assoc,← total_scale]
        have fac (x : Nat) := one_coin ws i J (fun y => f y x) hi
        simp only [fac,total_scale,Int.mul_assoc]
        rw [sum_comm (List.range J) (List.range J) f]
      · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr a] at hj
        simp only [put,h,a,ite_false,total_const,List.length_range]
        rw [Int.mul_left_comm, ih hi hj, Int.mul_assoc]

/-! ### Weighted collisions -/

/-- Starts are numbered 0,...,J−1. An interval lasts at most K ticks,
so two starts can conflict only in this symmetric band. -/
def clash (K a b : Nat) : Bool := decide (a < b + K ∧ b < a + K)

private theorem band_count (K J a : Nat) :
    (List.range J).countP (clash K a) ≤ 2 * K := by
  let l := a - K
  let r := a + K
  let w := r - l
  have cut : l + w = r := by unfold w r l; omega
  have endL : (List.range l).countP (clash K a) = 0 := by
    apply List.countP_eq_zero.mpr
    intro b hb h
    have := List.mem_range.mp hb
    have := of_decide_eq_true h
    unfold l at *
    omega
  have endR : ((List.range J).map (fun i => r+i)).countP (clash K a) = 0 := by
    apply List.countP_eq_zero.mpr
    intro b hb h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    have := of_decide_eq_true h
    unfold r at *
    omega
  have main : (List.range (r + J)).countP (clash K a) ≤ 2*K := by
    rw [List.range_add,List.countP_append,endR,Nat.add_zero,← cut,List.range_add,
      List.countP_append,endL,Nat.zero_add]
    refine Nat.le_trans List.countP_le_length ?_
    rw [List.length_map,List.length_range]
    unfold w r l
    omega
  rw [Nat.add_comm r J,List.range_add,List.countP_append] at main
  omega

private theorem sum_test (xs : List α) (test : α → Bool) :
    total xs (fun x => if test x then 1 else 0) = (xs.countP test : Int) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [total_cons,ih]
    cases h : test x <;> simp [h] <;> omega

theorem collision (ws : List Wheel) (i j K J : Nat)
    (pos : 0 < J) (ne : i ≠ j) (hi : ws.lookup i = some J) (hj : ws.lookup j = some J) :
    J * (draw ws).countP (fun v => clash K (v i) (v j)) ≤ (draw ws).length * (2*K) := by
  have h := two_coins ws i j J (fun a b => if clash K a b then 1 else 0) ne hi hj
  dsimp only at h
  have le := total_mono (List.range J)
    (fun a => total (List.range J) (fun b => if clash K a b then 1 else 0))
    (fun _ => ((2*K : Nat) : Int)) (by
      intro a _
      dsimp only
      rw [sum_test]
      exact Int.ofNat_le.mpr (band_count K J a))
  rw [total_const,List.length_range] at le
  have step := Int.mul_le_mul_of_nonneg_left le (Int.natCast_nonneg (draw ws).length)
  rw [← h, Int.mul_assoc, sum_test (draw ws) (fun v => clash K (v i) (v j)),
    Int.mul_left_comm ((draw ws).length : Int)] at step
  have less := Int.le_of_mul_le_mul_left step
    (show 0 < (J : Int) from Int.ofNat_lt.mpr pos)
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_mul (draw ws).length]
  exact less

/-- A row or component can carry arbitrary visit weight. Its neighbors
are determined before the starts are sampled. -/
structure Window where
  start : Nat
  span : Nat
  weight : Nat
  neighbors : List Nat

def Window.bad (w : Window) (v : State) : Bool :=
  w.neighbors.any (fun j => clash w.span (v w.start) (v j))

def Window.valid (w : Window) (ws : List Wheel) (h J : Nat) : Prop :=
  ws.lookup w.start = some J ∧
  (∀ i ∈ w.neighbors, w.start ≠ i ∧ ws.lookup i = some J) ∧
  h * (w.neighbors.length * (2*w.span)) ≤ J

private theorem union_count (xs : List α) (indices : List Nat) (f : Nat → α → Bool) :
    xs.countP (fun x => indices.any (fun i => f i x)) ≤
      (indices.map (fun i => xs.countP (f i))).sum := by
  induction indices with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons]
    refine Nat.le_trans ?_ (Nat.add_le_add_left ih _)
    clear ih
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.countP_cons,List.countP_cons,List.countP_cons]
      simp only [List.any_cons, Bool.or_eq_true] at ih ⊢
      split <;> split <;> split <;> grind

private theorem sum_cap (xs : List α) (f : α → Nat) (k n : Nat)
    (h : ∀ a ∈ xs, k * f a ≤ n) :
    k * (xs.map f).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun b hb => h b (.tail _ hb))) (h a (.head _))

theorem Window.rate (w : Window) (ws : List Wheel) (h J : Nat)
    (pos : 0 < J) (hw : w.valid ws h J) :
    h * (draw ws).countP w.bad ≤ (draw ws).length := by
  obtain ⟨hi,ok,small⟩ := hw
  let f (i : Nat) (v : State) := clash w.span (v w.start) (v i)
  have union := union_count (draw ws) w.neighbors f
  have base := sum_cap w.neighbors (fun i => (draw ws).countP (f i)) J
    ((draw ws).length * (2*w.span)) (by
      intro i hm
      exact collision ws _ i _ _ pos (ok i hm).1 hi (ok i hm).2)
  have combined : J * (draw ws).countP w.bad ≤
      w.neighbors.length * ((draw ws).length * (2*w.span)) :=
    Nat.le_trans (Nat.mul_le_mul_left J union) base
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm J h]
  apply Nat.le_trans (Nat.mul_le_mul_left h combined)
  rw [Nat.mul_left_comm w.neighbors.length,Nat.mul_left_comm h,Nat.mul_comm J]
  exact Nat.mul_le_mul_left _ small

def omitted (rows : List Window) (v : State) : Nat :=
  (rows.map (fun w => if w.bad v then w.weight else 0)).sum

def weight (rows : List Window) := (rows.map Window.weight).sum

theorem omitted_bound (rows : List Window) (ws : List Wheel) (h J : Nat)
    (pos : 0 < J) (good : ∀ w ∈ rows, w.valid ws h J) :
    (h : Int) * total (draw ws) (fun v => (omitted rows v : Int)) ≤
      (draw ws).length * (weight rows : Int) := by
  induction rows with
  | nil => simp [omitted,weight,total_const]
  | cons w rows ih =>
    have step := ih (fun x hx => good x (.tail _ hx))
    have cap := Nat.mul_le_mul_right w.weight (w.rate ws h J pos (good w (.head _)))
    have eq (v : State) : (omitted (w::rows) v : Int) =
        (w.weight : Int) * (if w.bad v then 1 else 0) + (omitted rows v : Int) := by
      cases he : w.bad v <;> simp [omitted,he]
    have mass : (weight (w::rows) : Int) = w.weight + (weight rows : Int) := by
      simp [weight]
    simp only [eq,total_add,total_scale,sum_test,mass,Int.mul_add]
    refine Int.add_le_add ?_ step
    rw [Int.mul_comm (w.weight : Int),← Int.mul_assoc]
    simpa only [Int.natCast_mul] using Int.ofNat_le.mpr cap

/-! ### Conditional experiments -/

/-- The leading wheels may use different numbers of faces. Coordinates
not touched by this group keep their previously sampled values. -/
def overlay (ws : List Wheel) (t v : State) : State :=
  fun i => if i ∈ ws.map Prod.fst then t i else v i

private theorem overlay_cons (ws : List Wheel) (i x d : Nat) (t v : State) :
    overlay ((i,d)::ws) (put t i x) v = put (overlay ws t v) i x := by
  funext j
  by_cases e : j = i <;> simp only [overlay,put,List.map_cons,List.mem_cons,e,ite_false,ite_true,true_or,false_or]

theorem draw_append (ws base : List Wheel) (f : State → Int) :
    total (draw (ws ++ base)) f =
      total (draw base) (fun v => total (draw ws) (fun t => f (overlay ws t v))) := by
  induction ws generalizing f with
  | nil =>
    have e (t v : State) : overlay [] t v = v := by funext i; simp [overlay]
    simp [draw,e,total]
  | cons p ws ih =>
    obtain ⟨i,d⟩ := p
    rw [List.cons_append,draw_sum]
    simp only [ih,draw_sum i d ws,overlay_cons]
    rw [sum_comm]

theorem product_size (ws base : List Wheel) :
    (draw (ws ++ base)).length = (draw ws).length * (draw base).length := by
  induction ws with
  | nil => simp [draw]
  | cons p ws ih =>
    obtain ⟨i,d⟩ := p
    rw [List.cons_append,draw_length,draw_length,ih,Nat.mul_assoc]

/-- Neighbor lists and component sizes can depend on previous coins.
After conditioning on them, only the start times are still random. -/
theorem conditional_loss (ws base : List Wheel) (h J L : Nat) (rows : State → List Window)
    (loss : State → Nat) (pos : 0 < J)
    (good : ∀ v ∈ draw base, ∀ w ∈ rows v, w.valid ws h J)
    (mass : ∀ v ∈ draw base, weight (rows v) ≤ h*L)
    (paid : ∀ v ∈ draw base, ∀ t ∈ draw ws, loss (overlay ws t v) ≤ omitted (rows v) t)
    (hp : 0 < h) :
    total (draw (ws ++ base)) (fun v => (loss v : Int)) ≤
      (draw (ws ++ base)).length * (L : Int) := by
  rw [draw_append, product_size,Int.natCast_mul,Int.mul_comm _ ((draw base).length : Int),
    Int.mul_assoc,← total_const]
  apply total_mono
  intro v hv
  dsimp only
  apply Int.le_of_mul_le_mul_left _ (show (0 : Int) < h by omega)
  have cond := total_mono (draw ws) (fun t => (loss (overlay ws t v) : Int))
    (fun t => (omitted (rows v) t : Int)) (fun t ht => Int.ofNat_le.mpr (paid _ hv _ ht))
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left cond (Int.natCast_nonneg h)) ?_
  refine Int.le_trans (omitted_bound (rows v) ws h J pos (good v hv)) ?_
  rw [Int.mul_left_comm (h : Int)]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  simpa only [Int.natCast_mul] using Int.ofNat_le.mpr (mass v hv)

/-! ### Two-coordinate cell means -/

open Balance (Side Key Timed)

/-- The input tick can be shifted by the position inside its component.
The two starts use different coins, even when both windows are first. -/
structure Visit where
  timed : Timed
  input : Nat
  target : Nat

structure Address where
  side : Side
  key : Key
  i : Nat
  j : Nat

def raw (a : Address) (r : Visit) (x y : Nat) : Int :=
  if x + r.timed.shift = a.i ∧ y = a.j then
    Balance.read a.side a.key.1 a.key.2 r.timed.slot else 0

def eval (a : Address) (r : Visit) (v : State) := raw a r (v r.input) (v r.target)

/-- The first list names parity, marking and direction coins. The second
contains the possible clock coins, which may depend on the first choices.
An absent role gives no contribution to any cell. -/
structure End where
  earlier : List Nat
  starts : List Nat
  role : State → Option Visit
  localRole : ∀ v w, (∀ i ∈ earlier, v i = w i) → role v = role w
  relevant : ∀ v r, role v = some r → r.input ∈ starts ∧ r.target ∈ starts

def End.scope (e : End) := e.earlier ++ e.starts

def End.value (e : End) (a : Address) (v : State) : Int :=
  match e.role v with
  | none => 0
  | some r => eval a r v

def End.atCell (a : Address) (e : End) : Entry where
  scope := e.scope
  value := e.value a
  uses := by
    intro v w same
    have eq := e.localRole v w (fun i hi => same i (List.mem_append_left _ hi))
    unfold End.value
    rw [← eq]
    cases h : e.role v with
    | none => rfl
    | some r =>
      have ⟨l,r'⟩ := e.relevant _ _ h
      simp only [eval,same _ (List.mem_append_right _ l),same _ (List.mem_append_right _ r')]
  unit := by
    intro v
    unfold End.value
    split
    · decide
    · unfold eval raw
      split
      · unfold Balance.read
        split
        · cases a.side <;> simp only [Balance.sign] <;> split <;> decide
        · decide
      · decide

def ValidVisit (ws : List Wheel) (J : Nat) (r : Visit) :=
  r.input ≠ r.target ∧ ws.lookup r.input = some J ∧ ws.lookup r.target = some J

def Eligible (ws base : List Wheel) (J : Nat) (e : End) :=
  (∀ i ∈ e.earlier, i ∉ ws.map Prod.fst) ∧
  ∀ v ∈ draw base, ∀ r, e.role v = some r → ValidVisit ws J r

private theorem hit_sum (J z : Nat) (c : Int) :
    total (List.range J) (fun x => if x = z then c else 0) = if z < J then c else 0 := by
  induction J with
  | zero => simp [total]
  | succ J ih =>
    rw [List.range_succ]
    have snoc (xs : List Nat) (f : Nat → Int) :
        total (xs ++ [J]) f = total xs f + f J := by simp [total]
    rw [snoc,ih]
    split <;> split <;> split <;> omega

private theorem sum_raw (a : Address) (r : Visit) (J : Nat) (hj : a.j < J) :
    total (List.range J) (fun x => total (List.range J) (raw a r x)) =
      Balance.visit a.side a.key J a.i r.timed := by
  let c := Balance.read a.side a.key.1 a.key.2 r.timed.slot
  have one (x : Nat) : total (List.range J) (raw a r x) =
      if x + r.timed.shift = a.i then c else 0 := by
    unfold raw
    by_cases h : x + r.timed.shift = a.i
    · simp [h,c,hit_sum,hj]
    · simp [h,total_const]
  simp only [one]
  by_cases le : r.timed.shift ≤ a.i
  · have eq (x : Nat) : x + r.timed.shift = a.i ↔ x = a.i - r.timed.shift := by omega
    simp only [eq,hit_sum,Balance.visit]
    unfold c
    split <;> split <;> first | rfl | omega
  · have no (x : Nat) : x + r.timed.shift ≠ a.i := by omega
    simp [no,total_const,Balance.visit,le]

private theorem mean_visit (a : Address) (r : Visit) (ws : List Wheel) (J : Nat)
    (hj : a.j < J) (good : ValidVisit ws J r) :
    (J : Int) * J * total (draw ws) (eval a r) =
      (draw ws).length * Balance.visit a.side a.key J a.i r.timed := by
  obtain ⟨ne,hi,hk⟩ := good
  have e := two_coins ws _ _ J (raw a r) ne hi hk
  rw [sum_raw _ _ _ hj] at e
  exact e

def incidence (es : List End) (v : State) :=
  es.filterMap (fun e => (e.role v).map Visit.timed)

def events (base : List Wheel) (es : List End) :=
  (draw base).flatMap (incidence es)

def output (a : Address) (es : List End) := es.map (fun e => e.value a)

private theorem seen {i J : Nat} {ws : List Wheel} (ok : ws.lookup i = some J) :
    i ∈ ws.map Prod.fst := by
  induction ws with
  | nil => simp at ok
  | cons p ws ih =>
    obtain ⟨j,d⟩ := p
    rw [List.map_cons,List.mem_cons]
    by_cases e : i = j
    · exact .inl e
    · exact .inr (ih (by simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr e] using ok))

private theorem conditional_cell (a : Address) (ws base : List Wheel) (J : Nat)
    (es : List End) (hj : a.j < J) (good : ∀ e ∈ es, Eligible ws base J e)
    (v : State) (hv : v ∈ draw base) :
    (J : Int) * J * total (draw ws) (fun t => signal (output a es) (overlay ws t v)) =
      (draw ws).length * Balance.tick a.side a.key J a.i (incidence es v) := by
  induction es with
  | nil =>
    have zero (u : State) : signal (output a []) u = 0 := rfl
    simp only [zero,total_const]
    simp [Balance.tick,incidence]
  | cons e es ih =>
    have ⟨earlier,valid⟩ := good e (.head _)
    have tail := ih (fun z hz => good z (.tail _ hz))
    have step (u : State) :
        signal (output a (e::es)) u = e.value a u + signal (output a es) u :=
      total_cons (e.value a) (output a es) (fun f => f u)
    have init (t : State) : e.role (overlay ws t v) = e.role v :=
      e.localRole _ _ (fun i hi => by simp [overlay,earlier i hi])
    simp only [step,total_add,Int.mul_add,tail]
    cases h : e.role v with
    | none =>
      simp only [End.value,init,h,total_const,Int.mul_zero,Int.zero_add]
      simp [incidence,h]
    | some r =>
      have hr := valid v hv r h
      have proj (t : State) (i : Nat) (ok : ws.lookup i = some J) : overlay ws t v i = t i := by
        have mem : i ∈ ws.map Prod.fst := seen ok
        simp [overlay,mem]
      have pick (t : State) : e.value a (overlay ws t v) = eval a r t := by
        simp only [End.value,init,h,eval,proj _ _ hr.2.1,proj _ _ hr.2.2]
      simp only [pick,mean_visit a r ws J hj hr]
      simp [Balance.tick,incidence,h,Int.mul_add]

theorem cell_mean (a : Address) (ws base : List Wheel) (J : Nat)
    (es : List End) (hj : a.j < J) (good : ∀ e ∈ es, Eligible ws base J e) :
    (J : Int) * J * total (draw (ws ++ base)) (signal (output a es)) =
      (draw ws).length * Balance.tick a.side a.key J a.i (events base es) := by
  rw [draw_append,← total_scale]
  change _ = _ * total ((draw base).flatMap (incidence es)) _
  rw [sum_flat,← total_scale]
  apply sum_congr
  exact conditional_cell a ws base J es hj good

/-! ### Summing all windows -/

def line (J K j : Nat) (side : Side) (k : Key) : List Address :=
  (List.range (J+K)).map (fun i => ⟨side,k,i,j⟩)

def board (J K : Nat) (keys : List Key) : List Address :=
  (List.range J).flatMap (fun j => keys.flatMap (line J K j .P) ++ keys.flatMap (line J K j .Q))

private def charge (ts : List State) (es : List End) (a : Address) : Nat :=
  (total ts (signal (output a es))).natAbs

def scale (ws : List Wheel) (es : List End) (a : Address) : List (Nat → Int) :=
  (es.map (End.atCell a)).map (indexed ws)

private theorem indexed_bias (ws : List Wheel) (es : List End) (ads : List Address) :
    bias (List.range (draw ws).length) (ads.map (scale ws es)) =
      (ads.map (charge (draw ws) es)).sum := by
  unfold bias
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  change (total _ (signal (scale ws es a))).natAbs = _
  have eq : signal (scale ws es a) = fun j => signal (output a es) (atTrial ws j) := by
    funext j
    simp [signal,total,scale,output,indexed,End.atCell,Function.comp_def]
  rw [eq]
  unfold total charge
  rw [index_map ws (signal (output a es))]
  rfl

private theorem scale_map (xs : List α) (m n : Nat) (f g : α → Nat)
    (h : ∀ x, m*f x = n*g x) :
    m * (xs.map f).sum = n * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Nat.mul_add,h,ih]

private theorem column (ws base : List Wheel) (J K j : Nat) (s : Side)
    (es : List End) (hj : j < J) (good : ∀ e ∈ es, Eligible ws base J e)
    (keys : List Key) :
    J * J * ((keys.flatMap (line J K j s)).map (charge (draw (ws ++ base)) es)).sum =
      (draw ws).length * (keys.map (Balance.cost s J K (events base es))).sum := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,Nat.mul_add,List.map_cons,List.sum_cons,
      Nat.mul_add (draw ws).length,ih,line,List.map_map]
    congr 1
    unfold Balance.cost
    apply scale_map
    intro i
    have eq := congrArg Int.natAbs (cell_mean ⟨s,k,i,j⟩ ws base J es hj good)
    simpa [charge,Int.natAbs_mul] using eq

theorem board_mean (ws base : List Wheel) (J K : Nat) (es : List End)
    (good : ∀ e ∈ es, Eligible ws base J e) (keys : List Key) :
    let all := ws ++ base
    let bundle := (board J K keys).map (scale all es)
    J * J * bias (List.range (draw all).length) bundle =
      J * ((draw ws).length * ((keys.map (Balance.cost .P J K (events base es))).sum +
        (keys.map (Balance.cost .Q J K (events base es))).sum)) := by
  intro all bundle
  unfold bundle all
  rw [indexed_bias,board]
  suffices ∀ js : List Nat, (∀ j ∈ js, j < J) →
      J * J * ((js.flatMap (fun j => keys.flatMap (line J K j .P) ++
          keys.flatMap (line J K j .Q))).map (charge (draw (ws ++ base)) es)).sum =
        js.length * ((draw ws).length * ((keys.map (Balance.cost .P J K (events base es))).sum +
          (keys.map (Balance.cost .Q J K (events base es))).sum)) by
    simpa using this (List.range J) (fun _ m => List.mem_range.mp m)
  intro js
  induction js with
  | nil => simp
  | cons j js ih =>
    intro h
    have lt := h j (.head _)
    have tail := ih (fun i m => h i (.tail _ m))
    rw [List.flatMap_cons,List.map_append,List.sum_append,Nat.mul_add,tail,List.map_append,
      List.sum_append,Nat.mul_add,column ws base J K j .P es lt good,
      column ws base J K j .Q es lt good,← Nat.mul_add,List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- With the two unshifted window discrepancies paid, timing contributes
at most 4K per incidence in the numerator. The number of cells does not
enter this estimate. -/
theorem board_bound (ws base : List Wheel) (J K A : Nat) (es : List End)
    (good : ∀ e ∈ es, Eligible ws base J e) (keys : List Key) (nd : keys.Nodup)
    (pos : 0 < J) (bound : ∀ z ∈ events base es, z.shift ≤ K)
    (fit : 4*K * (events base es).length +
      J * (Balance.discrepancy .P keys ((events base es).map Timed.slot) +
        Balance.discrepancy .Q keys ((events base es).map Timed.slot)) ≤
      J * ((draw base).length * A)) :
    let all := ws ++ base
    bias (List.range (draw all).length) ((board J K keys).map (scale all es)) ≤
      (draw all).length * A := by
  have p := Balance.shifted_clock .P J K (events base es) bound keys nd
  have q := Balance.shifted_clock .Q J K (events base es) bound keys nd
  intro all
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos pos)
  have both := Nat.add_le_add p q
  rw [Nat.add_add_add_comm,← Nat.add_mul,← Nat.mul_add J,← Nat.add_mul,
    show (2:Nat)+2 = 4 by decide] at both
  have le := Nat.mul_le_mul_left J (Nat.mul_le_mul_left (draw ws).length (Nat.le_trans both fit))
  unfold all
  rw [board_mean ws base J K es good keys,product_size]
  refine Nat.le_trans le (Nat.le_of_eq ?_)
  ac_rfl

private theorem event_count (base : List Wheel) (es : List End) :
    (events base es).length ≤ (draw base).length * es.length := by
  unfold events
  induction draw base with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (List.length_filterMap_le _ _)

private theorem scale_fit {n h J K W : Nat} (base : List Wheel) (es : List End) (keys : List Key)
    (hp : 0 < h) (hn : h ≤ n) (count : es.length ≤ 2*n) (room : h*K ≤ J)
    (window :
      Balance.discrepancy .P keys ((events base es).map Timed.slot) +
      Balance.discrepancy .Q keys ((events base es).map Timed.slot) ≤
        (draw base).length * (W * (n/h))) :
    4*K * (events base es).length +
      J * (Balance.discrepancy .P keys ((events base es).map Timed.slot) +
        Balance.discrepancy .Q keys ((events base es).map Timed.slot)) ≤
      J * ((draw base).length * ((16+W)*(n/h))) := by
  have one := (Nat.le_div_iff_mul_le hp).mpr (show 1*h ≤ n by omega)
  have cut := Nat.lt_mul_div_succ n hp
  rw [Nat.mul_add,Nat.mul_one] at cut
  have le : n ≤ 2*(h*(n/h)) := by
    have := Nat.mul_le_mul_left h one
    omega
  have e := Nat.le_trans (event_count base es)
    (Nat.mul_le_mul_left _ (Nat.le_trans count (Nat.mul_le_mul_left 2 le)))
  rw [Nat.add_mul 16 W,Nat.mul_add (draw base).length,Nat.mul_add J ((draw base).length * (16 * (n/h)))]
  refine Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left (4*K) e) ?_)
    (Nat.mul_le_mul_left J window)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ room)
  rw [show (16:Nat) = 4*2*2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

/-! ### Indexing the pool -/

variable {n h : Nat}

def axes (p : Pool n h) :=
  ((List.range p.N).map (fun i => (i,h))) ++
  ((List.range p.pieces.length).map (fun i => (p.N+i,2)))

private theorem power (ids : List Nat) (f : Nat → Nat) (J : Nat) :
    (draw (ids.map (fun i => (f i,J)))).length = J ^ ids.length := by
  induction ids with
  | nil => simp [draw]
  | cons i is ih =>
    rw [List.map_cons,draw_length,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem axes_length (p : Pool n h) (hp : 0 < h) :
    (draw (axes p)).length = p.outcomes.length := by
  have cnt := congrArg List.length
    (Trimming.samples_fair h (List.range p.N) (picks p.blocked p.pieces))
  rw [List.length_map,List.length_flatten,List.map_replicate,List.sum_replicate_nat,
    Trimming.marks_length _ hp,List.length_range,picks_length] at cnt
  unfold axes Pool.outcomes
  rw [product_size,power _ (fun i => i) h,power _ (fun i => p.N+i) 2,List.length_range,List.length_range,cnt]

theorem pool_index (p : Pool n h) (hp : 0 < h) (ws extra : List Wheel) :
    p.trials (draw (ws ++ extra)).length =
      List.range (draw (ws ++ (extra ++ axes p))).length := by
  unfold Pool.trials
  rw [List.length_flatten,List.map_replicate,List.sum_replicate_nat,← List.append_assoc,
    product_size (ws ++ extra) (axes p),axes_length p hp]

def indexedLoss (all : List Wheel) (loss : State → Nat) (j : Nat) := loss (atTrial all j)

/-- Construct the fields of Assembly.Clocks. The geometric inputs are
the unshifted window discrepancy, the supports of physical ends,
and the rows and tests used to charge omissions. W is a coefficient
for missing window roles and for pre-existing losses. -/
def clocks (p : Pool n h) (hp : 0 < h) (hn : h ≤ n)
    (ws extra : List Wheel) (J K W S R : Nat) (pos : 0 < J) (room : h*K ≤ J)
    (keys : List Key) (nd : keys.Nodup) (es : List End) (count : es.length ≤ 2*n)
    (loss more : State → Nat) (rows : State → List Window)
    (short : ∀ e ∈ es, e.scope.length ≤ S)
    (load : ∀ i, es.countP (fun e => decide (i ∈ e.scope)) ≤ R)
    (good : ∀ e ∈ es, Eligible ws (extra ++ axes p) J e)
    (bound : ∀ z ∈ events (extra ++ axes p) es, z.shift ≤ K)
    (window :
      Balance.discrepancy .P keys ((events (extra ++ axes p) es).map Timed.slot) +
      Balance.discrepancy .Q keys ((events (extra ++ axes p) es).map Timed.slot) ≤
        (draw (extra ++ axes p)).length * (W * (n/h)))
    (grid : ∀ v ∈ draw (extra ++ axes p), ∀ w ∈ rows v, w.valid ws h J)
    (mass : ∀ v ∈ draw (extra ++ axes p), weight (rows v) ≤ 2*n)
    (paid : ∀ v ∈ draw (extra ++ axes p), ∀ t ∈ draw ws,
      loss (overlay ws t v) ≤ omitted (rows v) t)
    (earlier : let all := ws ++ (extra ++ axes p)
      total (draw all) (fun v => (more v : Int)) ≤
        (draw all).length * ((W * (n/h) : Nat) : Int)) :
    Assembly.Clocks p (draw (ws ++ extra)).length (16+W) (S*R) (board J K keys).length where
  loss := indexedLoss (ws ++ (extra ++ axes p)) (fun v => loss v + more v)
  cells := (board J K keys).map (scale (ws ++ (extra ++ axes p)) es)
  losses := by
    let base := extra ++ axes p
    have cap : 2*n ≤ h * (16 * (n/h)) := by
      have step := Nat.lt_mul_div_succ n hp
      rw [Nat.mul_add,Nat.mul_one] at step
      have := Nat.mul_le_mul_left h ((Nat.le_div_iff_mul_le hp).mpr
        (show 1*h ≤ n by omega))
      rw [Nat.mul_left_comm h 16]
      omega
    have paid' := conditional_loss ws base h J (16*(n/h)) rows loss pos grid
      (fun v hv => Nat.le_trans (mass _ hv) cap) paid hp
    rw [pool_index p hp, List.length_range]
    unfold indexedLoss total
    rw [index_map _ (fun v => ((loss v + more v : Nat) : Int))]
    change total (draw (ws ++ base)) _ ≤ _
    rw [Nat.add_mul 16 W,Int.natCast_add,Int.mul_add]
    simp only [Int.natCast_add,total_add]
    exact Int.add_le_add paid' earlier
  small_bias := by
    rw [pool_index p hp, List.length_range]
    exact board_bound ws _ J K _ es good keys nd pos bound (scale_fit _ _ _ hp hn count room window)
  local_cells := by
    intro c hc
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    rw [pool_index p hp]
    apply local_cell
    · intro e he
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp he
      exact short e m
    · intro i
      rw [List.countP_map]
      exact load i
  bounded_cells := by simp
  bounded_ends := by
    intro c hc
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
    simpa [scale] using count

/-! ### Target continuations after the clocks are assigned -/

def marked (i : Nat) (v : State) : Int := if v i = 0 then 1 else 0

def unmarked : List Nat → State → Int
  | [], _ => 1
  | i::is, v => (1 - marked i v) * unmarked is v

private theorem local_miss (is : List Nat) : Reads is (unmarked is) := by
  induction is with
  | nil => exact fun _ _ _ => rfl
  | cons i is ih =>
    intro v w h
    rw [unmarked,unmarked,ih v w (fun j hj => h j (.tail _ hj))]
    simp [marked,h i (.head _)]

private theorem mark_rate (ws : List Wheel) (i h : Nat)
    (hp : 0 < h) (atI : ws.lookup i = some h) :
    (h : Int) * total (draw ws) (marked i) = (draw ws).length := by
  have t := one_coin ws i h (fun x => if x = 0 then 1 else 0) atI
  rw [hit_sum h 0 1,if_pos hp,Int.mul_one] at t
  exact t

private theorem unmarked_flag (is : List Nat) (v : State) :
    unmarked is v = if is.all (fun i => v i != 0) then 1 else 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [unmarked,ih,List.all_cons]
    by_cases h : v i = 0 <;> simp [h,marked]

private theorem miss_step (ws : List Wheel) (i h : Nat) (is : List Nat)
    (hp : 0 < h) (hi : i ∉ is) (atI : ws.lookup i = some h) :
    (h : Int) * total (draw ws) (unmarked (i::is)) =
      (↑(h-1 : Nat) : Int) * total (draw ws) (unmarked is) := by
  have single : Reads [i] (marked i) := by
    intro v w he
    simp [marked,he i (.head _)]
  have ci := independent ws single (local_miss is) (by simpa using hi)
  have size := mark_rate ws i h hp atI
  unfold cov at ci
  have mult : (h : Int) * total (draw ws) (fun v => marked i v * unmarked is v) =
      total (draw ws) (unmarked is) := by
    by_cases pos : (draw ws).length = 0
    · simp [List.length_eq_zero_iff.mp pos,total]
    apply Int.eq_of_mul_eq_mul_left (show ((draw ws).length : Int) ≠ 0 by omega)
    rw [Int.mul_left_comm, Int.sub_eq_zero.mp ci,← Int.mul_assoc,size]
  have prod : unmarked (i::is) = fun v => unmarked is v - marked i v * unmarked is v := by
    funext v
    rw [unmarked,Int.sub_mul,Int.one_mul]
  rw [prod,total_sub,Int.mul_sub,mult,Int.ofNat_sub hp,Int.sub_mul,Int.natCast_one,Int.one_mul]

theorem miss_law (ws : List Wheel) (h : Nat) (is : List Nat)
    (hp : 0 < h) (nd : is.Nodup) (valid : ∀ i ∈ is, ws.lookup i = some h) :
    h^is.length * (draw ws).countP (fun v => is.all (fun i => v i != 0)) =
      (h-1)^is.length * (draw ws).length := by
  have law : (↑(h ^ is.length : Nat) : Int) * total (draw ws) (unmarked is) =
      (↑((h-1)^is.length : Nat) : Int) * (draw ws).length := by
    induction is with
    | nil =>
      have one : unmarked [] = fun _ => 1 := rfl
      simp [one,total_const]
    | cons i is ih =>
      have ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      have step := miss_step ws i h is hp fresh (valid i (.head _))
      rw [List.length_cons,Nat.pow_succ,Nat.pow_succ,Int.natCast_mul,Int.natCast_mul,
        Int.mul_assoc,step,Int.mul_left_comm,ih rest (fun j m => valid j (.tail _ m))]
      ac_rfl
  have eq : unmarked is = fun v => if is.all (fun i => v i != 0) then 1 else 0 :=
    funext (unmarked_flag is)
  rw [eq,sum_test (draw ws) (fun v => is.all (fun i => v i != 0))] at law
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,Int.natCast_mul _ (draw ws).length]
  exact law

/-- Preselect any h² distinct row IDs on a sufficiently long
continuation. Repeated edges of a row need not be independent. -/
theorem continuation (ws : List Wheel) (h : Nat) (is : List Nat)
    (hp : 0 < h) (nd : is.Nodup) (valid : ∀ i ∈ is, ws.lookup i = some h)
    (long : is.length = h*h) :
    (h : Int) * total (draw ws) (unmarked is) ≤ (draw ws).length := by
  have law := miss_law ws h is hp nd valid
  rw [long] at law
  have eq : unmarked is = fun v => if is.all (fun i => v i != 0) then 1 else 0 :=
    funext (unmarked_flag is)
  rw [eq,sum_test (draw ws) (fun v => is.all (fun i => v i != 0)),← Int.natCast_mul]
  apply Int.ofNat_le.mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := h*h) hp)
  rw [Nat.mul_left_comm,law,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Trimming.long_run h hp)

/-- Each row contributes one mark test and up to four continuation
tests. Tests can be repeated to charge by visits instead of rows. -/
inductive Test where
  | mark : Nat → Test
  | escape : List Nat → Test

def Test.valid (ws : List Wheel) (h : Nat) : Test → Prop
  | .mark i => ws.lookup i = some h
  | .escape is => is.Nodup ∧ (∀ i ∈ is, ws.lookup i = some h) ∧ is.length = h*h

def Test.fires : Test → State → Int
  | .mark i => marked i
  | .escape is => unmarked is

private theorem tests_bound (ws : List Wheel) (h : Nat) (tests : List Test)
    (hp : 0 < h) (good : ∀ t ∈ tests, t.valid ws h) :
    (h : Int) * total (draw ws) (fun v => total tests (fun t => t.fires v)) ≤
      (draw ws).length * (tests.length : Int) := by
  induction tests with
  | nil =>
    have zero (v : State) : total ([] : List Test) (fun t => t.fires v) = 0 := rfl
    simp [zero,total_const]
  | cons t tests ih =>
    have head : (h : Int) * total (draw ws) t.fires ≤ (draw ws).length := by
      have valid := good t (.head _)
      cases t with
      | mark i => exact Int.le_of_eq (mark_rate ws i h hp valid)
      | escape is => exact continuation ws h is hp valid.1 valid.2.1 valid.2.2
    have tail := ih (fun z hz => good z (.tail _ hz))
    simp only [total_cons,total_add,List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one]
    omega

/-- This supplies the additional-loss estimate in clocks. The tested
paths may depend on all ticks. Only the later independent marks remain
unseen when the lists of tested IDs are chosen. -/
theorem thinning (marks base : List Wheel) (h L : Nat) (tests : State → List Test)
    (more : State → Nat) (hp : 0 < h)
    (good : ∀ v ∈ draw base, ∀ t ∈ tests v, t.valid marks h)
    (cap : ∀ v ∈ draw base, (tests v).length ≤ h*L)
    (paid : ∀ v ∈ draw base, ∀ t ∈ draw marks,
      (more (overlay marks t v) : Int) ≤ total (tests v) (fun q => q.fires t)) :
    total (draw (marks ++ base)) (fun v => (more v : Int)) ≤
      (draw (marks ++ base)).length * (L : Int) := by
  rw [draw_append,product_size,Int.natCast_mul,Int.mul_comm _ ((draw base).length : Int),
    Int.mul_assoc,← total_const]
  apply total_mono
  intro v hv
  dsimp only
  apply Int.le_of_mul_le_mul_left _ (show (0 : Int) < h by omega)
  have cond := total_mono (draw marks) (fun t => (more (overlay marks t v) : Int))
    (fun t => total (tests v) (fun q => q.fires t)) (paid _ hv)
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left cond (Int.natCast_nonneg h)) ?_
  refine Int.le_trans (tests_bound marks h (tests v) hp (good v hv)) ?_
  rw [Int.mul_left_comm (h : Int)]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  simpa only [Int.natCast_mul] using Int.ofNat_le.mpr (cap v hv)

/-! ### Alignment of physical parity and marking coins -/

private theorem product_map (ws base : List Wheel) (f : State → α) :
    (draw (ws ++ base)).map f =
      (draw ws).flatMap (fun t => (draw base).map (fun v => f (overlay ws t v))) := by
  induction ws generalizing f with
  | nil =>
    have e (t v : State) : overlay [] t v = v := by funext i; simp [overlay]
    simp [draw,e]
  | cons p ws ih =>
    obtain ⟨i,d⟩ := p
    rw [List.cons_append,draw,draw,List.map_flatMap,List.flatMap_assoc]
    simp only [List.map_map,List.flatMap_map,Function.comp_def,ih,overlay_cons]

private theorem uniform_flat (xs : List α) (ys : List β) :
    (xs.flatMap (fun _ => ys)) = (List.replicate xs.length ys).flatten := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [List.flatMap_cons,ih,List.length_cons,List.replicate_succ,List.flatten_cons]

def decodeMarks (ids : List Nat) (v : State) : Trimming.Mark :=
  fun i => decide (i ∈ ids) && (v i == 0)

def decodePicks (bad : Nat → Bool) : List (List Nat) → Nat → State → List Nat
  | [], _, _ => []
  | x::xs, k, v => alternate bad (v k == 0) x ++ decodePicks bad xs (k+1) v

private theorem readPicks (bad : Nat → Bool) (xs : List (List Nat)) (k : Nat)
    (v w : State) (agree : ∀ i ≥ k, i < k + xs.length → v i = w i) :
    decodePicks bad xs k v = decodePicks bad xs k w := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at agree
    rw [decodePicks,decodePicks,agree k (by omega) (by omega),ih (k+1)
      (fun i hi hi' => agree i (by omega) (by omega))]

private theorem parity_draw (bad : Nat → Bool) (xs : List (List Nat)) (k : Nat) :
    (draw ((List.range' k xs.length).map (fun i => (i,2)))).map (decodePicks bad xs k) =
      picks bad xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    have step (i : Nat) (v : State) :
        decodePicks bad (x::xs) k (put v k i) =
          alternate bad (i == 0) x ++ decodePicks bad xs (k+1) v := by
      rw [decodePicks,readPicks bad xs (k+1) (put v k i) v
        (fun j hj _ => by simp [put,show j ≠ k by omega])]
      simp [put]
    rw [List.length_cons,List.range'_succ,List.map_cons,draw,picks,
      show List.range 2 = [0,1] from rfl,← ih (k+1)]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
      List.map_map,Function.comp_def,step]
    rfl

private theorem marks_draw (ids : List Nat) (hp : 0 < h) :
    (draw (ids.map (fun i => (i,h)))).map (decodeMarks ids) = Trimming.marks h ids := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    let update (b : Bool) (m : Trimming.Mark) : Trimming.Mark :=
      fun j => if j = i then b else m j
    have step (x : Nat) (v : State) : decodeMarks (i::ids) (put v i x) =
        update (x == 0) (decodeMarks ids v) := by
      funext j
      by_cases e : j = i <;> simp [decodeMarks,put,e,update,List.mem_cons]
    rw [List.map_cons,draw,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
      List.map_append,List.map_flatMap]
    simp only [List.map_map, Function.comp_def, step, beq_self_eq_true,
      beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero _)]
    rw [uniform_flat,List.length_range]
    rw [Trimming.marks,← ih]
    simp only [List.map_map,Function.comp_def]
    rfl

def sample (p : Pool n h) (v : State) : Trimming.Trial :=
  (decodePicks p.blocked p.pieces p.N v, decodeMarks (List.range p.N) v)

theorem sample_axes (p : Pool n h) (hp : 0 < h) :
    (draw (axes p)).map (sample p) = p.outcomes := by
  let ms := (List.range p.N).map (fun i => (i,h))
  have indices : ms.map Prod.fst = List.range p.N := by simp [ms,Function.comp_def]
  have pick (t v : State) : decodePicks p.blocked p.pieces p.N (overlay ms t v) =
      decodePicks p.blocked p.pieces p.N v := by
    apply readPicks
    intro i hi _
    simp [overlay,indices, Nat.not_lt.mpr hi]
  have mark (t v : State) :
      decodeMarks (List.range p.N) (overlay ms t v) = decodeMarks (List.range p.N) t := by
    funext i
    by_cases e : i < p.N <;> simp [overlay,indices,decodeMarks,e]
  have eq (t v : State) : sample p (overlay ms t v) =
      (decodePicks p.blocked p.pieces p.N v,decodeMarks (List.range p.N) t) :=
    Prod.ext (pick t v) (mark t v)
  unfold axes Pool.outcomes Trimming.samples
  rw [product_map ms,← marks_draw _ hp,← parity_draw p.blocked p.pieces p.N,
    List.flatMap_map]
  simp only [eq,List.range'_eq_map_range,List.map_map,Function.comp_def]
  rfl

/-- Prepending ticks and extra direction coins on fresh coordinates
leaves exactly the repetitions used by Pool.choice, in the same order. -/
theorem sample_repeat (p : Pool n h) (hp : 0 < h) (extra : List Wheel)
    (fresh : ∀ i ∈ extra.map Prod.fst, p.N + p.pieces.length ≤ i) :
    (draw (extra ++ axes p)).map (sample p) =
      (List.replicate (draw extra).length p.outcomes).flatten := by
  have stable (t v : State) : sample p (overlay extra t v) = sample p v := by
    apply Prod.ext
    · apply readPicks
      intro i _ hi
      have ne : i ∉ extra.map Prod.fst := fun m => Nat.not_le.mpr hi (fresh i m)
      simp [overlay,ne]
    · change decodeMarks _ _ = decodeMarks _ _
      funext i
      by_cases e : i < p.N
      · have ne : i ∉ extra.map Prod.fst := fun m => by have := fresh i m; omega
        simp [overlay,ne,decodeMarks]
      · simp [decodeMarks,e]
  rw [product_map]
  simp only [stable]
  rw [uniform_flat,sample_axes p hp]

theorem sample_choice (p : Pool n h) (hp : 0 < h) (extra : List Wheel)
    (fresh : ∀ i ∈ extra.map Prod.fst, p.N + p.pieces.length ≤ i) (j : Nat)
    (mem : j ∈ p.trials (draw extra).length) :
    p.choice (draw extra).length j = sample p (atTrial (extra ++ axes p) j) := by
  have eq := sample_repeat p hp extra fresh
  unfold Pool.trials at mem
  rw [List.mem_range,← eq,List.length_map] at mem
  unfold Pool.choice Trimming.trialAt
  rw [← eq,List.getElem?_map]
  simp [atTrial,List.getElem?_eq_getElem mem]

/-! ### Correcting the last singleton -/

private theorem alternating {x : Nat} {xs : List Nat} (bad : Nat → Bool)
    (nd : xs.Nodup) (t : x ∈ alternate bad true xs) (f : x ∈ alternate bad false xs) :
    False := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.nodup_cons] at nd
    have m : x ∈ alternate bad true ys := by simpa [alternate] using f
    have neq : x ≠ y := by
      intro e
      exact nd.1 (e ▸ List.filter_sublist.mem ((alternate_sublist bad true ys).mem m))
    apply ih nd.2 m
    cases e : bad y <;> simpa [alternate,e,neq] using t

private def has (x : Nat) (xs : List Nat) := decide (x ∈ xs)

private theorem half_picks (x : Nat) (bad : Nat → Bool) (pieces : List (List Nat))
    (nd : pieces.flatten.Nodup) :
    2 * (picks bad pieces).countP (has x) ≤ (picks bad pieces).length := by
  induction pieces with
  | nil => simp [picks,has]
  | cons p ps ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    specialize ih nd.2.1
    rw [picks,List.countP_append,List.length_append,List.length_map,List.length_map]
    by_cases inP : x ∈ p
    · have skip (w : List Nat) (no : x ∉ w) :
          ((picks bad ps).map (w ++ ·)).countP (has x) = 0 := by
        rw [List.countP_map,List.countP_eq_zero]
        intro z hz
        have miss : x ∉ z := fun m => nd.2.2 x inP x
          (List.filter_sublist.mem ((picks_sublist hz).mem m)) rfl
        simp [has,no,miss]
      by_cases yes : x ∈ alternate bad true p
      · rw [skip _ (alternating bad nd.1 yes), List.countP_map]
        have := List.countP_le_length (l := picks bad ps)
          (p := has x ∘ (alternate bad true p ++ ·))
        omega
      · rw [skip _ yes,List.countP_map]
        have := List.countP_le_length (l := picks bad ps)
          (p := has x ∘ (alternate bad false p ++ ·))
        omega
    · have same (b : Bool) : has x ∘ (alternate bad b p ++ ·) = has x := by
        have no : x ∉ alternate bad b p := fun m =>
          inP (List.filter_sublist.mem ((alternate_sublist bad b p).mem m))
        funext z
        simp [has,no]
      rw [List.countP_map,List.countP_map,same,same]
      omega

private theorem half_repeat (xs : List α) (test : α → Bool) (k : Nat)
    (le : 2*xs.countP test ≤ xs.length) :
    2 * (List.replicate k xs).flatten.countP test ≤ (List.replicate k xs).flatten.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,List.countP_append,List.length_append]
    omega

/-- A direction forced only by a surviving terminal arrow is free on
at least half the actual trials, including extra independent choices.
No assumption about the forcing bias or the dependence graph is needed. -/
theorem free_terminal (p : Pool n h) (hp : 0 < h) (extra : List Wheel)
    (fresh : ∀ i ∈ extra.map Prod.fst, p.N + p.pieces.length ≤ i)
    (nd : p.pieces.flatten.Nodup) (x : Nat) (r : State → Balance.Trial)
    (force : ∀ v ∈ draw (extra ++ axes p), (r v).fixed.isNone = false →
      x ∈ Trimming.keep h (List.range p.N) p.graph (sample p v)) :
    let trials := (draw (extra ++ axes p)).map r
    trials.length ≤ 2 * Balance.free trials := by
  have fair := half_repeat (picks p.blocked p.pieces) (has x)
    (Trimming.marks h (List.range p.N)).length (half_picks x _ _ nd)
  rw [← Trimming.samples_fair h (List.range p.N), List.length_map,List.countP_map] at fair
  have pre := half_repeat p.outcomes (has x ∘ Prod.fst) (draw extra).length fair
  rw [← sample_repeat p hp extra fresh,List.length_map,List.countP_map] at pre
  intro trials
  suffices trials.length ≤ Balance.free trials +
      (draw (extra ++ axes p)).countP ((has x ∘ Prod.fst) ∘ sample p) by
    have len : trials.length = (draw (extra ++ axes p)).length := List.length_map _
    omega
  unfold trials Balance.free
  rw [List.length_map,List.countP_map]
  clear pre
  generalize draw (extra ++ axes p) = states at *
  induction states with
  | nil => simp
  | cons v states ih =>
    have use : (r v).fixed.isNone = false → x ∈ (sample p v).1 :=
      fun off => (Trimming.prune_sublist _ _ _ _ _ _).mem (force _ (.head _) off)
    have tail := ih (fun z hz => force z (.tail _ hz))
    rw [List.length_cons,List.countP_cons,List.countP_cons]
    cases hit : (r v).fixed.isNone with
    | true => simp only [Function.comp_apply,hit,ite_true] at tail ⊢; omega
    | false =>
      have mem : has x (sample p v).1 = true := decide_eq_true (use hit)
      simp only [Function.comp_apply,hit,mem,ite_true] at tail ⊢
      omega

/-- The extra sample multiplier in Assembly.route is positive when
each added direction coin or clock has at least one face. -/
theorem draw_positive (ws : List Wheel) (hp : ∀ w ∈ ws, 0 < w.2) : 0 < (draw ws).length := by
  induction ws with
  | nil => exact Nat.zero_lt_succ _
  | cons p ws ih =>
    obtain ⟨i,d⟩ := p
    rw [draw_length]
    exact Nat.mul_pos (hp _ (.head _)) (ih (fun w hw => hp w (.tail _ hw)))

/-- The count of cells depends only on the chosen windows, maximum
shift and tick range. The two sides occupy separate coordinates. -/
theorem board_size (J K : Nat) (keys : List Key) :
    (board J K keys).length = J * (2 * (keys.length * (J+K))) := by
  have side (s : Side) (j : Nat) : (keys.flatMap (line J K j s)).length = keys.length * (J+K) := by
    induction keys with
    | nil => simp
    | cons k ks ih =>
      rw [List.flatMap_cons,List.length_append,ih,line,List.length_map,List.length_range,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold board
  rw [List.length_flatMap]
  simp only [List.length_append,side,← Nat.two_mul]
  change ((List.range J).map (Function.const Nat (2 * (keys.length * (J+K))))).sum = _
  rw [List.map_const,List.sum_replicate_nat,List.length_range]

end BurntLimit.Clocks
