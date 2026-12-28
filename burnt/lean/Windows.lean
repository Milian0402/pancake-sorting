import Clocks

/-!
Independent correction coins for all chain ends. The pre-clock
experiment supplies the initial orientations and surviving arrows.
Each chain receives a separate wheel, using one fixed threshold on every
free trial. The actual slot lists in a joint draw give the window
estimate required by Clocks.clocks after bounded erasures.
-/

namespace BurntLimit.Windows

open Clocks Assembly
open Balance (Port Slot Trial World Timed Key Side)

structure Chain where
  a : Port
  b : Port
  arrow : Nat
  coin : Nat
  plan : State → Trial

def Chain.ends (c : Chain) := [c.a,c.b]

def Chain.trials (c : Chain) (base : List Wheel) := (draw base).map c.plan

def Chain.width (c : Chain) (base : List Wheel) :=
  2 * Balance.free (c.trials base)

def Chain.yes (c : Chain) (base : List Wheel) :=
  let ts := c.trials base
  ((Balance.free ts : Int) - Balance.forced ts).toNat

/-- The order on the coin axis is independent of the trial. -/
def Chain.orient (c : Chain) (base : List Wheel) (t : Trial) (x : Nat) : World :=
  ⟨t,t.fixed.getD (decide (x < c.yes base))⟩

private theorem tickets (c : Chain) (base : List Wheel) (a b : Nat)
    (yes : a = c.yes base) (t : Trial) :
    (List.range (a+b)).map (c.orient base t) = Balance.tickets a b t := by
  have const_map {α β : Type} (xs : List α) (f : α → β) (y : β)
      (h : ∀ x ∈ xs, f x = y) :
      xs.map f = List.replicate xs.length y := by
    rw [List.map_congr_left (f := f) (g := Function.const α y) h,List.map_const]
  cases h : t.fixed with
  | none =>
    rw [List.range_add,List.map_append,Balance.tickets,h]
    have left := const_map (List.range a) (c.orient base t) ⟨t,true⟩ (by
      intro i hi
      have := List.mem_range.mp hi
      simp [Chain.orient,h,← yes,this])
    have right := const_map ((List.range b).map (fun i => a+i)) (c.orient base t) ⟨t,false⟩ (by
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      simp [Chain.orient,h,← yes])
    rw [left,right,List.length_range,List.length_map,List.length_range]
  | some d =>
    have step := const_map (List.range (a+b)) (c.orient base t) ⟨t,d⟩
      (by intros; simp [Chain.orient,h])
    rw [step,List.length_range,Balance.tickets,h]

private theorem biased_once (c : Chain) (base : List Wheel)
    (free : (draw base).length ≤ c.width base) :
    total (draw base) (fun v =>
      total (List.range (c.width base)) (fun x => Balance.sign (c.orient base (c.plan v) x).last)) = 0 := by
  have enough : (c.trials base).length ≤ 2*Balance.free (c.trials base) := by
    unfold Chain.trials
    rw [List.length_map]
    exact free
  obtain ⟨a,b,count,diff,zero⟩ := Balance.local_coin (c.trials base) enough
  have yes : a = c.yes base := by dsimp only [Chain.yes]; omega
  have eq (t : Trial) : total (List.range (c.width base))
      (fun x => Balance.sign (c.orient base t x).last) =
      Balance.terminal (Balance.tickets a b t) := by
    rw [← tickets c base a b yes t, Balance.terminal,List.map_map,count]
    rfl
  simp only [eq]
  have swap (ts : List Trial) : Balance.terminal (ts.flatMap (Balance.tickets a b)) =
      total ts (fun t => Balance.terminal (Balance.tickets a b t)) := by
    induction ts with
    | nil => rfl
    | cons t ts ih => rw [List.flatMap_cons,Balance.terminal_append,total_cons,ih]
  rw [swap,Chain.trials,total,List.map_map] at zero
  exact zero

/-- Coin indices are reserved separately from the input experiment. -/
def correcting (base : List Wheel) (cs : List Chain) : List Wheel :=
  cs.map (fun c => (c.coin,c.width base))

private theorem lookup (c : Chain) (cs : List Chain) (base : List Wheel)
    (m : c ∈ cs) (nd : (cs.map Chain.coin).Nodup) :
    (correcting base cs).lookup c.coin = some (c.width base) := by
  induction cs with
  | nil => contradiction
  | cons a cs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp m with rfl | m
    · simp [correcting]
    · have h : c.coin ≠ a.coin := fun e => nd.1 (List.mem_map.mpr ⟨c,m,e⟩)
      rw [correcting,List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr h]
      exact ih m nd.2

private theorem absent (base : List Wheel) (i : Nat)
    (m : i ∉ base.map Prod.fst) (v : State) (hv : v ∈ draw base) : v i = 0 := by
  induction base generalizing v with
  | nil => simp [draw] at hv; rw [hv]
  | cons p base ih =>
    obtain ⟨k,d⟩ := p
    rw [List.map_cons,List.mem_cons,not_or] at m
    obtain ⟨x,_,u⟩ := List.mem_flatMap.mp hv
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp u
    exact (if_neg m.1).trans (ih m.2 y hy)

def strip (ws : List Wheel) (v : State) : State :=
  fun i => if i ∈ ws.map Prod.fst then 0 else v i

def world (base ws : List Wheel) (c : Chain) (v : State) :=
  c.orient base (c.plan (strip ws v)) (v c.coin)

def Fresh (base ws : List Wheel) : Prop :=
  ∀ i ∈ ws.map Prod.fst, i ∉ base.map Prod.fst

private theorem restore (base ws : List Wheel) (fresh : Fresh base ws) (t v : State)
    (hv : v ∈ draw base) :
    strip ws (overlay ws t v) = v := by
  funext i
  by_cases m : i ∈ ws.map Prod.fst
  · simp [strip,m,absent base i (fresh i m) v hv]
  · simp [strip,m,overlay]

/-- Every path has zero unconditional expected terminal contribution
on one and the same product. No independence of the plans is required. -/
theorem unbiased (base : List Wheel) (cs : List Chain) (c : Chain)
    (m : c ∈ cs) (nd : (cs.map Chain.coin).Nodup)
    (fresh : Fresh base (correcting base cs))
    (pos : 0 < (draw base).length) (free : (draw base).length ≤ c.width base) :
    let ws := correcting base cs
    Balance.terminal ((draw (ws ++ base)).map (world base ws c)) = 0 := by
  intro ws
  have yes : c.coin ∈ ws.map Prod.fst := List.mem_map.mpr ⟨_,List.mem_map_of_mem m,rfl⟩
  have proj (v t : State) (hv : v ∈ draw base) :
      world base ws c (overlay ws t v) = c.orient base (c.plan v) (t c.coin) := by
    unfold world
    rw [restore base ws fresh t v hv]
    simp [overlay,yes]
  rw [Balance.terminal,List.map_map]
  change total (draw (ws ++ base)) (fun v => Balance.sign (world base ws c v).last) = 0
  rw [draw_append]
  apply Int.eq_of_mul_eq_mul_left (show (c.width base : Int) ≠ 0 by omega)
  rw [← total_scale,Int.mul_zero]
  have rewriteOne (v : State) (hv : v ∈ draw base) :
      (c.width base : Int) * total (draw ws)
        (fun t => Balance.sign (world base ws c (overlay ws t v)).last) =
      (draw ws).length * total (List.range (c.width base))
        (fun x => Balance.sign (c.orient base (c.plan v) x).last) := by
    have e (t : State) := proj v t hv
    simp only [e]
    exact one_coin ws c.coin (c.width base)
      (fun x => Balance.sign (c.orient base (c.plan v) x).last) (lookup c cs base m nd)
  refine Eq.trans (congrArg List.sum (List.map_congr_left rewriteOne)) ?_
  change total (draw base) (fun v => (draw ws).length * total (List.range (c.width base))
    (fun x => Balance.sign (c.orient base (c.plan v) x).last)) = 0
  rw [total_scale,biased_once c base free,Int.mul_zero]

/-- Reference list in one physical trial before erasing incidences.
The roles in all interior and boundary rows are those of Balance.trace. -/
def roles (base ws : List Wheel) (cs : List Chain) (v : State) : List Slot :=
  cs.flatMap (fun c => Balance.trace c.a c.b (world base ws c v))

private theorem sum_append (vs : List State) (s : Side) (e : Bool) (w : Nat)
    (f g : State → List Slot) :
    Balance.cell s e w (vs.flatMap (fun v => f v ++ g v)) =
    Balance.cell s e w (vs.flatMap f) + Balance.cell s e w (vs.flatMap g) := by
  induction vs with
  | nil => simp [Balance.cell]
  | cons v vs ih =>
    rw [List.flatMap_cons,Balance.cell_append,Balance.cell_append,ih,
      List.flatMap_cons,List.flatMap_cons,Balance.cell_append,Balance.cell_append]
    omega

private theorem sums (base ws : List Wheel) (cs : List Chain) (e : Bool) (w : Nat)
    (zero : ∀ c ∈ cs, Balance.terminal ((draw (ws ++ base)).map (world base ws c)) = 0) :
    let vs := draw (ws ++ base)
    let all := vs.flatMap (roles base ws cs)
    Balance.cell .P e w all = 0 ∧ Balance.cell .Q e w all =
      (if e then 0 else (vs.length : Int) *
          ((cs.flatMap Chain.ends).map (Balance.charge w)).sum) := by
  intro vs all
  unfold all
  induction cs with
  | nil =>
    have empty : roles base ws [] = fun _ => [] := rfl
    have nobody (xs : List State) : xs.flatMap (fun _ => ([] : List Slot)) = [] := by
      induction xs <;> simp_all
    simp [empty,nobody,Balance.cell]
  | cons c cs ih =>
    have head := Balance.summed_path c.a c.b (vs.map (world base ws c)) e w
    have z : Balance.terminal (vs.map (world base ws c)) = 0 := zero c (.head _)
    rw [z,List.length_map,List.flatMap_map] at head
    have tail := ih (fun q hq => zero q (.tail _ hq))
    have step : roles base ws (c::cs) =
        fun v => Balance.trace c.a c.b (world base ws c v) ++ roles base ws cs v :=
      funext (fun _ => List.flatMap_cons)
    rw [step,sum_append,sum_append,head.1,head.2,tail.1,tail.2]
    cases e <;> simp [Balance.residual,Chain.ends,Int.mul_add] <;> omega

/-- Each incomplete target role is charged once over all windows.
Complete pairs cancel in their target window. -/
theorem ideal (base ws : List Wheel) (cs : List Chain) (rows missing : List Port)
    (paired : (cs.flatMap Chain.ends).Perm
      ((rows.flatMap (fun x => [x,x.flip])) ++ missing))
    (zero : ∀ c ∈ cs, Balance.terminal ((draw (ws ++ base)).map (world base ws c)) = 0)
    (keys : List Key) (nd : keys.Nodup) :
    let vs := draw (ws ++ base)
    let all := vs.flatMap (roles base ws cs)
    Balance.discrepancy .P keys all = 0 ∧
      Balance.discrepancy .Q keys all ≤ vs.length * missing.length := by
  intro vs all
  have ghost := Balance.discrepancy_bound .Q keys (missing.map Balance.ghost) nd
  rw [List.length_map] at ghost
  refine And.imp_right (fun k => Nat.le_trans k (Nat.mul_le_mul_left vs.length ghost)) ?_
  clear nd ghost
  induction keys with
  | nil => simp [Balance.discrepancy]
  | cons k ks ih =>
    have ⟨p,q⟩ := sums base ws cs k.1 k.2 zero
    rw [Balance.charges_perm _ paired,List.map_append,List.sum_append,Balance.paired_zero,
      Int.zero_add] at q
    have qabs : (Balance.cell .Q k.1 k.2 all).natAbs =
        vs.length * (Balance.cell .Q k.1 k.2 (missing.map Balance.ghost)).natAbs := by
      unfold all vs
      rw [q,Balance.ghost_sum]
      cases k.1 <;> simp [Int.natAbs_mul]
    have pzero : Balance.cell .P k.1 k.2 all = 0 := p
    unfold Balance.discrepancy at ih ⊢
    simp only [List.map_cons,List.sum_cons,pzero,qabs,Int.natAbs_zero,Nat.zero_add,Nat.mul_add]
    omega

private theorem perturb (s : Side) (keys : List Key) (ideal actual gone extra : List Slot)
    (nd : keys.Nodup) (p : (ideal ++ extra).Perm (actual ++ gone)) :
    Balance.discrepancy s keys actual ≤
      Balance.discrepancy s keys ideal + extra.length + gone.length := by
  refine Nat.le_trans (Balance.erase_bound s keys nd p) (Nat.add_le_add_right ?_ _)
  have size := Balance.discrepancy_bound s keys extra nd
  refine Nat.le_trans ?_ (Nat.add_le_add_left size _)
  clear size nd
  induction keys with
  | nil => simp [Balance.discrepancy]
  | cons k ks ih =>
    unfold Balance.discrepancy at ih ⊢
    simp only [List.map_cons,List.sum_cons,Balance.cell_append] at ih ⊢
    omega

/-- A difference between two lists of incidences consists of at most
L erasures and insertions, ignoring permutation. -/
def Edits (a b : List Slot) (L : Nat) :=
  ∃ gone extra : List Slot, (a ++ extra).Perm (b ++ gone) ∧ extra.length + gone.length ≤ L

private theorem combine (vs : List State) (f g : State → List Slot) (L : Nat)
    (ok : ∀ v ∈ vs, Edits (f v) (g v) L) :
    Edits (vs.flatMap f) (vs.flatMap g) (vs.length * L) := by
  induction vs with
  | nil => exact ⟨[],[],.nil,by simp⟩
  | cons v vs ih =>
    obtain ⟨z,x,p,le⟩ := ok v (.head _)
    obtain ⟨zs,xs,q,less⟩ := ih (fun w h => ok w (.tail _ h))
    rw [List.flatMap_cons,List.flatMap_cons]
    refine ⟨z++zs,x++xs,?_,?_⟩
    · have move (a b c d : List Slot) :
          ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
        rw [List.append_assoc,List.append_assoc,← List.append_assoc b,
          ← List.append_assoc c]
        exact ((List.perm_append_comm).append_right d).append_left a
      exact (move _ _ _ _).trans ((p.append q).trans (move _ _ _ _))
    · rw [List.length_append,List.length_append,List.length_cons,Nat.succ_mul]
      omega

/-- Transfer the ideal estimate to the actual roles attached to ends,
including a uniform allowance for missing ends and exceptional chains. -/
theorem actual (base ws : List Wheel) (cs : List Chain) (rows missing : List Port)
    (paired : (cs.flatMap Chain.ends).Perm
      ((rows.flatMap (fun x => [x,x.flip])) ++ missing))
    (zero : ∀ c ∈ cs, Balance.terminal ((draw (ws ++ base)).map (world base ws c)) = 0)
    (keys : List Key) (nd : keys.Nodup) (es : List End) (L : Nat)
    (matchSlots : ∀ v ∈ draw (ws ++ base),
      Edits (roles base ws cs v) ((incidence es v).map Timed.slot) L) :
    let all := (events (ws ++ base) es).map Timed.slot
    Balance.discrepancy .P keys all + Balance.discrepancy .Q keys all ≤
      (draw (ws ++ base)).length * (missing.length + 2*L) := by
  intro all
  have ⟨p,q⟩ := ideal base ws cs rows missing paired zero keys nd
  obtain ⟨z,x,perm,le⟩ := combine _ (roles base ws cs)
    (fun v => (incidence es v).map Timed.slot) L matchSlots
  have l := perturb .P keys _ _ _ _ nd perm
  have r := perturb .Q keys _ _ _ _ nd perm
  unfold all events
  rw [List.map_flatMap,Nat.mul_add,Nat.mul_left_comm _ 2]
  omega

variable {n h : Nat}

def Forced (p : Pool n h) (extra : List Wheel) (cs : List Chain) : Prop :=
  ∀ c ∈ cs, ∀ v ∈ draw (extra ++ axes p), (c.plan v).fixed.isNone = false →
    c.arrow ∈ Trimming.keep h (List.range p.N) p.graph (sample p v)

def Separate (p : Pool n h) (extra : List Wheel) :=
  ∀ i ∈ extra.map Prod.fst, p.N + p.pieces.length ≤ i

theorem admissible (p : Pool n h) (hp : 0 < h) (extra : List Wheel)
    (fresh : Separate p extra) (distinct : p.pieces.flatten.Nodup) (cs : List Chain)
    (forced : Forced p extra cs) :
    ∀ c ∈ cs, (draw (extra ++ axes p)).length ≤ c.width (extra ++ axes p) := by
  intro c hc
  have t := free_terminal p hp extra fresh distinct c.arrow c.plan (forced c hc)
  dsimp only at t
  rw [List.length_map] at t
  exact t

theorem positive (base : List Wheel) (cs : List Chain)
    (pos : 0 < (draw base).length)
    (free : ∀ c ∈ cs, (draw base).length ≤ c.width base) :
    0 < (draw (correcting base cs)).length := by
  apply draw_positive
  intro w hw
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
  exact Nat.lt_of_lt_of_le pos (free c hc)

/-- The hypothesis named window in Clocks.clocks, for the explicit
common experiment with separate per-chain direction coins. A terminal
forced only by a kept arrow needs no additional bias estimate. -/
theorem window (p : Pool n h) (hp : 0 < h) (extra : List Wheel)
    (sep : Separate p extra) (distinct : p.pieces.flatten.Nodup) (cs : List Chain)
    (forced : Forced p extra cs)
    (pos : 0 < (draw (extra ++ axes p)).length)
    (nd : (cs.map Chain.coin).Nodup)
    (fresh : Fresh (extra ++ axes p) (correcting (extra ++ axes p) cs))
    (rows missing : List Port)
    (paired : (cs.flatMap Chain.ends).Perm
      ((rows.flatMap (fun x => [x,x.flip])) ++ missing))
    (keys : List Key) (unique : keys.Nodup) (es : List End) (L W : Nat)
    (limits : missing.length + 2*L ≤ W * (n/h))
    (matchSlots : let base := extra ++ axes p
      let ws := correcting base cs
      ∀ v ∈ draw (ws ++ base), Edits (roles base ws cs v) ((incidence es v).map Timed.slot) L) :
    let more := correcting (extra ++ axes p) cs ++ extra
    let all := (events (more ++ axes p) es).map Timed.slot
    Balance.discrepancy .P keys all + Balance.discrepancy .Q keys all ≤
      (draw (more ++ axes p)).length * (W * (n/h)) := by
  intro more all
  have free := admissible p hp extra sep distinct cs forced
  unfold all more
  rw [List.append_assoc]
  refine Nat.le_trans (actual _ _ cs rows missing paired ?_ keys unique es L matchSlots)
    (Nat.mul_le_mul_left _ limits)
  intro c hc
  exact unbiased _ cs c hc nd fresh pos (free c hc)

/-! ### Realizing the corrected roles by clock entries -/

structure Timing where
  input : Nat
  target : Nat
  shift : Nat

def Timing.visit (t : Timing) (s : Slot) : Visit :=
  ⟨⟨s,t.shift⟩,t.input,t.target⟩

/-- A fixed number of potential entries for one chain. Clock choices
can depend on every local parity and marking choice and on the
corrected direction. No additional coordinates need to be exposed. -/
structure Wiring (c : Chain) where
  capacity : Nat
  scope : List Nat
  starts : Nat → List Nat
  timing : Nat → State → Bool → Timing
  localPlan : ∀ v w, (∀ i ∈ scope, v i = w i) → c.plan v = c.plan w
  localTiming : ∀ j v w d, (∀ i ∈ scope, v i = w i) → timing j v d = timing j w d
  relevant : ∀ j v d, (timing j v d).input ∈ starts j ∧ (timing j v d).target ∈ starts j

variable {c : Chain}

def Wiring.visitAt (u : Wiring c) (base ws : List Wheel) (j : Nat) (v : State) : Option Visit :=
  let x := world base ws c v
  (Balance.trace c.a c.b x)[j]?.map (u.timing j (strip ws v) x.last).visit

def Wiring.entry (u : Wiring c) (base ws : List Wheel) (j : Nat) : End where
  earlier := c.coin :: u.scope
  starts := u.starts j
  role := u.visitAt base ws j
  localRole := by
    intro v w eq
    have same : ∀ i ∈ u.scope, strip ws v i = strip ws w i := by
      intro i m
      simp only [strip,eq i (.tail _ m)]
    have h : world base ws c v = world base ws c w := by
      unfold world
      rw [u.localPlan (strip ws v) (strip ws w) same,eq c.coin (.head _)]
    unfold Wiring.visitAt
    simp only [h,u.localTiming j _ _ _ same]
  relevant := by
    intro v r hr
    unfold Wiring.visitAt at hr
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hr
    exact u.relevant _ _ _

def Wiring.entries (u : Wiring c) (base ws : List Wheel) :=
  (List.range u.capacity).map (u.entry base ws)

/-- Empty entries contribute no slot. The usable entries reproduce the
actual prefix of the corrected trace, including any early pair. -/
theorem Wiring.realize (u : Wiring c) (base ws : List Wheel) (v : State) :
    (incidence (u.entries base ws) v).map Timed.slot =
      (Balance.trace c.a c.b (world base ws c v)).take u.capacity := by
  let xs := Balance.trace c.a c.b (world base ws c v)
  have f : (fun j => (((u.entry base ws j).role v).map Visit.timed).map Timed.slot) =
      fun j => xs[j]? := by
    funext j
    change (((xs[j]?.map _).map Visit.timed).map Timed.slot) = xs[j]?
    cases xs[j]? <;> rfl
  unfold entries incidence
  rw [List.filterMap_map,List.map_filterMap]
  change (List.range u.capacity).filterMap
    (fun j => (((u.entry base ws j).role v).map Visit.timed).map Timed.slot) = xs.take u.capacity
  rw [f]
  generalize u.capacity = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.filterMap_append,ih,List.take_add_one,List.filterMap_cons]
    cases xs[k]? <;> rfl

structure Cable where
  path : Chain
  wire : Wiring path
  maxInner : Nat
  hasEarly : Bool

def Cable.capacity (z : Cable) := z.wire.capacity

def Cable.overrun (z : Cable) :=
  2*z.maxInner + 2 + (if z.hasEarly then 2 else 0) - z.capacity

def Cable.fits (z : Cable) (base : List Wheel) :=
  ∀ v ∈ draw base, (z.path.plan v).inner.length ≤ z.maxInner ∧
    ((z.path.plan v).early.isSome → z.hasEarly)

def install (zs : List Cable) (base ws : List Wheel) :=
  zs.flatMap (fun z => z.wire.entries base ws)

theorem installed_count (zs : List Cable) (base ws : List Wheel) :
    (install zs base ws).length = (zs.map Cable.capacity).sum := by
  simp [install,List.length_flatMap,Wiring.entries]
  rfl

private theorem strip_pre (base ws : List Wheel) (fresh : Fresh base ws) (v : State)
    (m : v ∈ draw (ws ++ base)) : strip ws v ∈ draw base := by
  have aux (w : List Wheel) (sub : ∀ i ∈ w.map Prod.fst, i ∈ ws.map Prod.fst) (x : State)
      (hx : x ∈ draw (w ++ base)) : strip ws x ∈ draw base := by
    induction w generalizing x with
    | nil =>
      have eq : strip ws x = x := by
        funext i
        by_cases mi : i ∈ ws.map Prod.fst
        · simp [strip,mi,absent base i (fresh i mi) x hx]
        · simp [strip,mi]
      rw [eq]
      exact hx
    | cons pair w ih =>
      obtain ⟨i,d⟩ := pair
      obtain ⟨y,_,u⟩ := List.mem_flatMap.mp hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp u
      have mi : i ∈ ws.map Prod.fst := sub _ (.head _)
      have eq : strip ws (put z i y) = strip ws z := by
        funext j
        by_cases e : j = i
        · simp [strip,e,mi]
        · simp [put,strip,e]
      rw [eq]
      exact ih (fun j h => sub j (.tail _ h)) z hz
  exact aux ws (fun _ x => x) v m

private theorem trace_length (a b : Port) (x : World) :
    (Balance.trace a b x).length = 2*x.trial.inner.length + 2 +
      (if x.trial.early.isSome then 2 else 0) := by
  have len (ys : List (Bool × Bool)) :
      (Balance.late a b x.last ys).length = 2*ys.length + 2 := by
    induction ys generalizing a with
    | nil => rfl
    | cons y ys ih =>
      obtain ⟨r,s⟩ := y
      simp only [Balance.late,List.length_cons,ih]
      omega
  unfold Balance.trace
  cases x.trial.early <;> simp [len]

/-- Every possible missing entry is charged to the excess of the
maximum chain size over the allocated capacity. This is zero when
all chains fit. The clock labels and shifts do not change the estimate. -/
theorem installed_edits (zs : List Cable) (base ws : List Wheel)
    (fresh : Fresh base ws) (fits : ∀ z ∈ zs, z.fits base)
    (v : State) (m : v ∈ draw (ws ++ base)) :
    Edits (roles base ws (zs.map Cable.path) v)
      ((incidence (install zs base ws) v).map Timed.slot) (zs.map Cable.overrun).sum := by
  induction zs with
  | nil => exact ⟨[],[],.nil,Nat.le_refl _⟩
  | cons z zs ih =>
    obtain ⟨gone,extra,p,le⟩ := ih (fun y hy => fits y (.tail _ hy))
    have ⟨l,r⟩ := fits z (.head _) _ (strip_pre base ws fresh v m)
    let xs := Balance.trace z.path.a z.path.b (world base ws z.path v)
    have cap : (xs.drop z.capacity).length ≤ z.overrun := by
      unfold xs Cable.overrun
      rw [List.length_drop,trace_length]
      simp only [world,Chain.orient]
      split <;> split <;> first | omega | exact False.elim (by solve_by_elim)
    have splitInc :
        incidence (install (z :: zs) base ws) v =
          incidence (z.wire.entries base ws) v ++ incidence (install zs base ws) v :=
      List.filterMap_append
    rw [splitInc,List.map_append,Wiring.realize,List.map_cons,List.map_cons,List.sum_cons]
    refine ⟨xs.drop z.capacity ++ gone,extra,?_,?_⟩
    · change ((xs ++ roles base ws (zs.map Cable.path) v) ++ extra).Perm
        ((xs.take z.capacity ++ _) ++ (xs.drop z.capacity ++ gone))
      rw [List.append_assoc,List.append_assoc _ _ (xs.drop _ ++ gone)]
      have decomp : xs = xs.take z.capacity ++ xs.drop z.capacity :=
        List.take_append_drop _ _ |>.symm
      conv => lhs; lhs; rw [decomp]
      rw [List.append_assoc]
      apply List.Perm.append_left
      refine (p.append_left _).trans ?_
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _
    · rw [List.length_append]
      omega

/-- The window estimate for the actual installed entries. There is no
per-sample matching or discrepancy assumption: the only loss terms are
unpaired ports and insufficient capacity. -/
theorem installed_window (p : Pool n h) (hp : 0 < h) (extra : List Wheel)
    (sep : Separate p extra) (distinct : p.pieces.flatten.Nodup) (zs : List Cable)
    (forced : Forced p extra (zs.map Cable.path))
    (pos : 0 < (draw (extra ++ axes p)).length)
    (nd : ((zs.map Cable.path).map Chain.coin).Nodup)
    (fresh : Fresh (extra ++ axes p) (correcting (extra ++ axes p) (zs.map Cable.path)))
    (rows missing : List Port)
    (paired : ((zs.map Cable.path).flatMap Chain.ends).Perm
      ((rows.flatMap (fun x => [x,x.flip])) ++ missing))
    (keys : List Key) (unique : keys.Nodup) (W : Nat)
    (limits : missing.length + 2*(zs.map Cable.overrun).sum ≤ W * (n/h))
    (fits : ∀ z ∈ zs, z.fits (extra ++ axes p)) :
    let base := extra ++ axes p
    let ws := correcting base (zs.map Cable.path)
    let more := ws ++ extra
    let all := (events (more ++ axes p) (install zs base ws)).map Timed.slot
    Balance.discrepancy .P keys all + Balance.discrepancy .Q keys all ≤
      (draw (more ++ axes p)).length * (W * (n/h)) :=
  window p hp extra sep distinct _ forced pos nd fresh rows missing paired keys unique
    _ _ W limits (installed_edits zs _ _ fresh fits)

/-- Inventory of all random coordinates touched by a single chain. -/
def Cable.inventory (z : Cable) :=
  (z.path.coin :: z.wire.scope) ++ ((List.range z.capacity).flatMap z.wire.starts)

private theorem subset (z : Cable) (base ws : List Wheel) (e : End)
    (m : e ∈ z.wire.entries base ws) :
    ∀ i ∈ e.scope, i ∈ z.inventory := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
  intro i hi
  rcases List.mem_append.mp hi with a | b
  · exact List.mem_append_left _ a
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,hj,b⟩)

/-- An inventory used by at most D chains of capacity at most C gives
the R = C*D dependency input in Clocks.clocks. -/
theorem installed_load (zs : List Cable) (base ws : List Wheel) (C D : Nat)
    (size : ∀ z ∈ zs, z.capacity ≤ C)
    (load : ∀ i, zs.countP (fun z => decide (i ∈ z.inventory)) ≤ D) (i : Nat) :
    (install zs base ws).countP (fun e => decide (i ∈ e.scope)) ≤ C*D := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left C (load i))
  clear load
  induction zs with
  | nil => simp [install]
  | cons z zs ih =>
    have tail := ih (fun y hy => size y (.tail _ hy))
    have step : install (z::zs) base ws = z.wire.entries base ws ++ install zs base ws :=
      List.flatMap_cons
    rw [step,List.countP_append,List.countP_cons]
    by_cases m : i ∈ z.inventory
    · simp only [m,decide_true,if_true,Nat.mul_add,Nat.mul_one]
      have cnt : (z.wire.entries base ws).length = z.capacity := by
        simp [Wiring.entries,Cable.capacity]
      have cap := size z (.head _)
      have bound : (z.wire.entries base ws).countP (fun e => decide (i ∈ e.scope)) ≤ C :=
        Nat.le_trans List.countP_le_length (cnt ▸ cap)
      omega
    · have off : (z.wire.entries base ws).countP (fun e => decide (i ∈ e.scope)) = 0 := by
        apply List.countP_eq_zero.mpr
        exact fun e he hi => m (subset z base ws e he i (of_decide_eq_true hi))
      simpa [m,off] using tail

theorem installed_short (zs : List Cable) (base ws : List Wheel) (S : Nat)
    (small : ∀ z ∈ zs, z.inventory.length ≤ S) :
    ∀ e ∈ install zs base ws, e.scope.length ≤ S := by
  intro e m
  obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp m
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have sub : (z.wire.starts j).length ≤ ((List.range z.capacity).flatMap z.wire.starts).length := by
    obtain ⟨l,r,eq⟩ := List.append_of_mem (show j ∈ List.range z.capacity from hj)
    rw [eq,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
    omega
  apply Nat.le_trans _ (small z hz)
  unfold Cable.inventory End.scope
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add_left sub _

/-- All clock hypotheses checked on the wiring before generating
entries. The corrected direction can select either pair of clocks. -/
def Clocked (z : Cable) (ticks : List Wheel) (J K : Nat) :=
  (∀ i ∈ z.path.coin :: z.wire.scope, i ∉ ticks.map Prod.fst) ∧
  ∀ j < z.capacity, ∀ v b,
    let t := z.wire.timing j v b
    t.input ≠ t.target ∧ ticks.lookup t.input = some J ∧ ticks.lookup t.target = some J ∧
      t.shift ≤ K

theorem installed_clocks (zs : List Cable) (base ws ticks prior : List Wheel) (J K : Nat)
    (good : ∀ z ∈ zs, Clocked z ticks J K) :
    (∀ e ∈ install zs base ws, Eligible ticks prior J e) ∧
      ∀ t ∈ events prior (install zs base ws), t.shift ≤ K := by
  have visit (e : End) (m : e ∈ install zs base ws) :
      (∀ i ∈ e.earlier, i ∉ ticks.map Prod.fst) ∧
      ∀ v r, e.role v = some r → ValidVisit ticks J r ∧ r.timed.shift ≤ K := by
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp m
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    refine ⟨(good z hz).1,?_⟩
    intro v r hr
    change z.wire.visitAt base ws j v = some r at hr
    unfold Wiring.visitAt at hr
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨nq,a,b,d⟩ := (good z hz).2 j (List.mem_range.mp hj) (strip ws v)
      (world base ws z.path v).last
    exact ⟨⟨nq,a,b⟩,d⟩
  constructor
  · intro e he
    exact ⟨(visit e he).1,fun v _ r hr => ((visit e he).2 v r hr).1⟩
  · intro t ht
    obtain ⟨v,_,m⟩ := List.mem_flatMap.mp ht
    obtain ⟨e,he,r⟩ := List.mem_filterMap.mp m
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp r
    exact ((visit e he).2 v x hx).2

def prior (p : Pool n h) (extra : List Wheel) (zs : List Cable) :=
  (correcting (extra ++ axes p) (zs.map Cable.path) ++ extra) ++ axes p

/-- Direct specialization of Clocks.clocks. The correction coordinates,
the physical role lists and the incidence estimates are generated here.
The omission rows and the earlier loss budget are separate inputs. -/
def assemble (p : Pool n h) (hp : 0 < h) (extra : List Wheel)
    (sep : Separate p extra) (distinct : p.pieces.flatten.Nodup) (zs : List Cable)
    (forced : Forced p extra (zs.map Cable.path))
    (pos : 0 < (draw (extra ++ axes p)).length)
    (nd : ((zs.map Cable.path).map Chain.coin).Nodup)
    (fresh : Fresh (extra ++ axes p) (correcting (extra ++ axes p) (zs.map Cable.path)))
    (rows missing : List Port)
    (paired : ((zs.map Cable.path).flatMap Chain.ends).Perm
      ((rows.flatMap (fun x => [x,x.flip])) ++ missing))
    (keys : List Key) (unique : keys.Nodup) (W : Nat)
    (limits : missing.length + 2*(zs.map Cable.overrun).sum ≤ W * (n/h))
    (fits : ∀ z ∈ zs, z.fits (extra ++ axes p))
    (hn : h ≤ n) (ticks : List Wheel) (J K S C D : Nat) (jp : 0 < J) (room : h*K ≤ J)
    (count : (zs.map Cable.capacity).sum ≤ 2*n)
    (small : ∀ z ∈ zs, z.inventory.length ≤ S)
    (size : ∀ z ∈ zs, z.capacity ≤ C)
    (load : ∀ i, zs.countP (fun z => decide (i ∈ z.inventory)) ≤ D)
    (good : ∀ z ∈ zs, Clocked z ticks J K)
    (loss more : State → Nat) (grid : State → List Window)
    (valid : ∀ v ∈ draw (prior p extra zs), ∀ w ∈ grid v, w.valid ticks h J)
    (mass : ∀ v ∈ draw (prior p extra zs), weight (grid v) ≤ 2*n)
    (paid : ∀ v ∈ draw (prior p extra zs), ∀ t ∈ draw ticks,
      loss (overlay ticks t v) ≤ omitted (grid v) t)
    (earlier : let all := ticks ++ prior p extra zs
      total (draw all) (fun v => (more v : Int)) ≤
        (draw all).length * ((W * (n/h) : Nat) : Int)) :
    let ws := correcting (extra ++ axes p) (zs.map Cable.path)
    Assembly.Clocks p (draw (ticks ++ (ws ++ extra))).length
      (16+W) (S*(C*D)) (board J K keys).length := by
  intro ws
  let base := extra ++ axes p
  have ok := installed_clocks zs base ws ticks (prior p extra zs) J K good
  exact Clocks.clocks p hp hn ticks (ws ++ extra) J K W S (C*D) jp room keys unique
    (install zs base ws) (by rw [installed_count]; exact count) loss more grid
    (installed_short zs base ws S small) (installed_load zs base ws C D size load)
    ok.1 ok.2
    (installed_window p hp extra sep distinct zs forced pos nd fresh rows missing paired
      keys unique W limits fits) valid mass paid earlier

end BurntLimit.Windows
