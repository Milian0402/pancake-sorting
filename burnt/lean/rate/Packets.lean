import rate.Protected
import rate.Restart
import InitialOrders

/-!
Large groups can start afresh in the same execution. The graph supplies
local accounting for its random deletions, exposures for the orders at
restart boundaries, and a presentation and update at each candidate
layer. Aggregate costs and the existence of an execution follow here.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Boxes Completions Runs
open scoped Classical

variable {n h k r b L m t c d z : Nat} {P Q : Layer} {p : Point}

open Clocks

namespace Sampling

abbrev Test := State → Bool

def flag {α : Type} (f : α → Bool) (x : α) : Int := if f x then 1 else 0

private theorem to_count {α : Type} (xs : List α) (f : α → Bool) :
    total xs (flag f) = (xs.countP f : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons,ih,List.countP_cons]
    cases e : f x <;> simp [flag,e,Int.add_comm]

variable {ws : List Wheel} {A H : Test} {i j T u : Nat} {read : List Nat}

def Uses (A : Test) (read : List Nat) := Reads read (flag A)

theorem fresh (seen : Uses A read) (free : i ∉ read) (coin : ws.lookup i = some T)
    (lt : u < T) :
    T*(draw ws).countP (fun v => A v && v i == u) = (draw ws).countP A := by
  let f := fun v : State => v i == u
  have one : (List.range T).count u = 1 := by
    have := List.count_pos_iff.mpr (List.mem_range.mpr lt)
    have := List.nodup_iff_count.mp (List.nodup_range (n:=T)) u
    omega
  have law : (T : Int) * total (draw ws) (flag f) = (draw ws).length := by
    have z := one_coin ws i T (flag (fun x => x == u)) coin
    rw [to_count (List.range T),← List.count_eq_countP,one] at z
    simpa using z
  have own : Reads [i] (flag f) := by
    intro v w same
    simp [flag,f,same i (.head _)]
  have split := independent ws own seen (by simpa using free)
  have both : (fun v => flag f v * flag A v) = flag (fun v => A v && v i == u) := by
    funext v
    cases hv : A v <;> cases he : (v i == u) <;> simp [flag,f,hv,he]
  unfold cov at split
  rw [both] at split
  by_cases zero : (draw ws).length = 0
  · simp [List.length_eq_zero_iff.mp zero]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,← to_count,← to_count]
  apply Int.eq_of_mul_eq_mul_left (show ((draw ws).length : Int) ≠ 0 by omega)
  rw [Int.mul_left_comm,Int.sub_eq_zero.mp split,← Int.mul_assoc,law]

private theorem split_event (xs : List State) (A B : Test) :
    xs.countP A =
      xs.countP (fun v => A v && B v) + xs.countP (fun v => A v && !B v) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    cases A v <;> cases B v <;> simp <;> omega

def pass (A : Test) (i : Nat) : Test := fun v => A v && !(v i == 0)

def next (A : Test) (i j u : Nat) : Test := fun v => pass A i v && !(v j == u)

/-- A split may reveal the starting row's number, or earlier information
along the path. On a new entry both coordinates must be fresh. -/
inductive Search (ws : List Wheel) (h T : Nat) (H : Test) : Test → Prop
  | miss {A : Test} (stop : ∀ v ∈ draw ws, A v = true → H v = false) : Search ws h T H A
  | split {A : Test} (B : Test)
      (left : Search ws h T H (fun v => A v && B v))
      (right : Search ws h T H (fun v => A v && !B v)) : Search ws h T H A
  | enter {A : Test} {read : List Nat} (i j u : Nat)
      (known : Uses A read) (unused : i ∉ read) (new : j ∉ i::read)
      (mark : ws.lookup i = some h) (number : ws.lookup j = some T)
      (tag : u < T) (clear : ∀ v ∈ draw ws, A v = true → H v = true → v i ≠ 0)
      (rest : Search ws h T H (next A i j u)) : Search ws h T H A

private theorem extra (seen : Uses A read) (i : Nat) (f : Nat → Bool) :
    Uses (fun v => A v && f (v i)) (i::read) := by
  intro v w same
  have cmp := seen v w (fun x mx => same x (.tail _ mx))
  have eq : A v = A w := by
    unfold flag at cmp
    split at cmp <;> split at cmp <;> simp_all
  simp [flag,eq,same i (.head _)]

private theorem sizes (seen : Uses A read) (unused : i ∉ read) (new : j ∉ i::read)
    (mark : ws.lookup i = some h) (number : ws.lookup j = some T) (hp : 0 < h) (tag : u < T) :
    ∃ m : Nat, (draw ws).countP A = h*T*m ∧
      (draw ws).countP (fun v => pass A i v && v j == u) = (h-1)*m ∧
      (draw ws).countP (next A i j u) = (h-1)*(T-1)*m := by
  let blocked : Test := fun v => A v && v i == 0
  let m := (draw ws).countP (fun v => blocked v && v j == u)
  have both : T*m = (draw ws).countP blocked :=
    fresh (extra seen i (fun x => x == 0)) new number tag
  have first : h*(draw ws).countP blocked = (draw ws).countP A :=
    fresh seen unused mark hp
  have total : (draw ws).countP A = h*T*m := by rw [Nat.mul_assoc,both,first]
  have hits := fresh (extra seen i (fun x => !(x == 0))) new number tag
  have p : (draw ws).countP (pass A i) = (h-1)*(T*m) := by
    have e : (draw ws).countP A = (draw ws).countP blocked + (draw ws).countP (pass A i) :=
      split_event _ A (fun v => v i == 0)
    rw [Nat.sub_mul,Nat.one_mul,both,first]
    omega
  have c : (draw ws).countP (fun v => pass A i v && v j == u) = (h-1)*m := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < T)
    rw [Nat.mul_left_comm T (h-1),← p]
    exact hits
  refine ⟨m,total,c,?_⟩
  have split : (draw ws).countP (pass A i) =
      (draw ws).countP (fun v => pass A i v && v j == u) +
        (draw ws).countP (next A i j u) := split_event _ _ (fun v => v j == u)
  rw [p,c] at split
  rw [Nat.mul_assoc,Nat.sub_mul T,Nat.one_mul,Nat.mul_sub]
  omega

private theorem split_hits (H A B : Test) (xs : List State) :
    xs.countP (fun v => A v && H v) =
      xs.countP (fun v => A v && B v && H v) + xs.countP (fun v => A v && !B v && H v) := by
  rw [split_event xs (fun v => A v && H v) B]
  simp only [Bool.and_right_comm]

theorem Search.walk (hp : 0 < h) (tp : 0 < T) (e : Search ws h T H A) :
    Restart.Walk (h-1) (T-1) ((draw ws).countP A) ((draw ws).countP (fun v => A v && H v)) := by
  induction e with
  | @miss A stop =>
    rw [List.countP_eq_zero.mpr (show ∀ v ∈ draw ws, ¬ (A v && H v) = true by
      intro v mv z
      obtain ⟨ha,yes⟩ := Bool.and_eq_true_iff.mp z
      rw [stop _ mv ha] at yes
      contradiction)]
    exact .stop _
  | @split A B _ _ left right =>
    rw [split_hits H A B,split_event _ A B]
    exact .mix left right
  | @enter A read i j u known unused new mark number tag clear _ rest =>
    obtain ⟨m,size,first,last⟩ := sizes known unused new mark number hp tag
    rw [last] at rest
    have eq : (draw ws).countP (fun v => A v && H v) =
        (draw ws).countP (fun v => pass A i v && H v) := by
      apply List.countP_congr
      intro v mv
      simp only [pass,Bool.and_eq_true_iff]
      exact ⟨fun ⟨ha,hv⟩ => ⟨⟨ha,by simp [clear _ mv ha hv]⟩,hv⟩,
        fun ⟨⟨ha,_⟩,hv⟩ => ⟨ha,hv⟩⟩
    rw [size,eq,split_hits H (pass A i) (fun v => v j == u)]
    have hit := List.countP_mono_left (l := draw ws)
      (p := fun v => (pass A i v && v j == u) && H v)
      (q := fun v => pass A i v && v j == u)
      (by intro v _ e; exact (Bool.and_eq_true_iff.mp e).1)
    have w := Restart.Walk.fresh rest (Nat.le_trans hit (Nat.le_of_eq first))
    rwa [Nat.sub_add_cancel hp,Nat.sub_add_cancel tp] at w

def weight (xs : List State) (tests : List Test) :=
  tests.map (fun t => xs.countP t)

def counts (tests : List Test) (v : State) := tests.countP (fun f => f v)

theorem swap (xs : List State) (tests : List Test) :
    (xs.map (counts tests)).sum = (weight xs tests).sum := by
  induction xs with
  | nil => simp [weight,List.map_const']
  | cons v xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction tests with
    | nil => rfl
    | cons t ts ind =>
      simp only [counts,List.countP_cons,weight,List.map_cons,List.sum_cons] at ind ⊢
      omega

def marks (ids : List Nat) := ids.map (fun i (v : State) => v i == 0)

theorem budget (ids : List Nat) (hp : 0 < h) (coins : ∀ i ∈ ids, ws.lookup i = some h) :
    h * (weight (draw ws) (marks ids)).sum = ids.length * (draw ws).length := by
  induction ids with
  | nil => simp [weight,marks]
  | cons i ids ih =>
    have known : Uses (fun _ => true) [] := fun _ _ _ => rfl
    have single := fresh known (by simp : i ∉ ([] : List Nat)) (coins _ (.head _)) hp
    simp at single
    rw [marks,List.map_cons,weight,List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.succ_mul]
    rw [single,Nat.add_comm]
    exact congrArg (· + (draw ws).length) (ih (fun _ m => coins _ (.tail _ m)))

theorem sum_cost (opened : State → Nat) (k : Nat) (xs : List State) (a b : List Test)
    (bound : ∀ v ∈ xs, opened v ≤ k + counts a v + counts b v) :
    (xs.map opened).sum ≤ k*xs.length+(weight xs a).sum+(weight xs b).sum := by
  rw [← swap,← swap]
  induction xs with
  | nil => simp
  | cons v xs ih =>
    have := bound v (.head _)
    have := ih (fun _ m => bound _ (.tail _ m))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

end Sampling

def girth (h L : Nat) := 8*(rounds h+1)*h^2*L+8*h

/-- All choices of the boundary coins and subround numbers have a
common denominator (the length of draws). Each entry of draws counts
the unfrozen good boundaries in one outcome. The cycle and short-trail
bounds are total length bounds in the provisional graphs. -/
structure Freeze (n h L k r : Nat) where
  draws : List Nat
  nonempty : 0 < draws.length
  cycles : Nat
  loops : Nat
  marked : Nat
  directions : List Nat
  cycleLengths : cycles*girth h L ≤ (rounds h+1)*n
  loopLengths : loops*(girth h L-4*h) ≤ rounds h*n
  coins : h*marked ≤ 2*r*k*draws.length
  starts : directions.length ≤ 2*r*k
  reveal : ∀ s ∈ directions, Restart.Walk (h-1) (rounds h-1) draws.length s
  cap : draws.sum ≤ (cycles+loops)*draws.length + marked + directions.sum

private theorem average {xs : List Nat} (ne : 0 < xs.length)
    (bound : xs.sum ≤ c*xs.length) : ∃ v ∈ xs, v ≤ c := by
  apply Classical.byContradiction
  intro no
  have lower (ys : List Nat) (sub : ys ⊆ xs) : (c+1)*ys.length ≤ ys.sum := by
    induction ys with
    | nil => simp
    | cons v ys ih =>
      rw [List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add (Nat.lt_of_not_ge (fun e => no ⟨_,sub (.head _),e⟩))
        (ih (fun _ x => sub (.tail _ x)))
  have cmp := lower xs (fun _ x => x)
  rw [Nat.succ_mul] at cmp
  omega

theorem Freeze.select (F : Freeze n h L k r) (hh : 4 ≤ h) (rh : r ≤ 2*h)
    (hl : 1 ≤ L) (big : n ≤ k*h^2*L) :
    ∃ c ∈ F.draws, c ≤ 10*k := by
  have hp : 0 < h := by omega
  have tp : 0 < rounds h := Nat.mul_pos hp hp
  have scale : (rounds h+1)*h^2*L ≤ girth h L-4*h := by
    unfold girth
    rw [Nat.mul_assoc 8,Nat.mul_assoc 8]
    omega
  have pos : 0 < girth h L - 4*h := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hp)) hl) scale
  have ample : (rounds h+1)*n ≤ k*(girth h L-4*h) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ big)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : (rounds h+1)*(k*h^2*L) =
      k*((rounds h+1)*h^2*L))) (Nat.mul_le_mul_left _ scale)
  have cycle := Nat.le_of_mul_le_mul_right (Nat.le_trans
    (Nat.mul_le_mul_left F.cycles (Nat.sub_le _ _)) (Nat.le_trans F.cycleLengths ample)) pos
  have loop := Nat.le_of_mul_le_mul_right (Nat.le_trans F.loopLengths
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) ample)) pos
  have start : 2*r*k ≤ 4*h*k := Nat.mul_le_mul_right _ (by omega)
  have marked : F.marked ≤ 4*(k*F.draws.length) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    exact Nat.le_trans F.coins (Nat.le_trans (Nat.mul_le_mul_right _ start)
      (Nat.le_of_eq (by ac_rfl)))
  have others : F.directions.sum ≤ 4*(k*F.draws.length) := by
    have hits := Restart.all_walks F.directions F.reveal
    rw [Nat.sub_add_cancel tp] at hits
    apply Nat.le_of_mul_le_mul_left _ tp
    calc
      _ ≤ (rounds h+(h-1))*F.directions.sum := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ ≤ _ := hits
      _ ≤ 4*h*k*(h*F.draws.length) :=
        Nat.mul_le_mul (Nat.le_trans F.starts start) (Nat.mul_le_mul_right _ (Nat.sub_le ..))
      _ = _ := by unfold rounds; ac_rfl
  apply average F.nonempty
  have each := Nat.mul_le_mul_right F.draws.length (Nat.add_le_add cycle loop)
  simp only [Nat.add_mul] at each
  have enough := F.cap
  rw [Nat.add_mul] at enough
  rw [Nat.mul_assoc 10]
  omega

/-- The deletion sample in one physical group. Each direction has
a local fresh-entry search on the common set of wheels. The costs
of marked boundaries and of cross-row separations follow by counting. -/
structure Survey (n h L k r : Nat) where
  wheels : List Wheel
  positive : ∀ w ∈ wheels, 0 < w.2
  cycles : Nat
  loops : Nat
  cycleLengths : cycles*girth h L ≤ (rounds h+1)*n
  loopLengths : loops*(girth h L-4*h) ≤ rounds h*n
  ids : List Nat
  many : ids.length ≤ 2*r*k
  coins : ∀ i ∈ ids, wheels.lookup i = some h
  directions : List Sampling.Test
  starts : directions.length ≤ 2*r*k
  explore : ∀ f ∈ directions, Sampling.Search wheels h (rounds h) f (fun _ => true)
  opened : State → Nat
  pay : ∀ v ∈ draw wheels, opened v ≤ cycles+loops +
    Sampling.counts (Sampling.marks ids) v + Sampling.counts directions v

def Survey.tally (F : Survey n h L k r) (hp : 0 < h) : Freeze n h L k r where
  draws := (draw F.wheels).map F.opened
  nonempty := by rw [List.length_map];exact draw_positive _ F.positive
  cycles := F.cycles
  loops := F.loops
  marked := (Sampling.weight (draw F.wheels) (Sampling.marks F.ids)).sum
  directions := Sampling.weight (draw F.wheels) F.directions
  cycleLengths := F.cycleLengths
  loopLengths := F.loopLengths
  coins := by
    rw [Sampling.budget F.ids hp F.coins,List.length_map]
    exact Nat.mul_le_mul_right _ F.many
  starts := by rw [Sampling.weight,List.length_map];exact F.starts
  reveal := by
    intro s ms
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp ms
    have t := (F.explore f mf).walk hp (Nat.mul_pos hp hp)
    simpa using t
  cap := by
    rw [List.length_map]
    exact Sampling.sum_cost _ _ _ _ _ F.pay

theorem Survey.select (F : Survey n h L k r) (hh : 4 ≤ h) (rh : r ≤ 2*h)
    (hl : 1 ≤ L) (big : n ≤ k*h^2*L) :
    ∃ v ∈ draw F.wheels, F.opened v ≤ 10*k := by
  obtain ⟨c,m,cap⟩ := (F.tally (by omega)).select hh rh hl big
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  exact ⟨v,mv,cap⟩

def resetLayer (p : Point) (pieces : List Word) :=
  Runs.initial pieces p.visits p.cuts p.made

theorem reset_order {pieces : List Word} (piecesOf : pieces.flatten = p.stack)
    {s : Snapshot} (ms : s ∈ (resetLayer p pieces).states) :
    Transfer p ((resetLayer p pieces).atState s) (2*pieces.length) := by
  obtain ⟨after,perm,eq⟩ := initial_state ms
  rw [resetLayer,eq]
  have len : pieces.length = after.length := by simpa using perm.length_eq
  obtain ⟨i,hi,act⟩ := reorder_blocks perm
  rw [piecesOf] at act
  obtain ⟨lost,new,sz,tax,first⟩ := bond_loss act
  refine Transfer.of_walk (u := 0) (cuts := []) (made := []) ?_ rfl (.refl _) (.refl _)
  exact ⟨i,lost,new,by simpa using act,by omega,by omega,by simpa using first⟩

theorem Sweep.exists_play (s : Sweep n k r m P Q)
    {u : Snapshot} (mu : u ∈ P.states) :
    ∃ t ∈ Q.states, Transfer (P.atState u) (Q.atState t) (m*r) := by
  obtain ⟨ys,sub,num,reach⟩ := s.expand (List.singleton_sublist.mpr mu)
  have pos : 0 < fac m := Nat.pos_of_mul_pos_left (Runs.pos_orders m)
  have nz : 0 < ys.length := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.zero_lt_one : 0 < [u].length) pos) num)
  obtain ⟨t,mt⟩ := List.exists_mem_of_ne_nil ys (List.length_pos_iff.mp nz)
  obtain ⟨v,mv,act⟩ := reach t mt
  obtain rfl := List.mem_singleton.mp mv
  exact ⟨t,sub.subset mt,act⟩

theorem DenseAt.positive (rich : DenseAt d n m) : 0 < m :=
  Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Runs.pos_orders n) rich)

/-- Expose the orders on the whole candidate layer. The refusal
bound must cover every order which fails to restore the invariant. -/
def Exposes (h L k : Nat) (P : Layer) (accept : Point → Prop) : Prop :=
  Protected P (girth h L) k accept

theorem Exposes.pick {accept : Point → Prop} {ss : List Snapshot}
    (exp : Exposes h L k P accept) (pos : 0 < k) (size : P.size ≤ n)
    (room : 16*6^(girth h L+2)*n*2^(d+1) ≤ k*k)
    (sub : ss.Sublist P.states) (dense : DenseAt (k*d) P.size ss.length) :
    ∃ s ∈ ss, accept (P.atState s) := by
  apply Classical.byContradiction
  intro no
  let bad := fun s => decide (¬ accept (P.atState s))
  have stay : ss.filter bad = ss := List.filter_eq_self.mpr fun s ms =>
    decide_eq_true (fun yes => no ⟨s,ms,yes⟩)
  have short := (sub.filter bad).length_le
  rw [stay] at short
  unfold Exposes at exp
  exact Nat.not_lt_of_ge (Nat.le_trans dense (Nat.mul_le_mul_right _ short))
    (exp.protection.exposure.rare pos size room)

/-- Small groups use just singleton displays. Large groups supply one
initial subdivision per choice of the random deletions, and register
the local changes through their subrounds. The exceptional count is
passed to the next group. -/
structure Protocol (n h L : Nat) (ok : Point → Nat → List Nat → Prop) : Prop where
  finish : ∀ p b, ok p b [] → p.visits = 0 ∧ p.cuts = [] ∧ p.made = []
  small : ∀ p b k ks, ok p b (k::ks) → k*h^2*L < n →
    ∃ r P Q s, r ≤ 2*h ∧ s ∈ P.states ∧ P.atState s = p ∧
      Sweep n k r k P Q ∧ ∀ t ∈ Q.states, ok (Q.atState t) (b+6*h*k) ks
  big : ∀ p b k ks, ok p b (k::ks) → n ≤ k*h^2*L →
    ∃ r, 0 < r ∧ r ≤ 2*h ∧
    ∃ F : Survey n h L k r, ∀ v ∈ draw F.wheels,
      ∃ (pieces : List Word) (t : Nat) (Q : Layer),
      pieces.flatten = p.stack ∧ pieces.length ≤ 1+b+F.opened v ∧ t ≤ rounds h ∧ Q.size ≤ n ∧
      Session n k h r (rack r) t k (resetLayer p pieces) Q ∧
      Exposes h L k Q (fun x => ok x k ks)

structure ScaleOK (n h L : Nat) : Prop where
  hh : 4 ≤ h
  hl : 1 ≤ L
  scale : 10000*h^3*(h.log2+1) + 10*L.log2 ≤ n.log2.log2
  room : ∀ k r, r ≤ 2*h → n ≤ k*h^2*L →
    16*6^(girth h L+2)*n*2^(overhead h r (rack r) (budgetBits h L)+1) ≤ k*k

namespace Protocol

variable {ok : Point → Nat → List Nat → Prop} {ks : List Nat}

theorem fresh (plan : Protocol n h L ok) (scale : ScaleOK n h L)
    (good : ok p b (k::ks)) (big : n ≤ k*h^2*L) :
    ∃ dest q, Transfer p dest q ∧ ok dest k ks ∧ q + 2*k ≤ 2*b + 27*k := by
  obtain ⟨r,hr,rh,F,draw⟩ := plan.big p b k ks good big
  obtain ⟨c,mc,cap⟩ := F.select scale.hh rh scale.hl big
  obtain ⟨pieces,t,Q,fitted,len,few,size,run,accept⟩ := draw c mc
  have room := Room.of_threshold scale.hh hr rh scale.hl big scale.scale
  have pos := room.k_pos
  obtain ⟨ys,q,sub,dense,trace,bill⟩ := run.complete room few
    (by simp [resetLayer,initial_count,initial_size])
  obtain ⟨s,ms,result⟩ := accept.pick pos size (scale.room k r rh big) sub dense
  obtain ⟨x,mx,path⟩ := trace _ ms
  exact ⟨_,_,(reset_order fitted mx).trans path,result,by omega⟩

end Protocol

def minors (n h L : Nat) : List Nat → Nat
  | [] => 0
  | k::ks => (if k*h^2*L < n then k else 0) + minors n h L ks

private theorem minors_sum (ks : List Nat) :
    minors n h L ks * h^2 * L ≤ ks.length * n := by
  induction ks with
  | nil => simp [minors]
  | cons k ks ih =>
    rw [minors,Nat.add_mul,Nat.add_mul,List.length_cons,Nat.succ_mul,Nat.add_comm (ks.length*n)]
    apply Nat.add_le_add _ ih
    split
    · omega
    · simp

theorem minors_cost {ks : List Nat} (few : ks.length ≤ L) (hp : 0 < h) (hl : 1 ≤ L) :
    h * minors n h L ks ≤ n/h := by
  apply (Nat.le_div_iff_mul_le hp).mpr
  apply Nat.le_of_mul_le_mul_right _ hl
  have cap := Nat.le_trans (minors_sum (n := n) (h := h) (L := L) ks)
    (Nat.mul_le_mul_right n few)
  rw [Nat.pow_two,Nat.mul_comm L n] at cap
  rw [Nat.mul_comm h,Nat.mul_assoc (minors n h L ks)]
  exact cap

theorem Protocol.run {ks : List Nat} {ok : Point → Nat → List Nat → Prop}
    (plan : Protocol n h L ok) (scale : ScaleOK n h L) (good : ok p b ks) :
    ∃ dest q, Transfer p dest q ∧ dest.visits = 0 ∧ dest.cuts = [] ∧ dest.made = [] ∧
      q ≤ 2*b + 27*ks.sum + 14*h*minors n h L ks := by
  induction ks generalizing p b with
  | nil =>
    obtain ⟨v,e,f⟩ := plan.finish p b good
    exact ⟨p,0,Transfer.stay p,v,e,f,Nat.zero_le _⟩
  | cons k ks ih =>
    rw [List.sum_cons,Nat.mul_add,minors,Nat.mul_add]
    by_cases small : k*h^2*L < n
    · rw [if_pos small]
      obtain ⟨r,P,Q,s,short,ms,rfl,play,update⟩ := plan.small p b k ks good small
      obtain ⟨t,mt,step⟩ := play.exists_play ms
      obtain ⟨dst,q,path,v,e,f,bill⟩ := ih (update t mt)
      refine ⟨dst,_,step.trans path,v,e,f,?_⟩
      have := Nat.mul_le_mul_left k short
      rw [Nat.mul_left_comm k,Nat.mul_comm k h] at this
      rw [Nat.mul_add,Nat.mul_assoc 6] at bill
      rw [Nat.mul_assoc 14 h k]
      omega
    · rw [if_neg small,Nat.mul_zero]
      obtain ⟨dest,q,step,new,cost⟩ := plan.fresh scale good (by omega)
      obtain ⟨dst,x,path,v,e,f,bill⟩ := ih new
      exact ⟨dst,_,step.trans path,v,e,f,by omega⟩

theorem scale_ok (hh : 4 ≤ h) (hl : 1 ≤ L)
    (scale : 10000*h^3*(h.log2+1) + 10*L.log2 ≤ n.log2.log2) :
    ScaleOK n h L := by
  refine ⟨hh,hl,scale,?_⟩
  intro k r rh big
  simpa only [girth,rounds,Nat.pow_two] using (Exposure.room hh rh hl big scale)

theorem ScaleOK.starts (S : ScaleOK n h L) :
    0 < n/h ∧ 16*6^(girth h L+2)*n*2^(0+1) ≤ n/h*(n/h) := by
  have hh := S.hh
  have hp : h ≤ n := by
    have le := S.scale
    have small : h ≤ h^3 := Nat.le_self_pow (by decide : 3 ≠ 0) h
    have mid := Nat.le_mul_of_pos_right (10000*h^3) (by omega : 0 < h.log2+1)
    have := Nat.log2_le_self n.log2
    have := Nat.log2_le_self n
    omega
  have pos := Nat.div_pos hp (by omega)
  have size : n ≤ n/h*h^2*L := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ S.hl)
    rw [Nat.pow_two,← Nat.mul_assoc,Nat.mul_right_comm]
    have upper := Nat.lt_mul_div_succ n (by omega : 0 < h)
    have len : n/h+1 ≤ n/h*h := Nat.le_trans (by omega : n/h+1 ≤ n/h*2)
      (Nat.mul_le_mul_left _ (by omega))
    exact Nat.le_trans (Nat.le_of_lt upper) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ len)
  refine ⟨pos,?_⟩
  apply Nat.le_trans _ (S.room _ 1 (by omega) size)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

def firstLayer (before : List Word) (out : Int → Int) (keep : Group) :=
  Runs.initial before keep.flatten.flatten.length
    (openings out keep.flatten.flatten) (built out keep)

/-- Geometric input. The ordered groups must account for the original
inventory. The point stored at every layer records all residual cuts
and contacts. No execution order, packet bill or density bound is
included in these data. -/
def LocalGroups (before : List Word) (out : Int → Int) (keep : Group) (n h L : Nat) : Prop :=
  before.length ≤ n ∧
  ∃ (ks : List Nat) (ok : Point → Nat → List Nat → Prop),
    ks.length ≤ L ∧ ks.sum = keep.length ∧ Protocol n h L ok ∧
      Exposes h L (n/h) (firstLayer before out keep) (fun p => ok p (n/h) ks)

def Scheme (before : List Word) (out : Int → Int) (keep : Group) (n h : Nat) : Prop :=
  ∃ L, 4 ≤ h ∧ 1 ≤ L ∧ 10000*h^3*(h.log2+1) + 10*L.log2 ≤ n.log2.log2 ∧
    LocalGroups before out keep n h L

def packetFactor : Nat := 27

variable {before : List Word} {out : Int → Int} {keep : Group}

theorem LocalGroups.execute (groups : LocalGroups before out keep n h L)
    (S : ScaleOK n h L) (hp : 0 < h) :
    ∃ (after : List Word) (dst : Word) (q : Nat),
      (before.map blockKey).Perm (after.map blockKey) ∧
      q ≤ 27*keep.length + 16*(n/h) ∧
      Walk after.flatten dst keep.flatten.flatten.length q
        (openings out keep.flatten.flatten) (built out keep) := by
  obtain ⟨size,ks,ok,few,sum,plan,start⟩ := groups
  let P := firstLayer before out keep
  have all : DenseAt (n/h*0) P.size P.states.length := by
    simp [DenseAt,P,firstLayer,initial_count,initial_size]
  obtain ⟨a,ma,good⟩ := start.pick S.starts.1 size S.starts.2 (List.Sublist.refl _) all
  obtain ⟨z,q,act,v,e,f,cost⟩ := plan.run S good
  have walk := act.finish v e f
  obtain ⟨after,perm,eq⟩ := initial_state ma
  change Walk ((Runs.initial _ _ _ _).atState a).stack z.stack
    ((Runs.initial _ _ _ _).atState a).visits q ((Runs.initial _ _ _ _).atState a).cuts
    ((Runs.initial _ _ _ _).atState a).made at walk
  rw [eq] at walk
  rw [sum,Nat.mul_assoc 14] at cost
  have minor := minors_cost (n := n) few hp S.hl
  exact ⟨after,z.stack,q,perm,by omega,walk⟩

theorem Scheme.batched (p : Scheme before out keep n h) (hp : 0 < h) :
    Batched before out keep n h packetFactor := by
  obtain ⟨L,hh,hl,scale,groups⟩ := p
  obtain ⟨after,dst,q,perm,cost,walk⟩ := groups.execute (scale_ok hh hl scale) hp
  exact ⟨after,dst,q,perm,by rw [packetFactor,Nat.mul_add]; omega,walk⟩

end BurntLimit.Rate
