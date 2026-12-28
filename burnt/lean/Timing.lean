import Windows

/-!
Clock compilation for chain intervals. Read the marks along paths of the
preliminary graph, then place a row end at every unselected arrow. Input
and target clocks occupy separate coordinates. Collision neighborhoods
are generated before the clock draw.
-/

namespace BurntLimit.Timing

open Clocks Assembly Trimming
open Windows (Cable)
open Balance (Port)

variable {n h : Nat} {p : Pool n h}

/-! ### Locality of pruning -/

def arrows (p : Pool n h) (v : State) :=
  keep h (List.range p.N) p.graph (sample p v)

def prelim (p : Pool n h) (v : State) := p.graph (sample p v).1

private theorem nodup (p : Pool n h) (nd : p.pieces.flatten.Nodup) (v : State) :
    (sample p v).1.Nodup := by
  have sub (ps : List (List Nat)) (j : Nat) :
      (decodePicks p.blocked ps j v).Sublist ps.flatten := by
    induction ps generalizing j with
    | nil => exact .slnil
    | cons a ps ih =>
      rw [decodePicks,List.flatten_cons]
      exact ((alternate_sublist _ _ _).trans List.filter_sublist).append (ih _)
  exact (sub _ _).nodup nd

private theorem prune_iff (h q : Nat) (ids : List Nat) (g : Graph) (c : Mark)
    (js chosen : List Nat) (nd : chosen.Nodup) :
    q ∈ prune h ids g c js chosen ↔ q ∈ chosen ∧
      ∀ j ∈ js, ∀ a, g j = some a → a.sender = q → cut h ids g c j = false := by
  induction js with
  | nil => simp [prune]
  | cons i js ih =>
    rw [prune]
    have nd' := (prune_sublist h ids g c js chosen).nodup nd
    cases e : g i with
    | none => simp [e,ih]
    | some a =>
      cases u : cut h ids g c i <;>
        simp [e,u,nd'.mem_erase_iff,ih] <;> grind

/-- Only parity coordinates of pieces that contain q can affect its
initial selection. -/
def parity (q : Nat) : List (List Nat) → Nat → List Nat
  | [], _ => []
  | a::ps, k => if q ∈ a then k :: parity q ps (k+1) else parity q ps (k+1)

private theorem initial (p : Pool n h) (q : Nat) (v w : State)
    (same : ∀ i ∈ parity q p.pieces p.N, v i = w i) :
    q ∈ (sample p v).1 ↔ q ∈ (sample p w).1 := by
  suffices ∀ ps k, (∀ i ∈ parity q ps k, v i = w i) →
      (q ∈ decodePicks p.blocked ps k v ↔ q ∈ decodePicks p.blocked ps k w)
    from this _ _ same
  intro ps
  induction ps with
  | nil => intros; rfl
  | cons a ps ih =>
    intro k s
    rw [decodePicks,decodePicks,List.mem_append,List.mem_append]
    by_cases hit : q ∈ a
    · rw [parity,if_pos hit] at s
      rw [s _ (.head _),ih (k+1) (fun i m => s _ (.tail _ m))]
    · rw [parity,if_neg hit] at s
      have off (b : Bool) : q ∉ alternate p.blocked b a :=
        fun m => hit (((alternate_sublist _ _ _).trans List.filter_sublist).mem m)
      simp [off,ih (k+1) s]

/-- Fixed physical neighborhoods of the *preliminary* graph. Source
lists cover possible arcs with a given sender, next lists cover possible
destinations, and read lists suffice to determine one outgoing arc. -/
structure Guide (p : Pool n h) where
  source : Nat → List Nat
  next : Nat → List Nat
  read : Nat → List Nat
  covers : ∀ v i a, prelim p v i = some a → i ∈ source a.sender ∧ a.dst ∈ next i
  depends : ∀ v w i, (∀ j ∈ read i, v j = w j) → prelim p v i = prelim p w i

variable (g : Guide p)

def Guide.watch (g : Guide p) : Nat → Nat → List Nat
  | 0, i => i :: g.read i
  | k+1, i => i :: (g.read i ++ (g.next i).flatMap (g.watch k))

private theorem path_eq (v w : State) (k i : Nat)
    (same : ∀ j ∈ g.watch k i, v j = w j) :
    origins (prelim p v) k i = origins (prelim p w) k i ∧
      ∀ j ∈ origins (prelim p v) k i, v j = w j := by
  induction k generalizing i with
  | zero => simp [origins]
  | succ k ih =>
    rw [Guide.watch] at same
    have e := g.depends v w i (fun j m => same j (.tail _ (List.mem_append_left _ m)))
    rw [origins,origins]
    cases a : prelim p v i with
    | none => simp [← e,a]
    | some x =>
      obtain ⟨eq,ok⟩ := ih x.dst (fun j m => same j (.tail _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_,(g.covers v i x a).2,m⟩))))
      simp [← e,a,eq,same _ (.head _)]
      rw [eq] at ok
      exact ok

def Guide.scope (g : Guide p) (q : Nat) :=
  parity q p.pieces p.N ++ (g.source q).flatMap (g.watch (h*h))

private theorem keep_of_same (nd : p.pieces.flatten.Nodup) (q : Nat) (v w : State)
    (same : ∀ i ∈ g.scope q, v i = w i) (m : q ∈ arrows p v) : q ∈ arrows p w := by
  unfold arrows keep at m ⊢
  rw [prune_iff _ _ _ _ _ _ _ (nodup p nd v)] at m
  rw [prune_iff _ _ _ _ _ _ _ (nodup p nd w)]
  refine ⟨(initial p q v w (fun i a => same i (List.mem_append_left _ a))).mp m.1,?_⟩
  intro i hi a hit send
  have here := (g.covers w i a hit).1
  rw [send] at here
  have visible : ∀ j ∈ g.watch (h*h) i, v j = w j :=
    fun j mj => same j (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,here,mj⟩))
  have read : ∀ j ∈ g.read i, v j = w j := by
    intro j hj
    apply visible
    cases h*h <;> simp [Guide.watch,hj]
  have atI : v i = w i := by
    apply visible
    cases h*h <;> simp [Guide.watch]
  have intact := m.2 i hi a ((g.depends v w i read).trans hit) send
  obtain ⟨samePath,along⟩ := path_eq g v w (h*h) i visible
  let ids := List.range p.N
  have sameMark (j : Nat) (eq : v j = w j) : (sample p v).2 j = (sample p w).2 j := by
    simp [sample,decodeMarks,eq]
  have flags : (origins (prelim p v) (h*h) i).all (fun j => !(sample p v).2 j) =
      (origins (prelim p v) (h*h) i).all (fun j => !(sample p w).2 j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact ⟨fun ok j hj => by rw [← sameMark j (along j hj)]; exact ok j hj,
      fun ok j hj => by rw [sameMark j (along j hj)]; exact ok j hj⟩
  change cut h ids (prelim p v) (sample p v).2 i = false at intact
  change cut h ids (prelim p w) (sample p w).2 i = false
  unfold cut at intact ⊢
  dsimp only at intact ⊢
  rw [← samePath,← flags,← sameMark i atI]
  exact intact

theorem selected_local (nd : p.pieces.flatten.Nodup) (q : Nat) (v w : State)
    (same : ∀ i ∈ g.scope q, v i = w i) : q ∈ arrows p v ↔ q ∈ arrows p w :=
  ⟨keep_of_same g nd q v w same,keep_of_same g nd q w v (fun i m => (same i m).symm)⟩

/-! ### Reading one chain interval -/

def offset (p : Pool n h) := p.N + p.pieces.length

private def trim (p : Pool n h) (v : State) : State :=
  fun i => if i < offset p then v i else 0

private theorem trimmed (p : Pool n h) (v : State) : sample p (trim p v) = sample p v := by
  have picks (xs : List (List Nat)) (j : Nat) (room : j + xs.length ≤ offset p) :
      decodePicks p.blocked xs j (trim p v) = decodePicks p.blocked xs j v := by
    induction xs generalizing j with
    | nil => rfl
    | cons a xs ih =>
      rw [List.length_cons] at room
      rw [decodePicks,decodePicks,ih _ (by omega)]
      simp [trim,show j < offset p by omega]
  have marks : decodeMarks (List.range p.N) (trim p v) = decodeMarks (List.range p.N) v := by
    funext j
    by_cases m : j ∈ List.range p.N
    · have lt := List.mem_range.mp m
      simp [decodeMarks,trim,m,offset,show j < p.N + p.pieces.length by omega]
    · simp [decodeMarks,m]
  rw [sample,sample,marks,picks _ p.N (Nat.le_refl _)]

/-- A blue arrow together with its source red vertex and the default
target orientation if it is opened as a singleton. -/
structure Link where
  blue : Nat
  src : Nat
  target : Nat
  dir : Bool

/-- An interval between permanent exclusions. The optional leading
arrow exists only at a pure initial vertex. Components are listed in
execution order by terminal vertex. The order and directions take as
input only the selected arrows in the region of the interval. -/
structure Segment where
  tag : Nat
  a : Port
  b : Port
  left : Nat
  right : Nat
  first : Option Link
  inside : List Link
  last : Nat
  region : List Nat
  nearby : List Nat
  order : List Nat → Nat → List Nat
  sign : List Nat → Nat → Bool

namespace Segment

variable (s : Segment)

def links := s.first.toList ++ s.inside

def incoming := s.links.getLast?.map Link.blue

def queries := s.links.map Link.blue ++ s.nearby

def view (p : Pool n h) (v : State) :=
  s.queries.filter (fun q => decide (q ∈ arrows p v))

def earlyCoin (p : Pool n h) := offset p + s.tag
def lastCoin (p : Pool n h) := offset p + n + s.tag

def scope (p : Pool n h) (g : Guide p) :=
  s.earlyCoin p :: (s.queries.flatMap g.scope).filter (fun i => decide (i < offset p))

theorem view_eq (nd : p.pieces.flatten.Nodup) (v w : State)
    (same : ∀ i ∈ s.scope p g, v i = w i) :
    s.view p v = s.view p w := by
  apply List.filter_congr
  intro q hq
  have localEq : ∀ i ∈ g.scope q, trim p v i = trim p w i := by
    intro i hi
    by_cases lt : i < offset p
    · have m : i ∈ s.scope p g := .tail _ (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨q,hq,hi⟩,decide_eq_true lt⟩)
      simp [trim,lt,same _ m]
    · simp [trim,lt]
  have iff := selected_local g nd q _ _ localEq
  unfold arrows at iff
  rw [trimmed,trimmed] at iff
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,arrows,iff])

def openAt (chosen : List Nat) (q : Link) := decide (q.blue ∉ chosen)

def early (chosen : List Nat) := s.first.filter (openAt chosen)
def breaks (chosen : List Nat) := s.inside.filter (openAt chosen)
def fixed (chosen : List Nat) :=
  match s.incoming with
  | none => none
  | some q => if q ∈ chosen then some (s.sign chosen s.last) else none

def trial (chosen : List Nat) (coin : Nat) : Balance.Trial where
  early := (s.early chosen).map (fun _ => coin == 0)
  inner := (s.breaks chosen).map (fun q => (s.sign chosen q.src,q.dir))
  fixed := s.fixed chosen

def path (p : Pool n h) : Windows.Chain where
  a := s.a
  b := s.b
  arrow := s.incoming.getD 0
  coin := s.lastCoin p
  plan v := s.trial (s.view p v) (v (s.earlyCoin p))

/-- The terminal has fixed direction exactly when its incoming arrow
survives. An isolated vertex has no such arrow. -/
theorem forced_iff (p : Pool n h) (v : State) :
    ((s.path p).plan v).fixed.isNone = false ↔
      ∃ q, s.incoming = some q ∧ q ∈ arrows p v := by
  change (s.fixed (s.view p v)).isNone = false ↔ _
  unfold fixed
  cases e : s.incoming with
  | none => simp
  | some q =>
    have here : q ∈ s.queries := by
      unfold incoming at e
      obtain ⟨a,ma,rfl⟩ := Option.map_eq_some_iff.mp e
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getLast? ma))
    by_cases m : q ∈ arrows p v <;> simp [view,here,m]

theorem forced (p : Pool n h) (v : State)
    (off : ((s.path p).plan v).fixed.isNone = false) :
    (s.path p).arrow ∈ arrows p v := by
  obtain ⟨q,e,mem⟩ := (s.forced_iff p v).mp off
  simpa [path,e] using mem

def boundaries (chosen : List Nat) :=
  (s.early chosen).toList ++ s.breaks chosen

theorem boundaries_eq (chosen : List Nat) :
    s.boundaries chosen = s.links.filter (openAt chosen) := by
  unfold boundaries early breaks links
  rw [List.filter_append]
  cases s.first with
  | none => rfl
  | some a => cases e : openAt chosen a <;> simp [e,Option.filter]

def targets (chosen : List Nat) :=
  s.left :: ((s.boundaries chosen).map Link.target ++ [s.right])

def sources (chosen : List Nat) :=
  (s.boundaries chosen).map Link.src ++ [s.last]

theorem rows (chosen : List Nat) :
    (s.sources chosen).length = (s.links.filter (openAt chosen)).length + 1 ∧
    (s.targets chosen).length = (s.sources chosen).length + 1 := by
  simp [sources,targets,boundaries_eq]

end Segment

/-! ### Consecutive ticks and the two independent sets of starts -/

def tickBase (p : Pool n h) := offset p + n + n
def input (p : Pool n h) (x : Nat) := tickBase p + 3*x
def target (p : Pool n h) (y : Nat) := tickBase p + 3*y + 1

namespace Segment

variable (s : Segment)

def inputs := s.last :: (s.links.map Link.src ++ s.region)
def outputs := s.left :: s.right :: s.links.map Link.target

def starts (p : Pool n h) :=
  s.inputs.map (input p) ++ s.outputs.map (target p)

def lateOrder (chosen : List Nat) (x : Nat) :=
  (s.order chosen x).filter (fun y => decide (y ∈ s.region))

theorem lateOrder_eq (chosen : List Nat) (x : Nat)
    (near : s.order chosen x ⊆ s.region) : s.lateOrder chosen x = s.order chosen x :=
  List.filter_eq_self.mpr (fun _ m => decide_eq_true (near m))

/-- The j-th slot belongs to row floor(j/2). Its target clock is
boundary ceil(j/2), so the two slots at the same target singleton
always get the same tick. The early row has its own unshifted clock. -/
def assign (p : Pool n h) (chosen : List Nat) (j : Nat) : Windows.Timing :=
  let x := (s.sources chosen)[j/2]?.getD s.last
  let y := (s.targets chosen)[(j+1)/2]?.getD s.right
  let batch := if j < 2 ∧ (s.early chosen).isSome then [x] else s.lateOrder chosen x
  ⟨input p (batch.head?.getD x),target p y,batch.idxOf x⟩

theorem shared_target (p : Pool n h) (chosen : List Nat) (i : Nat) :
    (s.assign p chosen (2*i+1)).target = (s.assign p chosen (2*(i+1))).target := by
  simp only [assign, show (2*i+1+1)/2 = (2*(i+1)+1)/2 by omega]

theorem shared_input (p : Pool n h) (chosen : List Nat) (i : Nat) :
    (s.assign p chosen (2*i)).input = (s.assign p chosen (2*i+1)).input ∧
    (s.assign p chosen (2*i)).shift = (s.assign p chosen (2*i+1)).shift := by
  simp [assign,show (2*i+1)/2 = i by omega,show 2*i/2 = i by omega,
    show 2*i+1 < 2 ↔ 2*i < 2 by omega]

private theorem at_index (xs ys : List Nat) (i a : Nat) (sub : xs ⊆ ys) (m : a ∈ ys) :
    xs[i]?.getD a ∈ ys := by
  cases e : xs[i]? with
  | none => exact m
  | some b => exact sub (List.mem_of_getElem? e)

theorem assigned (p : Pool n h) (chosen : List Nat) (j : Nat) :
    (s.assign p chosen j).input ∈ s.starts p ∧ (s.assign p chosen j).target ∈ s.starts p := by
  have sub : s.boundaries chosen ⊆ s.links := by
    rw [boundaries_eq]
    exact List.filter_sublist.subset
  have red : s.sources chosen ⊆ s.inputs := by
    intro x m
    rcases List.mem_append.mp m with a | b
    · exact .tail _ (List.mem_append_left _ (List.map_subset _ sub a))
    · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp b))
  have blue : s.targets chosen ⊆ s.outputs := by
    intro x m
    rcases List.mem_cons.mp m with a | b
    · exact List.mem_cons.mpr (.inl a)
    rcases List.mem_append.mp b with u | v
    · exact .tail _ (.tail _ (List.map_subset _ sub u))
    · exact .tail _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp v)))
  let x := (s.sources chosen)[j/2]?.getD s.last
  have hx : x ∈ s.inputs := at_index _ _ _ _ red (.head _)
  constructor
  · apply List.mem_append_left
    apply List.mem_map_of_mem
    change ((if j < 2 ∧ (s.early chosen).isSome then [x] else s.lateOrder chosen x).head?.getD x)
      ∈ s.inputs
    split
    · exact hx
    · cases e : (s.lateOrder chosen x).head? with
      | none => exact hx
      | some a =>
        have m := List.mem_of_head? e
        have r := of_decide_eq_true (List.mem_filter.mp m).2
        exact .tail _ (List.mem_append_right _ r)
  · exact List.mem_append_right _ (List.mem_map_of_mem
      (at_index _ _ _ _ blue (.tail _ (.head _))))

def Bounded (K : Nat) := ∀ chosen x, (s.order chosen x).length ≤ K

theorem shift (p : Pool n h) (chosen : List Nat) (j K : Nat) (ok : s.Bounded K) :
    (s.assign p chosen j).shift ≤ K := by
  unfold assign
  dsimp only
  split
  · simp
  · exact Nat.le_trans List.idxOf_le_length (Nat.le_trans (List.length_filter_le _ _) (ok _ _))

def size := 2*s.inside.length + 2 + (if s.first.isSome then 2 else 0)

theorem size_eq : s.size = 2*(s.links.length+1) := by
  unfold size links
  cases s.first <;> simp <;> omega

def wiring (nd : p.pieces.flatten.Nodup) : Windows.Wiring (s.path p) where
  capacity := s.size
  scope := s.scope p g
  starts := fun _ => s.starts p
  timing := fun j v _ => s.assign p (s.view p v) j
  localPlan := by
    intro v w same
    simp only [path,view_eq g s nd v w same,same _ (.head _)]
  localTiming := by
    intro j v w _ same
    rw [view_eq g s nd v w same]
  relevant := by
    intro j v _
    exact s.assigned p _ _

def cable (nd : p.pieces.flatten.Nodup) : Cable :=
  ⟨s.path p,wiring g s nd,s.inside.length,s.first.isSome⟩

theorem exact_size (nd : p.pieces.flatten.Nodup) : (cable g s nd).overrun = 0 := by
  exact Nat.sub_self _

theorem fits (nd : p.pieces.flatten.Nodup) (base : List Wheel) :
    (cable g s nd).fits base := by
  intro v _
  simp only [cable,path,trial,List.length_map]
  refine ⟨List.length_filter_le _ _,?_⟩
  unfold early
  cases s.first <;> simp

end Segment

/-! ### Jobs which meet on a piece -/

/-- Use separate labels for the early and late windows, and for
different target phases. On the input, the footprint lists touched
pieces. On the target, it may list the vertices of the collision ball. -/
structure Job where
  targetSide : Bool
  start : Nat
  footprint : List Nat
  visits : List Nat

def Job.key (p : Pool n h) (a : Job) :=
  if a.targetSide then target p a.start else input p a.start

def Job.neighbors (p : Pool n h) (a : Job) (jobs : List Job) :=
  a.footprint.flatMap (fun x =>
    ((jobs.filter (fun b => decide (x ∈ b.footprint))).map (Job.key p)).filter
      (fun i => decide (a.key p ≠ i)))

def Job.window (p : Pool n h) (K : Nat) (jobs : List Job) (a : Job) : Window :=
  ⟨a.key p,K,a.visits.length,a.neighbors p jobs⟩

def grid (p : Pool n h) (K : Nat) (jobs : List Job) :=
  jobs.map (Job.window p K jobs)

theorem Job.neighbor (p : Pool n h) (jobs : List Job) (a : Job) (i : Nat) :
    i ∈ a.neighbors p jobs ↔
      ∃ x ∈ a.footprint, ∃ b ∈ jobs, x ∈ b.footprint ∧ b.key p = i ∧ a.key p ≠ i := by
  simp only [neighbors,List.mem_flatMap,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,⟨b,⟨m,y⟩,e⟩,d⟩
    exact ⟨x,hx,b,m,y,e,d⟩
  · rintro ⟨x,hx,b,m,y,e,d⟩
    exact ⟨x,hx,⟨b,⟨m,y⟩,e⟩,d⟩

theorem disjoint_times (p : Pool n h) (K : Nat) (jobs : List Job) (a b : Job)
    (x : Nat) (hx : x ∈ a.footprint) (hy : x ∈ b.footprint)
    (m : b ∈ jobs) (ne : a.key p ≠ b.key p) (v : State)
    (live : (a.window p K jobs).bad v = false) :
    v (a.key p) + K ≤ v (b.key p) ∨ v (b.key p) + K ≤ v (a.key p) := by
  have nb := (Job.neighbor p jobs a _).mpr ⟨x,hx,b,m,hy,rfl,ne⟩
  apply Classical.byContradiction
  intro fail
  have coll : clash K (v (a.key p)) (v (b.key p)) = true := by
    unfold clash
    exact decide_eq_true (by omega)
  have both : (a.window p K jobs).bad v = true :=
    List.any_eq_true.mpr ⟨_,nb,coll⟩
  rw [both] at live
  contradiction

private theorem length_flat {α β : Type} (xs : List α) (f : α → List β) (d : Nat)
    (small : ∀ i ∈ xs, (f i).length ≤ d) :
    (xs.flatMap f).length ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => small y (.tail _ hy))) (small _ (.head _))

def Packed (jobs : List Job) (F D n : Nat) :=
  (∀ a ∈ jobs, a.footprint.length ≤ F) ∧
  (∀ x, (jobs.filter (fun a => decide (x ∈ a.footprint))).length ≤ D) ∧
  ∃ xs, List.Perm xs (List.range (2*n)) ∧ (jobs.flatMap Job.visits).Sublist xs

theorem grid_valid (p : Pool n h) (K J F D : Nat) (jobs : List Job)
    (ok : Packed jobs F D n) (room : h*(F*D*(2*K)) ≤ J)
    (ws : List Wheel) (seen : ∀ a ∈ jobs, ws.lookup (a.key p) = some J) :
    ∀ w ∈ grid p K jobs, w.valid ws h J := by
  intro w m
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
  refine ⟨seen _ ma,?_,?_⟩
  · intro i mi
    obtain ⟨_,_,b,mb,_,rfl,ne⟩ := (Job.neighbor p jobs a i).mp mi
    exact ⟨ne,seen b mb⟩
  · have count : (a.neighbors p jobs).length ≤ a.footprint.length*D := by
      unfold Job.neighbors
      apply length_flat
      intro i _
      exact Nat.le_trans (List.length_filter_le _ _) (by
        rw [List.length_map]; exact ok.2.1 i)
    exact Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.le_trans count (Nat.mul_le_mul_right _ (ok.1 _ ma))))) room

theorem grid_weight (p : Pool n h) (K F D : Nat) (jobs : List Job)
    (ok : Packed jobs F D n) : weight (grid p K jobs) ≤ 2*n := by
  obtain ⟨xs,perm,sub⟩ := ok.2.2
  have le := sub.length_le
  rw [perm.length_eq,List.length_range,List.length_flatMap] at le
  simpa only [weight,grid,List.map_map,Function.comp_def,Job.window] using le

/-! ### Disjoint wheel ranges -/

def extra (p : Pool n h) := (List.range n).map (fun i => (offset p+i,2))

def cables (nd : p.pieces.flatten.Nodup) (ss : List Segment) :=
  ss.map (fun s => s.cable g nd)

def Tagged (ss : List Segment) (n : Nat) :=
  (ss.map Segment.tag).Nodup ∧ ∀ s ∈ ss, s.tag < n

theorem separated (p : Pool n h) : Windows.Separate p (extra p) := by
  intro i hi
  simp [extra,offset] at hi
  obtain ⟨_,_,rfl⟩ := hi
  omega

theorem base_pos (p : Pool n h) (hp : 0 < h) : 0 < (draw (extra p ++ axes p)).length := by
  apply draw_positive
  intro w hw
  simp [extra,axes] at hw
  rcases hw with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp [hp]

theorem base_low (p : Pool n h) (i : Nat)
    (m : i ∈ (extra p ++ axes p).map Prod.fst) : i < offset p + n := by
  simp [extra,axes] at m
  unfold offset at *
  rcases m with ⟨_,_,rfl⟩ | _ | ⟨_,_,rfl⟩ <;> omega

theorem distinct (nd : p.pieces.flatten.Nodup) (ss : List Segment)
    (tags : Tagged ss n) :
    ((cables g nd ss).map Cable.path |>.map Windows.Chain.coin).Nodup := by
  have eq : ((cables g nd ss).map Cable.path |>.map Windows.Chain.coin) =
      (ss.map Segment.tag).map (fun i => offset p + n + i) := by
    simp [cables,List.map_map,Function.comp_def,Segment.cable,Segment.path,Segment.lastCoin]
  rw [eq]
  exact List.Pairwise.map _ (fun _ _ ne eq => ne (Nat.add_left_cancel eq)) tags.1

theorem forced (nd : p.pieces.flatten.Nodup) (ss : List Segment) :
    Windows.Forced p (extra p) ((cables g nd ss).map Cable.path) := by
  intro c hc v _ off
  obtain ⟨_,m,rfl⟩ := List.mem_map.mp hc
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
  exact s.forced p v off

def corrections (nd : p.pieces.flatten.Nodup) (ss : List Segment) :=
  Windows.correcting (extra p ++ axes p) ((cables g nd ss).map Cable.path)

theorem correction_key (nd : p.pieces.flatten.Nodup) (ss : List Segment) (i : Nat)
    (m : i ∈ (corrections g nd ss).map Prod.fst) :
    ∃ s ∈ ss, offset p + n + s.tag = i := by
  simpa [corrections,Windows.correcting,cables,Segment.cable,Segment.path,Segment.lastCoin,
    Function.comp_def] using m

theorem fresh (nd : p.pieces.flatten.Nodup) (ss : List Segment) :
    Windows.Fresh (extra p ++ axes p) (corrections g nd ss) := by
  intro i mi hi
  obtain ⟨s,_,rfl⟩ := correction_key g nd ss i mi
  have := base_low p _ hi
  omega

def marker (p : Pool n h) (i : Nat) := tickBase p + 3*i + 2

def Named (p : Pool n h) (i : Nat) := (∃ x, input p x = i) ∨ ∃ x, target p x = i

private theorem named_job (p : Pool n h) (a : Job) : Named p (a.key p) := by
  cases m : a.targetSide
  · exact .inl ⟨a.start,by simp [Job.key,m]⟩
  · exact .inr ⟨a.start,by simp [Job.key,m]⟩

private theorem named_segment (p : Pool n h) (s : Segment) (i : Nat)
    (mi : i ∈ s.starts p) : Named p i := by
  rcases List.mem_append.mp mi with m | m
  · obtain ⟨x,_,e⟩ := List.mem_map.mp m
    exact .inl ⟨x,e⟩
  · obtain ⟨x,_,e⟩ := List.mem_map.mp m
    exact .inr ⟨x,e⟩

def axesOf (ids : List Nat) (r : Nat) : List Wheel := ids.map (fun i => (i,r))

@[simp] theorem axis_ids (ids : List Nat) (r : Nat) :
    (axesOf ids r).map Prod.fst = ids := by simp [axesOf,Function.comp_def]

theorem lookup (ids : List Nat) (r i : Nat) (m : i ∈ ids) :
    (axesOf ids r).lookup i = some r := by
  induction ids with
  | nil => contradiction
  | cons j ids ih =>
    by_cases e : i = j
    · simp [axesOf,e]
    · have h := ih ((List.mem_cons.mp m).resolve_left e)
      simpa [axesOf,List.lookup_cons,beq_eq_false_iff_ne.mpr e] using h

def marksFor (p : Pool n h) := axesOf ((List.range n).map (marker p)) h

private theorem mark_lookup (p : Pool n h) (i : Nat) (lt : i < n) :
    (marksFor p).lookup (marker p i) = some h :=
  lookup _ _ _ (List.mem_map_of_mem (List.mem_range.mpr lt))

private theorem mark_off {i : Nat} (name : Named p i) :
    i ∉ (marksFor p).map Prod.fst := by
  rw [marksFor,axis_ids]
  intro m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  rcases name with ⟨x,e⟩ | ⟨x,e⟩ <;> simp only [input,target,marker] at e <;> omega

private theorem below (p : Pool n h) (i : Nat) (m : i ∈ (marksFor p).map Prod.fst) :
    tickBase p ≤ i := by
  rw [marksFor,axis_ids] at m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  unfold marker
  omega

variable {α : Type}

private theorem off_draw (ws : List Wheel) (v : State) (m : v ∈ draw ws)
    (i : Nat) (off : i ∉ ws.map Prod.fst) : v i = 0 := by
  induction ws generalizing v with
  | nil => simp [draw] at m; rw [m]
  | cons a ws ih =>
    obtain ⟨j,r⟩ := a
    obtain ⟨k,_,u⟩ := List.mem_flatMap.mp m
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp u
    rw [List.map_cons,List.mem_cons,not_or] at off
    exact (if_neg off.1).trans (ih w hw off.2)

private theorem restore (ws base : List Wheel)
    (disj : ∀ i ∈ ws.map Prod.fst, i ∉ base.map Prod.fst)
    (t v : State) (m : v ∈ draw base) :
    Windows.strip ws (overlay ws t v) = v := by
  funext i
  by_cases hit : i ∈ ws.map Prod.fst
  · simp [Windows.strip,hit,off_draw base v m i (disj i hit)]
  · simp [Windows.strip,hit,overlay]

private theorem read_tick (ws : List Wheel) (v t : State) (i J : Nat)
    (m : ws.lookup i = some J) : overlay ws t v i = t i := by
  have yes : i ∈ ws.map Prod.fst := by
    apply Classical.byContradiction
    intro no
    have off : ws.lookup i = none := List.lookup_eq_none_iff.mpr (by
      intro a ha
      exact bne_iff_ne.mpr (fun e => no (List.mem_map.mpr ⟨a,ha,e.symm⟩)))
    rw [off] at m
    contradiction
  simp [overlay,yes]

private theorem same_omitted (ws : List Wheel) (rows : List Window) (J : Nat)
    (ok : ∀ w ∈ rows, w.valid ws h J) (v t : State) :
    omitted rows (overlay ws t v) = omitted rows t := by
  unfold omitted
  apply congrArg List.sum
  apply List.map_congr_left
  intro w m
  have ⟨start,near,_⟩ := ok w m
  have step : w.bad (overlay ws t v) = w.bad t := by
    unfold Window.bad
    rw [read_tick _ _ _ _ _ start]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,List.any_eq_true]
    constructor
    · rintro ⟨j,hj,b⟩
      rw [read_tick _ _ _ _ _ (near j hj).2] at b
      exact ⟨j,hj,b⟩
    · rintro ⟨j,hj,b⟩
      exact ⟨j,hj,by rw [read_tick _ _ _ _ _ (near j hj).2]; exact b⟩
  simp only [step]

/-! ### Target continuations -/

structure Probe where
  row : Nat
  trails : List (List Nat)

def owners (n : Nat) (path : List Nat) :=
  (List.range n).filter (fun i => decide (i ∈ path))

/-- Each row owns at most two edges, even if they occur at
nonconsecutive positions of the continuation. -/
theorem long_path (path : List Nat) (small : ∀ x ∈ path, x < n)
    (twice : ∀ x, path.count x ≤ 2) (long : 2*(h*h) ≤ path.length) :
    h*h ≤ (owners n path).length := by
  have cover (xs : List Nat) (sub : xs ⊆ path) :
      xs.length ≤ ((owners n path).map (fun i => xs.count i)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have m := sub (.head _)
      have here : x ∈ owners n path := List.mem_filter.mpr
        ⟨List.mem_range.mpr (small x m),decide_eq_true m⟩
      have step (ys : List Nat) :
          (ys.map (fun i => xs.count i)).sum + (if x ∈ ys then 1 else 0) ≤
          (ys.map (fun i => (x::xs).count i)).sum := by
        induction ys with
        | nil => simp
        | cons i ys step =>
          simp only [List.map_cons,List.sum_cons,List.count_cons,List.mem_cons] at step ⊢
          by_cases eq : x = i
          · simp [eq] at step ⊢; omega
          · simp [eq] at step ⊢; omega
      have one := step (owners n path)
      rw [if_pos here] at one
      exact Nat.le_trans (Nat.succ_le_succ (ih (fun _ hm => sub (.tail _ hm)))) one
  have upper (xs : List Nat) : (xs.map (fun i => path.count i)).sum ≤ 2*xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have := twice i
      omega
  have := Nat.le_trans (cover path (fun _ m => m)) (upper _)
  omega

def sampleOwners (p : Pool n h) (path : List Nat) :=
  ((owners n path).take (h*h)).map (marker p)

def Probe.tests (p : Pool n h) (r : Probe) :=
  Test.mark (marker p r.row) ::
    ((r.trails.filter (fun path => decide (h*h ≤ (owners n path).length))).map
      (fun path => Test.escape (sampleOwners p path)))

def tests (p : Pool n h) (rs : List Probe) := rs.flatMap (Probe.tests p)

/-- One probe per target visit, with at most two continuations from
each of at most two cuts of its row. -/
def Probed (n : Nat) (rs : List Probe) :=
  rs.length ≤ n ∧ ∀ r ∈ rs, r.row < n ∧ r.trails.length ≤ 4

theorem checks (p : Pool n h) (rs : List Probe) (ok : Probed n rs) :
    (tests p rs).length ≤ 5*n ∧ ∀ x ∈ tests p rs, x.valid (marksFor p) h := by
  constructor
  · have le : (tests p rs).length ≤ rs.length * 5 := by
      apply length_flat
      intro r mr
      rw [Probe.tests,List.length_cons,List.length_map]
      exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) (ok.2 r mr).2)
    rw [Nat.mul_comm]
    exact Nat.le_trans le (Nat.mul_le_mul_right _ ok.1)
  · intro x mx
    obtain ⟨r,mr,mx⟩ := List.mem_flatMap.mp mx
    rcases List.mem_cons.mp mx with rfl | m
    · exact mark_lookup _ _ (ok.2 r mr).1
    obtain ⟨path,mp,rfl⟩ := List.mem_map.mp m
    have nd : (owners n path).Nodup := List.filter_sublist.nodup List.nodup_range
    refine ⟨List.Pairwise.map (marker p) ?_ ((List.take_sublist (h*h) _).nodup nd),?_,?_⟩
    · intro i j ne e
      unfold marker at e
      omega
    · intro i mi
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mi
      exact mark_lookup p _ (List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take mj)).1)
    · rw [sampleOwners,List.length_map,List.length_take]
      exact Nat.min_eq_left (of_decide_eq_true (List.mem_filter.mp mp).2)

private theorem avoided (ids : List Nat) (v : State)
    (miss : ∀ i ∈ ids, v i ≠ 0) : unmarked ids v = 1 := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [unmarked,ih (fun j m => miss j (.tail _ m))]
    simp [marked,miss i (.head _)]

theorem escape (p : Pool n h) (r : Probe) (path : List Nat) (m : path ∈ r.trails)
    (small : ∀ x ∈ path, x < n) (twice : ∀ x, path.count x ≤ 2)
    (long : 2*(h*h) ≤ path.length)
    (v : State) (miss : ∀ x ∈ path, v (marker p x) ≠ 0) :
    ∃ x ∈ r.tests p, x.fires v = 1 := by
  refine ⟨.escape (sampleOwners p path),.tail _ (List.mem_map.mpr ⟨path,?_,rfl⟩),?_⟩
  · exact List.mem_filter.mpr ⟨m,decide_eq_true (long_path path small twice long)⟩
  · apply avoided
    intro i mi
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mi
    exact miss x (of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take mx)).2)

def charges (p : Pool n h) (probes : State → List Probe) (v : State) :=
  (total (tests p (probes (Windows.strip (marksFor p) v))) (fun q => q.fires v)).toNat

private theorem bill (ws : List Wheel) (ts : List Test)
    (ok : ∀ x ∈ ts, x.valid ws h) (t v : State) :
    let z := total ts (fun x => x.fires t)
    0 ≤ z ∧ total ts (fun x => x.fires (overlay ws t v)) = z := by
  have one (x : Test) (valid : x.valid ws h) :
      0 ≤ x.fires t ∧ x.fires (overlay ws t v) = x.fires t := by
    cases x with
    | mark i =>
      simp only [Test.fires,marked,read_tick _ _ _ _ h valid]
      split <;> decide
    | escape ids =>
      have good := valid.2.1
      clear valid
      simp only [Test.fires]
      induction ids with
      | nil => simp [unmarked]
      | cons i ids ih =>
        obtain ⟨nn,eq⟩ := ih (fun j m => good j (.tail _ m))
        rw [unmarked,unmarked,eq]
        simp only [marked,read_tick _ _ _ _ h (good i (.head _))]
        split <;> simp [nn]
  dsimp only
  induction ts with
  | nil => simp [total]
  | cons q qs ih =>
    have ⟨a,b⟩ := one q (ok q (.head _))
    have ⟨c,d⟩ := ih (fun x m => ok x (.tail _ m))
    simp only [total_cons,b,d]
    exact ⟨Int.add_nonneg a c,trivial⟩

theorem earlier (p : Pool n h) (hp : 0 < h) (hn : h ≤ n)
    (base : List Wheel) (disj : ∀ i ∈ (marksFor p).map Prod.fst, i ∉ base.map Prod.fst)
    (probes : State → List Probe) (ok : ∀ v ∈ draw base, Probed n (probes v))
    (W : Nat) (budget : 10 ≤ W) :
    total (draw (marksFor p ++ base)) (fun v => (charges p probes v : Int)) ≤
      (draw (marksFor p ++ base)).length * ((W*(n/h) : Nat) : Int) := by
  apply thinning _ _ _ _ (fun v => tests p (probes v)) _ hp
  · exact fun v m => (checks p _ (ok v m)).2
  · intro v m
    refine Nat.le_trans (checks p _ (ok v m)).1 ?_
    have a := Nat.lt_mul_div_succ n hp
    have b := Nat.mul_le_mul_left h (show 1 ≤ n / h by
      apply (Nat.le_div_iff_mul_le hp).mpr
      simpa)
    rw [Nat.mul_add,Nat.mul_one] at a
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left h (Nat.mul_le_mul_right (n/h) budget))
    rw [Nat.mul_left_comm h 10]
    omega
  · intro v hv t _
    have ⟨nn,eq⟩ := bill _ _ (checks p _ (ok v hv)).2 t v
    unfold charges
    rw [restore _ _ disj t v hv,eq,Int.toNat_of_nonneg nn]

    exact Int.le_refl _

/-! ### Compilation -/

/-- The coordinates before clocks are taken. -/
def before (nd : p.pieces.flatten.Nodup) (ss : List Segment) :=
  Windows.prior p (extra p) (cables g nd ss)

theorem prior_low (nd : p.pieces.flatten.Nodup) (ss : List Segment) (tag : Tagged ss n)
    (i : Nat) (m : i ∈ (before g nd ss).map Prod.fst) : i < tickBase p := by
  change i ∈ ((corrections g nd ss ++ extra p) ++ axes p).map Prod.fst at m
  rw [List.append_assoc,List.map_append] at m
  unfold tickBase
  rcases List.mem_append.mp m with u | v
  · obtain ⟨s,ms,rfl⟩ := correction_key g nd ss i u
    exact Nat.add_lt_add_left (tag.2 s ms) _
  · have := base_low p _ v
    omega

/-- All starts are chosen from a fixed catalog. Taking the union over
all possible jobs makes the clock product independent of those jobs. -/
structure Catalog (p : Pool n h) (ss : List Segment) (base : List Wheel)
    (jobs : State → List Job) where
  ids : List Nat
  valid : ∀ i ∈ ids, Named p i
  wires : ∀ s ∈ ss, s.starts p ⊆ ids
  used : ∀ v ∈ draw base, ∀ b ∈ jobs v, b.key p ∈ ids

def catalog (p : Pool n h) (ss : List Segment) (base : List Wheel)
    (jobs : State → List Job) : Catalog p ss base jobs where
  ids := (ss.flatMap (fun s => s.starts p) ++
    (draw base).flatMap (fun v => (jobs v).map (Job.key p))).eraseDups
  valid := by
    intro i mi
    rcases List.mem_append.mp (List.mem_eraseDups.mp mi) with a | b
    · obtain ⟨s,_,m⟩ := List.mem_flatMap.mp a
      exact named_segment p s i m
    · obtain ⟨_,_,m⟩ := List.mem_flatMap.mp b
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
      exact named_job p j
  wires := fun s ms _ m => List.mem_eraseDups.mpr (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨s,ms,m⟩))
  used := fun v mv b mb => List.mem_eraseDups.mpr (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨v,mv,List.mem_map_of_mem mb⟩))

namespace Catalog

variable {base : List Wheel} {ss : List Segment} {jobs : State → List Job}
    (c : Catalog p ss base jobs)

def ticks (J : Nat) := marksFor p ++ axesOf c.ids J

theorem hit (J : Nat) (i : Nat) (mi : i ∈ c.ids) : (c.ticks J).lookup i = some J := by
  have off := mark_off (c.valid i mi)
  have no : (marksFor p).lookup i = none := List.lookup_eq_none_iff.mpr (by
    intro w mw
    exact bne_iff_ne.mpr (fun e => off (List.mem_map.mpr ⟨w,mw,e.symm⟩)))
  rw [ticks,List.lookup_append,no,lookup _ _ _ mi]
  rfl

theorem high (J : Nat) (i : Nat) (m : i ∈ (c.ticks J).map Prod.fst) :
    tickBase p ≤ i := by
  rw [ticks,List.map_append,axis_ids] at m
  rcases List.mem_append.mp m with a | b
  · exact below p i a
  · rcases c.valid i b with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;> simp only [input,target] <;> omega

theorem clocked (nd : p.pieces.flatten.Nodup) (tag : Tagged ss n)
    (J K : Nat) (bound : ∀ s ∈ ss, s.Bounded K) :
    ∀ z ∈ cables g nd ss, Windows.Clocked z (c.ticks J) J K := by
  intro z mz
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mz
  constructor
  · intro i mi mt
    have le := c.high J i mt
    have lt := tag.2 s ms
    change i ∈ s.lastCoin p :: s.scope p g at mi
    unfold Segment.lastCoin Segment.scope Segment.earlyCoin at mi
    unfold tickBase at le
    rcases List.mem_cons.mp mi with rfl | m
    · omega
    rcases List.mem_cons.mp m with rfl | f
    · omega
    have := of_decide_eq_true (List.mem_filter.mp f).2
    omega
  · intro j _ v _
    have ⟨a,b⟩ := s.assigned p (s.view p v) j
    refine ⟨?_,c.hit J _ (c.wires s ms a),c.hit J _ (c.wires s ms b),
      s.shift p _ _ _ (bound s ms)⟩
    change (s.assign p (s.view p v) j).input ≠ (s.assign p (s.view p v) j).target
    simp only [Segment.assign,input,target]
    omega

theorem windows (J K F D : Nat) (space : h*(F*D*(2*K)) ≤ J)
    (ok : ∀ v ∈ draw base, Packed (jobs v) F D n) :
    ∀ v ∈ draw base, ∀ w ∈ grid p K (jobs v), w.valid (c.ticks J) h J :=
  fun v m => grid_valid _ _ _ _ _ _ (ok v m) space _ (fun b mb => c.hit _ _ (c.used v m b mb))

def cost (J K : Nat) (v : State) :=
  omitted (grid p K (jobs (Windows.strip (c.ticks J) v))) v

theorem paid (J K : Nat) (lo : ∀ i ∈ base.map Prod.fst, i < tickBase p)
    (ok : ∀ v ∈ draw base, ∀ w ∈ grid p K (jobs v), w.valid (c.ticks J) h J)
    (v : State) (m : v ∈ draw base) (t : State) :
    c.cost J K (overlay (c.ticks J) t v) = omitted (grid p K (jobs v)) t := by
  have disj : ∀ i ∈ (c.ticks J).map Prod.fst, i ∉ base.map Prod.fst :=
    fun i a b => Nat.not_lt_of_ge (c.high J i a) (lo i b)
  rw [cost,restore _ _ disj t v m]
  exact same_omitted _ _ _ (ok v m) v t

theorem thinning_cost (hp : 0 < h) (hn : h ≤ n)
    (lo : ∀ i ∈ base.map Prod.fst, i < tickBase p)
    (J W : Nat) (budget : 10 ≤ W)
    (probes : State → List Probe)
    (ok : ∀ v ∈ draw (axesOf c.ids J ++ base), Probed n (probes v)) :
    let all := c.ticks J ++ base
    total (draw all) (fun v => (charges p probes v : Int)) ≤
      (draw all).length * ((W*(n/h) : Nat) : Int) := by
  dsimp only [ticks]
  rw [List.append_assoc]
  apply earlier _ hp hn _ _ _ ok _ budget
  intro i mi ma
  rw [List.map_append,axis_ids] at ma
  rcases List.mem_append.mp ma with a | b
  · exact mark_off (c.valid i a) mi
  · exact Nat.not_lt_of_ge (below p i mi) (lo i b)

end Catalog

def Segment.reach (s : Segment) (p : Pool n h) (g : Guide p) :=
  s.lastCoin p :: (s.scope p g ++ s.starts p)

def Segment.vertices (s : Segment) := (s.links.map Link.src) ++ [s.last]

/-- These are static size and incidence conditions, before the draws.
The support of a segment lists a start only once per potential origin,
independently of the number of potential entries in the segment. -/
structure Layout (p : Pool n h) (g : Guide p) (ss : List Segment) (K R D : Nat) : Prop where
  tagged : Tagged ss n
  orders : ∀ s ∈ ss, s.Bounded K
  bounded : ∀ s ∈ ss, s.vertices.length ≤ h
  physical : ∃ xs, List.Perm xs (List.range n) ∧ (ss.flatMap Segment.vertices).Sublist xs
  small : ∀ s ∈ ss, (s.reach p g).length ≤ R
  shared : ∀ i, ss.countP (fun s => decide (i ∈ s.reach p g)) ≤ D

private theorem capacity (nd : p.pieces.flatten.Nodup) (s : Segment) :
    (s.cable g nd).capacity = 2*s.vertices.length := by
  change s.size = _
  rw [Segment.size_eq,Segment.vertices,List.length_append,List.length_map,List.length_singleton]

private theorem no_overruns (nd : p.pieces.flatten.Nodup) (ss : List Segment) :
    ((cables g nd ss).map Cable.overrun).sum = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change ((s.cable g nd :: cables g nd ss).map Cable.overrun).sum = 0
    rw [List.map_cons,List.sum_cons,Segment.exact_size,ih]

namespace Layout

variable {g : Guide p} {ss : List Segment} {K R D : Nat}
    (l : Layout p g ss K R D)

include l

theorem count (nd : p.pieces.flatten.Nodup) :
    ((cables g nd ss).map Cable.capacity).sum ≤ 2*n := by
  have eq (xs : List Segment) : ((cables g nd xs).map Cable.capacity).sum =
      2*(xs.flatMap Segment.vertices).length := by
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      change ((s.cable g nd :: cables g nd xs).map Cable.capacity).sum = _
      rw [List.map_cons,List.sum_cons,capacity,ih,List.flatMap_cons,List.length_append,Nat.mul_add]
  obtain ⟨xs,pr,sub⟩ := l.physical
  rw [eq]
  have len := sub.length_le
  rw [pr.length_eq,List.length_range] at len
  exact Nat.mul_le_mul_left _ len

theorem size (nd : p.pieces.flatten.Nodup) :
    ∀ z ∈ cables g nd ss, z.capacity ≤ 2*h := by
  intro z mz
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp mz
  rw [capacity]
  exact Nat.mul_le_mul_left _ (l.bounded s m)

theorem inventory (nd : p.pieces.flatten.Nodup) :
    ∀ z ∈ cables g nd ss, z.inventory.length ≤ R+2*h*R := by
  intro z mz
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp mz
  have bound := l.size nd _ (List.mem_map_of_mem m)
  have short := l.small _ m
  rw [Segment.reach,List.length_cons,List.length_append] at short
  unfold Cable.inventory
  rw [List.length_append]
  apply Nat.add_le_add
  · change (s.lastCoin p :: s.scope p g).length ≤ R
    rw [List.length_cons]; omega
  · refine Nat.le_trans (length_flat _ _ R ?_) ?_
    · intro _ _
      change (s.starts p).length ≤ R
      omega
    · rw [List.length_range]
      exact Nat.mul_le_mul_right _ bound

theorem load (nd : p.pieces.flatten.Nodup) (i : Nat) :
    (cables g nd ss).countP (fun z => decide (i ∈ z.inventory)) ≤ D := by
  refine Nat.le_trans ?_ (l.shared i)
  have sub (s : Segment) : (s.cable g nd).inventory ⊆ s.reach p g := by
    intro x m
    rcases List.mem_append.mp m with a | b
    · rcases List.mem_cons.mp a with e | e
      · exact List.mem_cons.mpr (.inl e)
      · exact .tail _ (List.mem_append_left _ e)
    · obtain ⟨_,_,u⟩ := List.mem_flatMap.mp b
      exact .tail _ (List.mem_append_right _ u)
  clear l
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    change (s.cable g nd :: cables g nd ss).countP _ ≤ _
    rw [List.countP_cons,List.countP_cons]
    have := @sub s i
    simp only [decide_eq_true_eq]
    split <;> split <;> first | omega | exact False.elim (by solve_by_elim)

end Layout

def copies (nd : p.pieces.flatten.Nodup) (ss : List Segment) (jobs : State → List Job)
    (J : Nat) :=
  let c := catalog p ss (before g nd ss) jobs
  (draw (c.ticks J ++ (corrections g nd ss ++ extra p))).length

theorem copies_pos (nd : p.pieces.flatten.Nodup) (ss : List Segment) (jobs : State → List Job)
    (J : Nat) (jp : 0 < J) (hp : 0 < h) : 0 < copies g nd ss jobs J := by
  have extraPos : 0 < (draw (extra p)).length := by
    apply draw_positive
    intro w mw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mw
    exact Nat.zero_lt_succ _
  have free := Windows.admissible p hp _ (separated p) nd _ (forced g nd ss)
  have corr : 0 < (draw (corrections g nd ss)).length :=
    Windows.positive _ _ (base_pos p hp) free
  let c := catalog p ss (before g nd ss) jobs
  have tick : 0 < (draw (c.ticks J)).length := by
    apply draw_positive
    intro w mw
    rcases List.mem_append.mp mw with a | b
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      exact hp
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
      exact jp
  change 0 < (draw (c.ticks J ++ (corrections g nd ss ++ extra p))).length
  rw [product_size,product_size]
  exact Nat.mul_pos tick (Nat.mul_pos corr extraPos)

/-- Number of ticks chosen before any of the parity, correction,
or marking choices. -/
def span (h K F U : Nat) := h*K + h*(F*U*(2*K)) + 1

/-- All two-sided omission charges, the forced-direction bound,
local cell estimates and the clock axes are generated here. Inputs
still required are physical segment and graph neighborhoods, the
paired boundary ports, the jobs with their touched pieces, and the
target continuations after starting ticks have been assigned. -/
def assemble (nd : p.pieces.flatten.Nodup) (ss : List Segment)
    (hp : 0 < h) (hn : h ≤ n)
    (K R D F U W : Nat) (budget : 10 ≤ W)
    (layout : Layout p g ss K R D)
    (rows missing : List Port)
    (paired : (ss.flatMap (fun s => [s.a,s.b])).Perm
      ((rows.flatMap (fun x => [x,x.flip])) ++ missing))
    (few : missing.length ≤ W*(n/h))
    (keys : List Balance.Key) (unique : keys.Nodup)
    (jobs : State → List Job)
    (packed : ∀ v ∈ draw (before g nd ss), Packed (jobs v) F U n)
    (probes : State → List Probe)
    (probed : let base := before g nd ss
      let c := catalog p ss base jobs
      ∀ v ∈ draw (axesOf c.ids (span h K F U) ++ base), Probed n (probes v)) :
    let J := span h K F U
    Assembly.Clocks p (copies g nd ss jobs J) (16+W)
      ((R+2*h*R)*(2*h*D)) (board J K keys).length := by
  intro J
  let base := before g nd ss
  let c := catalog p ss base jobs
  have room : h*K ≤ J := by unfold J span; omega
  have pos : 0 < J := by unfold J span; omega
  have space : h*(F*U*(2*K)) ≤ J := by unfold J span; omega
  have valid := c.windows J K F U space packed
  have low := prior_low g nd ss layout.tagged
  refine Windows.assemble p hp _ (separated p) nd (cables g nd ss)
    (forced g nd ss) (base_pos p hp) (distinct g nd ss layout.tagged)
    (fresh g nd ss) rows missing ?_ keys unique W ?_ ?_ hn (c.ticks J) J K
    (R+2*h*R) (2*h) D pos room (layout.count nd) (layout.inventory nd) (layout.size nd)
    (layout.load nd) (c.clocked g nd layout.tagged J K layout.orders)
    (c.cost J K) (charges p probes) (fun v => grid p K (jobs v))
    valid (fun v m => grid_weight _ _ _ _ _ (packed v m))
    (fun v mv t _ => Nat.le_of_eq (c.paid _ _ low valid v mv t))
    (c.thinning_cost hp hn low J W budget probes probed)
  · rw [cables,List.flatMap_map,List.flatMap_map]
    exact paired
  · rw [no_overruns]
    simpa using few
  · intro z mz
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mz
    exact Segment.fits g s nd _

end BurntLimit.Timing
