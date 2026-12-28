import rate.Ordinary
import rate.LocalInput

/-!
When a blocked row is chosen, there is no remaining source. Every
pending row then receives exactly one arc and sends exactly one arc
to a pending row. Consequently the blocking predecessor is the very
one whose rank was tested by the local policy.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Incidences Assembly Phases Wiring Dependencies ComponentOrder
open scoped Classical

variable {g : Trimming.Graph} {vs rest kept : List Nat} {x y z i j k h : Nat}
    {a b : Trimming.Arc}

theorem incoming_of_blocked (none : ¬∃ w ∈ vs, Free g vs w) (pending : y ∈ vs) :
    ∃ w ∈ vs, ∃ a, g w = some a ∧ a.dst = y := by
  apply Classical.byContradiction
  intro no
  exact none ⟨y,pending,fun w m a e eq => no ⟨w,m,a,e,eq⟩⟩

/-- Deleting any one pending row leaves at least one pending destination
without a predecessor. The deleted row must be its unique predecessor. -/
theorem successor_of_blocked (nd : vs.Nodup)
    (none : ¬∃ w ∈ vs, Free g vs w) (pending : y ∈ vs) :
    ∃ a, g y = some a ∧ a.dst ∈ vs ∧
      ∀ w ∈ vs, ∀ b, g w = some b → b.dst = a.dst → w = y := by
  let targets := (vs.erase y).filterMap fun j => (g j).map Trimming.Arc.dst
  obtain ⟨v,mv,miss⟩ : ∃ v ∈ vs, v ∉ targets := by
    apply Classical.byContradiction
    intro no
    have sub : vs ⊆ targets := fun z mz => Classical.byContradiction (fun h => no ⟨z,mz,h⟩)
    have small := Nat.le_trans (subset_length nd sub) (List.length_filterMap_le _ _)
    rw [List.length_erase_of_mem pending] at small
    have pos := List.length_pos_of_mem pending
    omega
  have only (w) (m : w ∈ vs) (b : Trimming.Arc) (hit : g w = some b) (eq : b.dst = v) :
      w = y := by
    apply Classical.byContradiction
    intro diff
    exact miss (List.mem_filterMap.mpr ⟨w,(List.mem_erase_of_ne diff).mpr m,by simp [hit,eq]⟩)
  obtain ⟨w,mw,a,edge,dst⟩ := incoming_of_blocked none mv
  obtain rfl := only w mw a edge dst
  exact ⟨a,edge,dst.symm ▸ mv,fun u m b e f => only _ m _ e (f.trans dst)⟩

variable {f : Nat → Nat}

theorem cycle_rank (chosen : ComponentOrder.Ranked g f (z::rest)) (nd : (z::rest).Nodup)
    (pending : y ∈ z::rest) (hit : g y = some a) (dst : a.dst = z) :
    (¬∃ v ∈ z::rest, Free g (z::rest) v) ∧ f y ≤ f z ∧
    ∃ next, g z = some next ∧ (next.dst = z ∨ rest.head? = some next.dst) := by
  have blocked : ¬Free g (z::rest) z := fun free => free y pending a hit dst
  have cycle := chosen.greedy.cycle_step nd blocked
  cases chosen with
  | next ready _ =>
    obtain ⟨none,u,mu,b,e,eq,le⟩ := ready.resolve_left blocked
    obtain ⟨c,m,_,unique⟩ := successor_of_blocked nd none pending
    obtain rfl := Option.some.inj (hit.symm.trans m)
    have same := unique u mu b e (eq.trans dst.symm)
    exact ⟨none,same ▸ le,cycle⟩

variable {xs ys : Word}
    (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (hh : 4 ≤ h)
    (sys : Schedule.System xs ys h) (test : ComponentOrder.Test)

local notation "D" => Reassembly.readout xs ys sys.past
local notation "A" => Dependencies.input xs ys sys.past D
local notation "R" => Dependencies.direction xs ys sys.past D

theorem suffix_ranked (order : AdmissibleOrder sys test)
    (suffix : (choose test (view A sys.pool kept z)).rows.drop k = z::rest) :
    ComponentOrder.Ranked (sys.pool.graph kept) (rank A) (z::rest) ∧ (z::rest).Nodup := by
  let d := view A sys.pool kept z
  have chosen : ComponentOrder.Ranked (sys.pool.graph kept) (rank A) (choose test d).rows := by
    apply (order d).transfer
    intro y m
    exact if_pos ((choose test d).perm.subset m)
  rw [← suffix]
  exact ⟨chosen.suffix k,(List.drop_sublist _ _).nodup
    ((choose test d).perm.symm.nodup (List.filter_sublist.nodup List.nodup_range))⟩

private theorem route_head {board : Board} {n : Nat}
    (walk : Route board kept x y n) (existsPrev : ∃ t, Next board kept t x) :
    ∃ t, Next board kept t y := by
  induction walk with
  | done => exact existsPrev
  | step edge _ ih => exact ih ⟨_,_,edge⟩

private theorem terminal_head {board : Board} (pos : 0 < h)
    (sound : Sound board kept h) (sender : Edge board kept x i y) :
    ∃ t, Next board kept t (Dependencies.last board kept x) := by
  obtain ⟨term,n,path⟩ := stops pos sound x
  generalize Dependencies.last board kept x = endAt at term path ⊢
  cases path with
  | done => exact (term ⟨_,_,sender⟩).elim
  | step e rest => exact route_head rest ⟨_,_,e⟩

include vx vy labels hh in
theorem blocked_head
    (ok : Admissible xs ys (Reassembly.readout xs ys) h sys.past sys.bad sys.pieces kept)
    (none : ¬∃ w ∈ vs, Free (sys.pool.graph kept) vs w) (pending : y ∈ vs) :
    ∃ t, Next A kept t y := by
  obtain ⟨w,_,a,hit,dst⟩ := incoming_of_blocked none pending
  rw [sys.pre.graph] at hit
  obtain ⟨sender,block,eq⟩ := Dependencies.edge hit
  obtain ⟨u,edge⟩ := sender_edge vx vy labels ok block.picked block.loc
  rw [← dst,eq]
  exact terminal_head (show 0 < h by omega)
    (sound_input vx vy labels ok (Reassembly.positioned vy _ _)) edge

include vx vy labels in
theorem blocked_cycle (order : AdmissibleOrder sys test)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h sys.past sys.bad sys.pieces kept)
    (suffix : (choose test (view A sys.pool kept z)).rows.drop k = z::rest)
    (block : Dependencies.Blocks A sys.pieces R kept y x i)
    (stop : Dependencies.last A kept x = z) (pending : y ∈ z::rest) :
    (¬∃ v ∈ z::rest, Free (sys.pool.graph kept) (z::rest) v) ∧
    rank A y ≤ rank A z ∧ ∃ next, sys.pool.graph kept z = some next ∧
      (next.dst = z ∨ rest.head? = some next.dst) := by
  have sound : Sound A kept h := sound_input vx vy labels ok (Reassembly.positioned vy _ _)
  have sep : Dependencies.Separated A sys.pieces kept := ⟨ok.partition.symm,ok.spacing⟩
  have align := aligned (Reassembly.coherent vy ok.trace sys.pieces)
  obtain ⟨arc,hit,dst,_⟩ := Dependencies.complete sound sep align block
  obtain ⟨chosen,nd⟩ := suffix_ranked sys test order suffix
  apply cycle_rank (a := arc) chosen nd pending _ (dst.trans stop)
  rw [sys.pre.graph]
  exact hit

include vx vy labels hh in
/-- An outstanding blocker of the chosen row is exceptional. In
particular, its terminal receives a selected label on its far side and
the two facing cuts are pure, even after pruning. -/
theorem break_cycle (order : AdmissibleOrder sys test)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h sys.past sys.bad sys.pieces kept)
    (suffix : (choose test (view A sys.pool kept z)).rows.drop k = z::rest)
    (block : Dependencies.Blocks A sys.pieces R kept y x i)
    (stop : Dependencies.last A kept x = z) (pending : y ∈ z::rest) :
    (¬∃ v ∈ z::rest, Free (sys.pool.graph kept) (z::rest) v) ∧
    rank A y ≤ rank A z ∧ ¬Head A x ∧ ¬Has A y ∧
    Dependencies.side xs ys sys.past y (!(R x)) = none ∧
    ∃ j ∈ kept, At A y (headSlot D j) ∧
      Dependencies.side xs ys sys.past y (R x) = some (headSlot D j) := by
  obtain ⟨none,le,_⟩ := blocked_cycle vx vy labels sys test order ok suffix block stop pending
  obtain ⟨_,j,sel,_,head⟩ := blocked_head vx vy labels hh sys ok none pending
  obtain ⟨pure,single,off,away⟩ := exceptional vx vy labels (by omega) ok block sel head
    (by rwa [stop])
  exact ⟨none,le,pure,single,off,j,sel,head,away⟩

include vx vy labels in
/-- Each row at a cycle step has at most one blocked sender. This
applies simultaneously to the other pending rows of the component. -/
theorem only_blocked
    (ok : Admissible xs ys (Reassembly.readout xs ys) h sys.past sys.bad sys.pieces kept)
    (nd : vs.Nodup) (none : ¬∃ w ∈ vs, Free (sys.pool.graph kept) vs w)
    {x' y' : Nat}
    (first : Dependencies.Blocks A sys.pieces R kept y x i)
    (second : Dependencies.Blocks A sys.pieces R kept y' x' j)
    (same : Dependencies.last A kept x = Dependencies.last A kept x')
    (m : y ∈ vs) (n : y' ∈ vs) :
    y = y' ∧ x = x' ∧ i = j := by
  have sound : Sound A kept h := sound_input vx vy labels ok (Reassembly.positioned vy _ _)
  have sep : Dependencies.Separated A sys.pieces kept := ⟨ok.partition.symm,ok.spacing⟩
  have align := aligned (Reassembly.coherent vy ok.trace sys.pieces)
  obtain ⟨a,ma,da,_⟩ := Dependencies.complete sound sep align first
  obtain ⟨b,mb,db,_⟩ := Dependencies.complete sound sep align second
  obtain ⟨c,mc,_,unique⟩ := successor_of_blocked nd none n
  rw [sys.pre.graph] at mc unique
  obtain rfl := Option.some.inj (mb.symm.trans mc)
  have eq := unique y m a ma (da.trans (same.trans db.symm))
  subst y'
  exact ⟨rfl,Dependencies.functional sound sep align first second⟩

end BurntLimit.Rate.Input
