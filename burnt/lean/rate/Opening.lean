import rate.Gates

/-!
Start with the exact layer of all signed orders used by resetLayer.
Two layers can disagree on the point attached to a non-candidate.
Pulling a gate back only needs compatible ledgers on actual input states.
-/
namespace BurntLimit.Rate.Register
open Centers.Projection Batching Tally Ledger Incidences Splices Payment Runs Runs.Receipt Boxes

variable {P X Q : Layer} {n k r j m a q g h : Nat}

structure Included (X P : Layer) : Prop where
  size : X.size = P.size
  mem : X.states ⊆ P.states
  point : ∀ s ∈ X.states, (X.atState s).stack = (P.atState s).stack
  visits : ∀ s ∈ X.states, (X.atState s).visits = (P.atState s).visits
  cuts : ∀ s ∈ X.states, (X.atState s).cuts.Perm (P.atState s).cuts
  made : ∀ s ∈ X.states, (X.atState s).made.Perm (P.atState s).made

namespace Included
variable (I : Included X P)

def table (T : Receipt.Table P Q) : Receipt.Table X Q where
  out := T.out
  row := T.row
  width := T.width
  owner := T.owner
  cutID := T.cutID
  anchors := T.anchors
  determined := by
    intro s ms t mt eq h
    rw [I.point s ms,I.point t mt] at h
    exact T.determined s (I.mem ms) t (I.mem mt) eq h

def stage (f : Stage k P.size r) : Stage k X.size r := ⟨f.pool,f.slot⟩

def view {f : Stage k P.size r} {s : Snapshot} (ms : s ∈ X.states)
    (u : View (P := P) f s) : View (P := X) (stage (X := X) f) s where
  action := u.action
  out := u.out
  row := u.row
  data := u.data
  pieces := u.pieces
  face := u.face
  seen := by rw [I.point _ ms];exact u.seen
  ready := u.ready

def pull (G : Gate n k r m a q P Q) : Gate n k r m a q X Q where
  count := by rw [I.size]; exact G.count
  size := G.size
  table := I.table G.table
  stage := stage G.stage
  view := fun s ms => I.view ms (G.view s (I.mem ms))
  fixed := fun s ms => G.fixed _ (I.mem ms)
  pool := fun s ms => G.pool _ (I.mem ms)
  distinct := fun s ms => G.distinct _ (I.mem ms)
  valid := fun s ms => by rw [I.point _ ms];exact G.valid _ (I.mem ms)
  names := fun s ms => G.names _ (I.mem ms)
  recover := fun s ms => G.recover _ (I.mem ms)
  register := by
    intro s ms xs len nd sub bands us vs vis perm size batch inv ready exists'
    have eq := I.point _ ms
    unfold ready PreparedBands at *
    rw [eq] at vis exists' ⊢
    obtain ⟨is,prep,start,run⟩ := G.register _ (I.mem ms) xs len nd sub us vs vis perm size
      batch inv exists'
    refine ⟨is,prep,start,?_⟩
    intro dst log
    obtain ⟨t,up⟩ := run dst log
    refine ⟨t,up.mem,up.word,up.anchors,up.earlier,?_,?_,?_⟩
    · exact (I.visits _ ms).trans up.steps
    · exact (I.cuts _ ms).trans up.opened
    · exact (I.made _ ms).trans up.installed

include I in
theorem pull_round (live : 0 < m)
    (plan : Round n k h r a m P Q) : Round n k h r a m X Q := by
  cases plan with
  | tail small sweep =>
    cases sweep with
    | nil => contradiction
    | cons first next => exact .tail small (.cons (I.pull first) next)
  | batch full G rank next =>
    refine .batch full (I.pull G) ?_ next
    intro s ms
    have old := rank _ (I.mem ms)
    change Ranked (Included.stage G.stage) _ _
    simpa only [Ranked,Included.stage,I.size] using old

end Included
namespace Book
variable (B : Book)

def start := Runs.initial B.origin ((B.ids.map B.row).flatten.length+B.later)
  (B.opened B.ids ++ B.cuts) (B.created B.ids ++ B.made)

theorem initial (ok : B.Fits [] B.origin) :
    Included B.start (B.layer B.origin.length B.ids.length) := by
  have zero : B.pending [] = B.ids := by simp [pending]
  have first : B.pieces [] = B.origin := if_pos ⟨rfl,ok⟩
  have point (s : Snapshot) (ms : s ∈ B.start.states) :
      B.start.atState s = (B.layer B.origin.length B.ids.length).atState s := by
    have d := (mem_initial.mp ms).1
    change _ = (⟨(arrange (B.pieces s.done) s).flatten,
      ((B.pending s.done).map B.row).flatten.length+B.later,
      B.opened (B.pending s.done) ++ B.cuts,B.created (B.pending s.done) ++ B.made⟩ : Point)
    rw [d,first,zero]
    rfl
  refine ⟨rfl,?_,fun s ms => by rw [point s ms],fun s ms => by rw [point s ms],
    fun s ms => by rw [point s ms],fun s ms => by rw [point s ms]⟩
  intro s ms
  obtain ⟨d,u,v⟩ := mem_initial.mp ms
  apply B.member.mpr
  rw [d,first]
  refine ⟨List.nil_sublist _,⟨by rw [zero],?_,?_⟩,u,v⟩
  · rw [first];exact ok
  · rw [first]

theorem completed {s : Snapshot} (ms : s ∈ (B.layer j 0).states) :
    s.done = B.ids := by
  obtain ⟨sub,ok,_⟩ := B.member.mp ms
  have empty := List.eq_nil_of_length_eq_zero ok.1
  have all : B.ids ⊆ s.done := by
    intro i m
    apply Classical.byContradiction
    intro miss
    have : i ∈ B.pending s.done := List.mem_filter.mpr ⟨m,decide_eq_true miss⟩
    rw [empty] at this
    contradiction
  exact sub.eq_of_length_le (Tiles.Branches.length_le B.once all)

theorem registered (member : ∃ s, s ∈ (B.layer j 0).states) :
    Scan.Pieces (B.pieces B.ids) ∧ Scan.Registered (B.layer j 0) (B.pieces B.ids) B.ids := by
  obtain ⟨s,ms⟩ := member
  have ok := (B.member.mp ms).2.1
  rw [B.completed ms] at ok
  refine ⟨ok.2.1.1,ok.2.2.symm,?_⟩
  intro t mt
  have d := B.completed mt
  obtain ⟨_,_,u,v⟩ := B.member.mp mt
  rw [d] at u v
  refine ⟨d,u,v,?_⟩
  change (arrange (B.pieces t.done) t).flatten = _
  rw [d]

end Book

end BurntLimit.Rate.Register
