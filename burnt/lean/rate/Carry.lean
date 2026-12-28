import rate.Opening

/-!
Carry the already completed row identifiers through a fresh subround.
Every packet receipt recovers its earlier processed set by deleting
the selected identifiers. Since the old prefix is disjoint from the
current indices, it is retained literally by that deletion.
-/
namespace BurntLimit.Rate.Register.Carry
open Centers.Projection Batching Tally Ledger Incidences Splices Payment Runs Runs.Receipt Boxes

variable {P Q : Layer} {n k r j m a q g h : Nat} {s : Snapshot} (H : List Nat)

def extend (s : Snapshot) : Snapshot := {s with done := H ++ s.done}
def peel (s : Snapshot) : Snapshot := {s with done := s.done.drop H.length}

@[simp] theorem cancel (s : Snapshot) : peel H (extend H s) = s := by
  simp [peel,extend]

def layer (P : Layer) : Layer where
  size := P.size
  states := P.states.map (extend H)
  atState s := P.atState (peel H s)
  distinct := List.pairwise_map.mpr (P.distinct.imp (by
    intro x y ne eq
    exact ne (by simpa using congrArg (peel H) eq)))

theorem member (m : s ∈ (layer H P).states) :
    peel H s ∈ P.states ∧ s.done = H ++ (peel H s).done := by
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  rw [cancel]
  exact ⟨mx,rfl⟩

def table (T : Receipt.Table P Q) : Receipt.Table (layer H P) (layer H Q) where
  out := T.out
  row := T.row
  width := T.width
  owner := T.owner
  cutID := T.cutID
  anchors t := T.anchors (peel H t)
  determined := by
    intro s ms t mt eq h
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ms
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mt
    change (P.atState (peel H (extend H x))).stack = (P.atState (peel H (extend H y))).stack at h
    rw [cancel,cancel] at h
    exact congrArg _ (T.determined x mx y my (List.append_cancel_left eq) h)

def stage (f : Stage k j r) : Stage k j r where
  pool d := f.pool (d.drop H.length)
  slot d := f.slot (d.drop H.length)

def view {f : Stage k P.size r} {s : Snapshot} (u : View (P := P) f (peel H s)) :
    View (P := layer H P) (stage H f) s where
  action := u.action
  out := u.out
  row := u.row
  data := u.data
  pieces := u.pieces
  face := u.face
  seen := u.seen
  ready := u.ready

def lift (G : Gate n k r m a q P Q)
    (fresh : ∀ s ∈ P.states, ∀ i ∈ G.stage.pool s.done, i ∉ H) :
    Gate n k r m a q (layer H P) (layer H Q) where
  count := G.count
  size := G.size
  table := table H G.table
  stage := stage H G.stage
  view := fun s ms => view H (G.view _ (member H ms).1)
  fixed := fun _ ms => G.fixed _ (member H ms).1
  pool := fun _ ms => G.pool _ (member H ms).1
  distinct := fun _ ms => G.distinct _ (member H ms).1
  valid := fun _ ms => G.valid _ (member H ms).1
  names := fun _ ms => G.names _ (member H ms).1
  recover := fun _ ms => G.recover _ (member H ms).1
  register := by
    intro s ms xs len nd sub bands us vs vis perm size batch inv ready exists'
    obtain ⟨old,d⟩ := member H ms
    obtain ⟨is,prep,start,run⟩ := G.register _ old xs len nd sub us vs vis perm size batch inv exists'
    refine ⟨is,prep,start,?_⟩
    intro dst log
    obtain ⟨t,up⟩ := run dst log
    have unchanged : H.filter (fun i => decide (i ∉ xs)) = H := by
      exact List.filter_eq_self.mpr fun i hi => decide_eq_true (fun hit => fresh _ old _ (sub hit) hi)
    refine ⟨extend H t,List.mem_map_of_mem up.mem,?_,?_,?_,?_,?_,?_⟩
    · simpa only [layer,cancel] using up.word
    · simpa only [table,cancel] using up.anchors
    · change s.done = (H ++ t.done).filter _
      rw [List.filter_append,unchanged,← up.earlier]
      exact d
    · simpa only [layer,cancel,table,Receipt.Table.Visits] using up.steps
    · simpa only [layer,cancel,table] using up.opened
    · simpa only [layer,cancel,table] using up.installed

variable {B : Book}

def Scheduled (B : Book) (k : Nat) := (H ++ B.ids).Sublist (List.range k)

theorem fresh (ok : Scheduled H B k) (s : Snapshot) (i : Nat) (m : i ∈ B.pending s.done) : i ∉ H :=
  fun hit => (List.nodup_append.mp (ok.nodup List.nodup_range)).2.2 i hit i
    (List.mem_filter.mp m).1 rfl

theorem ranked (ok : Scheduled H B k) (E : B.Exhibit k j m)
    (ms : s ∈ (layer H (B.layer j m)).states) :
    Ranked (stage H E.stage) m s := by
  obtain ⟨hit,d⟩ := member H ms
  have sub := (B.member.mp hit).1
  refine ⟨?_,(E.ranked hit).2⟩
  rw [d]
  exact (sub.append_left _).trans ok

theorem sweep (ok : Scheduled H B k) (D : B.Displays k j m) (size : j+m ≤ n) :
    Sweep n k B.arity m (layer H (B.layer j m)) (layer H (B.layer (j+m) 0)) := by
  induction m generalizing j with
  | zero => exact .nil size
  | succ m ih =>
    obtain ⟨E⟩ := D 0 (by omega)
    rw [show j+(m+1) = j+1+m by omega]
    exact .cons (lift H (E.gate 1 _ (by omega)) (fun s _ => fresh H ok s))
      (ih (D.later (a := 1) (by omega)) (by omega))

theorem round (ok : Scheduled H B k) (D : B.Displays k j m) (size : j+m ≤ n)
    (room : Room n k h B.arity a g) :
    Round n k h B.arity a m (layer H (B.layer j m)) (layer H (B.layer (j+m) 0)) := by
  induction m using Nat.strongRecOn generalizing j with
  | ind m ih =>
    by_cases small : m*period h ≤ k
    · exact .tail small (sweep H ok D size)
    have large := Nat.lt_of_not_ge small
    have := (room.fit large).1
    have := room.copies
    obtain ⟨E⟩ := D 0 (by omega)
    rw [show j+m = j+a+(m-a) by omega]
    exact .batch large (lift H (E.gate a _ (by omega)) (fun s _ => fresh H ok s))
      (fun _ ms => ranked H ok E ms)
      (ih (m-a) (by omega) (D.later (a := a) (by omega)) (by omega))

theorem include_layer {X : Layer} (I : Included X P) :
    Included (layer H X) (layer H P) where
  size := I.size
  mem := List.map_subset _ I.mem
  point := fun _ ms => I.point _ (member H ms).1
  visits := fun _ ms => I.visits _ (member H ms).1
  cuts := fun _ ms => I.cuts _ (member H ms).1
  made := fun _ ms => I.made _ (member H ms).1

@[simp] theorem empty (P : Layer) : layer [] P = P := by
  have same : extend [] = id := by funext s; rfl
  have left : peel [] = id := by funext s; rfl
  simp [layer,same,left]

theorem final_registered (exists' : ∃ s, s ∈ (layer H (B.layer j 0)).states) :
    Scan.Pieces (B.pieces B.ids) ∧
      Scan.Registered (layer H (B.layer j 0)) (B.pieces B.ids) (H ++ B.ids) := by
  obtain ⟨s,m⟩ := exists'
  obtain ⟨p,size,order⟩ := B.registered ⟨_,(member H m).1⟩
  refine ⟨p,size,?_⟩
  intro t mt
  obtain ⟨hit,d⟩ := member H mt
  obtain ⟨done,neg,ord,eq⟩ := order _ hit
  exact ⟨d.trans (congrArg (H ++ ·) done),neg,ord,eq⟩

end BurntLimit.Rate.Register.Carry
