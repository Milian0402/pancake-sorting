import rate.Carry
import rate.Packets

/-!
Glue canonical subrounds together. At each change of book the input
uses the previous final list of pieces and carries forward all earlier
row identifiers. Only the two residual ledgers may be reordered.
-/
namespace BurntLimit.Rate.Register
open Centers.Projection Batching Tally Ledger Incidences Splices Payment Runs Runs.Receipt Boxes

variable {P X Y Q : Layer} {n k r j m a q g h t : Nat} {s : Snapshot} {H : List Nat}
    {B C : Book} {p : Point}

theorem Included.trans (I : Included X P) (J : Included P Q) : Included X Q where
  size := I.size.trans J.size
  mem := List.Subset.trans I.mem J.mem
  point := fun _ ms => (I.point _ ms).trans (J.point _ (I.mem ms))
  visits := fun _ ms => (I.visits _ ms).trans (J.visits _ (I.mem ms))
  cuts := fun _ ms => (I.cuts _ ms).trans (J.cuts _ (I.mem ms))
  made := fun _ ms => (I.made _ ms).trans (J.made _ (I.mem ms))

/-- The order in the unpaid ledger need not be the same as the order
in the current subround. -/
structure Due (B : Book) (visits : Nat) (cuts made : Edges) : Prop where
  time : visits = (B.ids.map B.row).flatten.length+B.later
  openCuts : cuts.Perm (B.opened B.ids ++ B.cuts)
  contacts : made.Perm (B.created B.ids ++ B.made)

theorem reset (owed : Due B p.visits p.cuts p.made) :
    Included (resetLayer p B.origin) (Carry.layer [] B.start) := by
  rw [Carry.empty]
  exact ⟨rfl,fun _ m => m,fun _ _ => rfl,fun _ _ => owed.time,
    fun _ _ => owed.openCuts,fun _ _ => owed.contacts⟩

noncomputable def finish (H : List Nat) (B : Book) :=
  Carry.layer H (B.layer (B.origin.length + B.ids.length) 0)

/-- Static data for one nonempty subround. -/
structure Presented (n k r : Nat) (H : List Nat) (B : Book) : Prop where
  live : 0 < B.ids.length
  arity : B.arity = r
  order : Carry.Scheduled H B k
  bound : B.origin.length + B.ids.length ≤ n
  first : B.Fits [] B.origin
  displays : B.Displays k B.origin.length B.ids.length

theorem Presented.round (part : Presented n k r H B)
    (room : Room n k h r a g) (src : Included P (Carry.layer H B.start)) :
    Round n k h r a B.ids.length P (finish H B) := by
  rw [← part.arity] at room ⊢
  have act := Carry.round H part.order part.displays part.bound room
  exact (src.trans (Carry.include_layer H (B.initial part.first))).pull_round part.live act

theorem Presented.sweep (part : Presented n k r H B)
    (src : Included P (Carry.layer H B.start)) :
    Sweep n k r B.ids.length P (finish H B) := by
  rw [← part.arity]
  have move := Carry.sweep H part.order part.displays part.bound
  have prior := src.trans (Carry.include_layer H (B.initial part.first))
  have lift {m : Nat} {U V : Layer} (incl : Included P U)
      (live : 0 < m) (run : Sweep n k B.arity m U V) : Sweep n k B.arity m P V := by
    cases run with
    | nil => contradiction
    | cons first next => exact .cons (incl.pull first) next
  exact lift prior part.live move

theorem Presented.nonempty (part : Presented n k r H B) :
    ∃ s, s ∈ (finish H B).states := by
  let P := Carry.layer H B.start
  have incl : Included P P := ⟨rfl,fun _ m => m,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => .refl _,fun _ _ => .refl _⟩
  obtain ⟨s,d,u,v,_⟩ := signed_order [] part.first.1 (List.Perm.refl _)
  have old : s ∈ B.start.states := mem_initial.mpr ⟨d,u,v⟩
  have ms : Carry.extend H s ∈ P.states := List.mem_map_of_mem old
  obtain ⟨t,mt,_⟩ := (part.sweep incl).exists_play ms
  exact ⟨t,mt⟩

structure Follows (B C : Book) : Prop where
  pieces : C.origin = B.pieces B.ids
  owed : Due C B.later B.cuts B.made

theorem Follows.bridge (f : Follows B C) (part : Presented n k r H B) :
    Included (finish H B) (Carry.layer (H ++ B.ids) C.start) := by
  have final (s : Snapshot) (m : s ∈ (finish H B).states) :
      s.done = H ++ B.ids ∧ (finish H B).atState s =
        ⟨(arrange C.origin s).flatten,B.later,B.cuts,B.made⟩ := by
    obtain ⟨ms,eq⟩ := Carry.member H m
    have d := B.completed ms
    have no := List.eq_nil_of_length_eq_zero (B.member.mp ms).2.1.1
    refine ⟨eq.trans (congrArg (H ++ ·) d),?_⟩
    let x := Carry.peel H s
    change (⟨(arrange (B.pieces x.done) x).flatten,
      ((B.pending x.done).map B.row).flatten.length+B.later,
      B.opened (B.pending x.done) ++ B.cuts,B.created (B.pending x.done) ++ B.made⟩ : Point) = _
    change B.pending x.done = [] at no
    change x.done = B.ids at d
    rw [no,d,← f.pieces]
    simp only [List.map_nil,List.flatten_nil,List.length_nil,Nat.zero_add,Book.opened,
      Book.created,List.flatMap_nil,List.nil_append]
    rfl
  have count : C.origin.length = B.origin.length + B.ids.length := by
    rw [f.pieces]
    exact (Carry.final_registered H part.nonempty).2.1.symm
  refine ⟨count.symm,?_,?_,?_,?_,?_⟩
  · intro s m
    obtain ⟨ms,_⟩ := Carry.member H m
    obtain ⟨_,_,u,v⟩ := B.member.mp ms
    rw [B.completed ms,← f.pieces] at u v
    refine List.mem_map.mpr ⟨⟨[],s.neg,s.order⟩,mem_initial.mpr ⟨rfl,u,v⟩,?_⟩
    have done := (final _ m).1
    cases s
    simp only [Carry.extend,List.append_nil,Snapshot.mk.injEq]
    exact ⟨done.symm,trivial,trivial⟩
  · intro s m
    rw [(final _ m).2]
    rfl
  · intro s m
    rw [(final _ m).2]
    exact f.owed.time
  · intro s m
    rw [(final _ m).2]
    exact f.owed.openCuts
  · intro s m
    rw [(final _ m).2]
    exact f.owed.contacts

/-- Only presentations of static subsets and adjacent-book identities
are required. The history grows in index order across every handoff. -/
inductive Series (n k r : Nat) : List Nat → Book → Nat → Nat → Layer → Prop
  | last {H : List Nat} {B : Book} : Presented n k r H B →
      Series n k r H B 1 B.ids.length (finish H B)
  | more {H : List Nat} {B C : Book} {t m : Nat} {Q : Layer} : Presented n k r H B → Follows B C →
      Series n k r (H ++ B.ids) C t m Q →
      Series n k r H B (t+1) (B.ids.length+m) Q

theorem Series.session (plan : Series n k r H B t m Q) (room : Room n k h r a g)
    (src : Included P (Carry.layer H B.start)) :
    Session n k h r a t m P Q := by
  induction plan generalizing P with
  | last part => exact .cons (part.round room src) .nil
  | more part bridge _ next => exact .cons (part.round room src) (next (bridge.bridge part))

theorem Series.bound (plan : Series n k r H B t m Q) : Q.size ≤ n := by
  induction plan with
  | last part => exact part.bound
  | more _ _ _ ih => exact ih

theorem Series.start (plan : Series n k r [] B t m Q) (room : Room n k h r a g)
    (owed : Due B p.visits p.cuts p.made) :
    Session n k h r a t m (resetLayer p B.origin) Q :=
  plan.session room (reset owed)

theorem Series.registered (plan : Series n k r H B t m Q) :
    ∃ ps done, Scan.Pieces ps ∧ Scan.Registered Q ps done := by
  induction plan with
  | last part => exact ⟨_,_,Carry.final_registered _ part.nonempty⟩
  | more _ _ _ ih => exact ih

/-- For a small group no arrangement is needed to enter the layer. The
identity order is present with the exact input ledger. -/
theorem Presented.small (part : Presented n k r [] B) (count : B.ids.length = k)
    (flat : B.origin.flatten = p.stack) (owed : Due B p.visits p.cuts p.made) :
    ∃ s ∈ (resetLayer p B.origin).states, (resetLayer p B.origin).atState s = p ∧
      Sweep n k r k (resetLayer p B.origin) (finish [] B) := by
  obtain ⟨s,d,u,v,eq⟩ := signed_order [] part.first.1 (List.Perm.refl _)
  have run := part.sweep (reset owed)
  rw [count] at run
  refine ⟨s,mem_initial.mpr ⟨d,u,v⟩,?_,run⟩
  change (⟨(arrange B.origin s).flatten,p.visits,p.cuts,p.made⟩ : Point) = p
  rw [eq,flat]

/-- At the final layer all signed orders are on one common list of
pieces. Only the local restoration of the good-boundary invariant is
needed to apply the actual exposure scan. -/
theorem Series.exposes {accept : Point → Prop} (plan : Series n k r [] B t k Q)
    (F : Scan.Ground) (seed : Scan.Links) (g : Nat)
    (safe : F.Safe g seed)
    (free : ∀ ps d, Scan.Pieces ps → Scan.Registered Q ps d →
      (ps.flatMap Scan.exposed ++ Scan.ports seed).Nodup)
    (keep : ∀ ps d, Scan.Pieces ps → Scan.Registered Q ps d →
      ∀ x ∈ Q.states, ∀ good : Scan.Links,
        let joins := Scan.seams (arrange ps x).reverse
        good.Sublist joins → joins.length < good.length + k →
        (Scan.ports (good ++ seed)).Nodup → F.Safe g (good ++ seed) →
        accept (Q.atState x)) : Protected Q g k accept := by
  obtain ⟨ps,d,v,reg⟩ := plan.registered
  exact ⟨F,seed,ps,d,v,reg,free ps d v reg,safe,keep ps d v reg⟩

theorem Series.big {L : Nat} (plan : Series n k r [] B t k Q)
    (owed : Due B p.visits p.cuts p.made)
    (scale : ScaleOK n h L) (hr : 0 < r) (rh : r ≤ 2*h) (large : n ≤ k*h^2*L) :
    Q.size ≤ n ∧ Session n k h r (rack r) t k (resetLayer p B.origin) Q :=
  ⟨plan.bound,plan.start (Room.of_threshold scale.hh hr rh scale.hl large scale.scale) owed⟩

end BurntLimit.Rate.Register
