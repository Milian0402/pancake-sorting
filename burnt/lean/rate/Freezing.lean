import rate.FirstEntry

/-!
Select physical boundaries to open in every subround simultaneously.
An arc lists the departure item of each step. Labeling each departure by
its subround allows disjointness to be checked on the actual item lists,
including for a cycle cut into consecutive intervals between marks.
-/
namespace BurntLimit.Rate.Freezing
open Clocks Sampling Scan
open scoped Classical

variable {n h k r L t : Nat} {F : Ground} {v : State}
    {α : Type} {es : Links} {xs : List Nat}

private theorem cardinal {l u : List α} (d : l.Nodup) (s : l ⊆ u) : l.length ≤ u.length := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp (s (.head _))
    obtain ⟨out,nd⟩ := List.nodup_cons.mp d
    have le := ih (u := p ++ q) nd (by
      intro b hb
      rcases List.mem_append.mp (s (.tail _ hb)) with m|m
      · exact List.mem_append_left _ m
      · exact List.mem_append_right _ ((List.mem_cons.mp m).resolve_left (by
          rintro rfl; exact out hb)))
    simp at le ⊢
    omega

inductive Trail (F : Ground) : Nat → Nat → List Nat → Links → Prop
  | stop (i : Nat) : Trail F i i [] []
  | next {i j k : Nat} {xs : List Nat} {bs es : Links}
      (edge : F.Route i j 1 bs) (rest : Trail F j k xs es) :
      Trail F i k (i::xs) (bs ++ es)

theorem Trail.route {i j : Nat} (p : Trail F i j xs es) : F.Route i j xs.length es := by
  induction p with
  | stop => exact .here _
  | next e _ ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq e ih

theorem Trail.first {i j : Nat} (p : Trail F i j xs es) (ne : es ≠ []) : i ∈ xs := by
  cases p with
  | stop => contradiction
  | next => exact .head _

structure Band where
  row : Nat
  item : Nat
  deriving DecidableEq

abbrev Departure := Band × Bool

structure Arc where
  turn : Nat
  items : List Nat
  links : Links

def Arc.tags (a : Arc) := a.items.map (fun x => (a.turn,x))
def Arc.openAt (a : Arc) := a.links.headD (0,0)

structure Ring extends Arc where
  root : Nat

structure Gap extends Arc where
  start : Departure
  finish : Band

def Gap.same (a : Gap) := a.start.1.row == a.finish.row

def tags (t n : Nat) :=
  (List.range t).flatMap (fun j => (List.range' 1 n).map (fun i => (j,i)))

theorem tags_size (t n : Nat) : (tags t n).length = t*n := by
  simp [tags,List.length_flatMap,List.map_const',List.sum_replicate_nat]

/-- The gap and cycle edge lists each use disjoint departure items
within a provisional graph. They may overlap one another. -/
def Disjoint (t n : Nat) (as : List Arc) :=
  (as.flatMap Arc.tags).Nodup ∧ as.flatMap Arc.tags ⊆ tags t n

theorem Disjoint.limit {as : List Arc} {g : Nat} (d : Disjoint t n as)
    (long : ∀ a ∈ as, g ≤ a.items.length) : as.length * g ≤ t*n := by
  have cap := cardinal d.1 d.2
  rw [tags_size] at cap
  apply Nat.le_trans _ cap
  clear cap d
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (by simpa [Arc.tags] using long a (.head _))
      (ih (fun _ m => long _ (.tail _ m)))

private theorem parts {l u : List α} {f : α → List (Nat × Nat)}
    (p : l.Sublist u) : (l.flatMap f).Sublist (u.flatMap f) := by
  induction p with
  | slnil => exact .slnil
  | cons _ _ ih => exact ih.trans (List.sublist_append_right ..)
  | cons_cons _ _ ih => exact ih.append_left _

theorem Disjoint.sub {as bs : List Arc} (d : Disjoint t n as) (p : bs.Sublist as) :
    Disjoint t n bs :=
  ⟨(parts p).nodup d.1,(parts p).subset.trans d.2⟩

/-- A representative item for each band and two departure slots per
item. An eligible good link touches one end of an occupied real piece.
The fixed walk connects bands of the same row without using a good link. -/
structure Data (h L k r : Nat) where
  ground : Ground
  good : Links
  unique : good.Nodup
  safe : ground.Safe (girth h L) good
  bands : List Band
  width : bands.length ≤ r*k
  index : ∀ b ∈ bands, b.row < k
  close : ∀ a ∈ bands, ∀ b ∈ bands, a.row = b.row →
    ∃ d ≤ 4*h, ground.Route a.item b.item d []
  adjacent : Departure → Option (Int × Int)
  eligible : Links
  distinct : eligible.Nodup
  inside : eligible ⊆ good
  touches : ∀ e ∈ eligible, ∃ b ∈ bands, ∃ side, adjacent (b,side) = some e
  probe : Departure → Table

namespace Data
variable (D : Data h L k r)

def starts := D.bands.flatMap (fun b => [(b,false),(b,true)])
def ws := wheels h k D.eligible.length
def crosses (s : Departure) := hits k D.eligible.length s.1.row (D.probe s)

theorem mem_starts {x : Departure} : x ∈ D.starts ↔ x.1 ∈ D.bands := by
  obtain ⟨b,side⟩ := x
  cases side <;> simp [starts]

theorem start_limit : D.starts.length ≤ 2*r*k := by
  simp [starts,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  exact Nat.le_trans (Nat.mul_le_mul_right _ D.width) (Nat.le_of_eq (by ac_rfl))

theorem eligible_limit : D.eligible.length ≤ 2*r*k := by
  have sub : D.eligible ⊆ D.starts.filterMap D.adjacent := by
    intro e m
    obtain ⟨b,u,s,e⟩ := D.touches _ m
    exact List.mem_filterMap.mpr ⟨(b,s),D.mem_starts.mpr u,e⟩
  exact Nat.le_trans (cardinal D.distinct sub)
    (Nat.le_trans (List.length_filterMap_le ..) D.start_limit)

def unmarked (v : State) (e : Int × Int) := e ∈ D.good ∧ e ∉ marked k D.eligible v

structure Legs (v : State) (a : Arc) : Prop where
  ne : a.links ≠ []
  simple : a.links.Nodup
  free : ∀ e ∈ a.links, D.unmarked v e

theorem Legs.sub {D : Data h L k r} {a : Arc} (p : D.Legs v a) : a.links ⊆ D.good :=
  fun _ m => (p.free _ m).1

structure Cycle (v : State) (c : Ring) : Prop extends D.Legs v c.toArc where
  route : Trail D.ground c.root c.root c.items c.links

structure Interval (v : State) (a : Gap) : Prop extends D.Legs v a.toArc where
  route : Trail D.ground a.start.1.item a.finish.item a.items a.links
  left : a.start.1 ∈ D.bands
  right : a.finish ∈ D.bands
  departs : v a.start.1.row = a.turn
  arrives : v a.finish.row = a.turn
  entries : a.start.1.row ≠ a.finish.row →
    Enters (D.probe a.start) k D.eligible v a.start.1.row a.finish.row a.links

variable {D} {a : Gap} {c : Ring}

theorem Cycle.long (p : D.Cycle v c) : girth h L ≤ c.items.length := by
  exact Nat.le_of_not_gt fun short =>
    p.ne (D.safe p.route.route (by omega) p.simple p.toLegs.sub)

theorem Interval.long (p : D.Interval v a) (same : a.same = true) :
    girth h L - 4*h ≤ a.items.length := by
  obtain ⟨d,lt,returning⟩ := D.close _ p.right _ p.left (eq_of_beq same).symm
  have closed := p.route.route.seq returning
  rw [List.append_nil] at closed
  exact Nat.le_of_not_gt fun short => p.ne (D.safe closed (by omega) p.simple p.toLegs.sub)

theorem Interval.hit (p : D.Interval v a) (different : (!a.same) = true) :
    D.crosses a.start v = true :=
  (p.entries (by simpa [Gap.same] using different)).hits
    (fun _ m => (p.free _ m).2) (p.arrives.trans p.departs.symm)

end Data

/-- The path and cycle decomposition before any of the additional
deletions. A graph contributes one departure tag per edge. -/
structure Diagram (n : Nat) (D : Data h L k r) (v : State) where
  rings : List Ring
  gaps : List Gap
  cycles : ∀ c ∈ rings, D.Cycle v c
  intervals : ∀ a ∈ gaps, D.Interval v a
  ringTags : Disjoint (rounds h+1) n (rings.map Ring.toArc)
  gapTags : Disjoint (rounds h) n (gaps.map Gap.toArc)

variable {D : Data h L k r}

namespace Diagram
variable (G : Diagram n D v)

def loops := G.gaps.filter Gap.same
def crossing := G.gaps.filter (fun a => !a.same)

theorem split : G.loops.length + G.crossing.length = G.gaps.length := by
  simpa [loops,crossing] using (List.filter_append_perm Gap.same G.gaps).length_eq

theorem cycle_count : G.rings.length * girth h L ≤ (rounds h + 1)*n := by
  rw [← List.length_map (f := Ring.toArc)]
  apply G.ringTags.limit
  intro a m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  exact (G.cycles c mc).long

theorem loop_count : G.loops.length * (girth h L - 4*h) ≤ rounds h*n := by
  have sub : G.loops.Sublist G.gaps := List.filter_sublist
  rw [← List.length_map (f := Gap.toArc)]
  apply (G.gapTags.sub (sub.map Gap.toArc)).limit
  intro a m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  exact (G.intervals c (sub.subset mc)).long (List.mem_filter.mp mc).2

/-- Two gaps leaving the same band would use the same departure
item at the same time. This also covers circular lists of marks. -/
theorem departures : (G.gaps.map Gap.start).Nodup := by
  have seen (a) (m : a ∈ G.gaps) :
      (v a.start.1.row,a.start.1.item) ∈ a.tags := by
    have d := G.intervals a m
    rw [d.departs]
    exact List.mem_map.mpr ⟨_,d.route.first d.ne,rfl⟩
  suffices ∀ xs : List Gap, xs ⊆ G.gaps →
      ((xs.map Gap.toArc).flatMap Arc.tags).Nodup → (xs.map Gap.start).Nodup from
    this G.gaps (List.Subset.refl _) G.gapTags.1
  intro xs sub nd
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    rw [List.map_cons,List.flatMap_cons,List.nodup_append] at nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (fun _ m => sub (.tail _ m)) nd.2.1⟩
    intro m
    obtain ⟨b,mb,eq⟩ := List.mem_map.mp m
    exact nd.2.2 _ (seen a (sub (.head _))) _
      (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem mb,seen b (sub (.tail _ mb))⟩) (by rw [eq])

theorem cross_count :
    G.crossing.length ≤ counts (D.starts.map D.crosses) v := by
  rw [counts,List.countP_map,List.countP_eq_length_filter,← List.length_map (f := Gap.start)]
  have sub : G.crossing.Sublist G.gaps := List.filter_sublist
  apply cardinal ((sub.map Gap.start).nodup G.departures)
  intro x m
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
  have p := G.intervals a (sub.subset ma)
  exact List.mem_filter.mpr ⟨D.mem_starts.mpr p.left,p.hit (List.mem_filter.mp ma).2⟩

/-- A common set of link names for all subrounds. Repeated deletion
requests, including a cut in a cycle and a gap, are charged only once. -/
def requests :=
  marked k D.eligible v ++ G.rings.map (fun x => x.openAt) ++ G.gaps.map (fun x => x.openAt)

def removed := D.good.filter (fun e => decide (e ∈ G.requests))
def frozen := D.good.filter (fun e => !decide (e ∈ G.requests))

theorem partition : (G.removed ++ G.frozen).Perm D.good :=
  List.filter_append_perm _ _

theorem removal_cost :
    G.removed.length ≤ G.rings.length + G.loops.length +
      counts (marks (ids k D.eligible.length)) v + counts (D.starts.map D.crosses) v := by
  have sub : G.removed ⊆ G.requests := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have cap := cardinal (List.filter_sublist.nodup D.unique) sub
  rw [requests,List.length_append,List.length_append,marked_count,List.length_map,
    List.length_map] at cap
  change G.removed.length ≤ _ at cap
  have := G.split
  have := G.cross_count
  omega

private theorem asked {a : Arc} (ne : a.links ≠ []) (mem : a.openAt ∈ G.requests) :
    ¬ a.links ⊆ G.frozen := by
  have atHead : a.openAt ∈ a.links := by
    unfold Arc.openAt
    cases e : a.links with
    | nil => contradiction
    | cons => exact .head _
  intro sub
  have off := (List.mem_filter.mp (sub atHead)).2
  simp [mem] at off

theorem breaks_cycle (c : Ring) (m : c ∈ G.rings) : ¬ c.links ⊆ G.frozen :=
  G.asked (a := c.toArc) (G.cycles _ m).ne
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)))

theorem separates (a : Gap) (m : a ∈ G.gaps) : ¬ a.links ⊆ G.frozen :=
  G.asked (a := a.toArc) (G.intervals _ m).ne (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))

theorem avoids_marks : ∀ e ∈ G.frozen, D.unmarked v e := by
  intro e m
  obtain ⟨old,off⟩ := List.mem_filter.mp m
  refine ⟨old,?_⟩
  intro hit
  have req : e ∈ G.requests := List.mem_append_left _ (List.mem_append_left _ hit)
  simp [req] at off

theorem safe : D.ground.Safe (girth h L) G.frozen :=
  fun p l d sub => D.safe p l d (sub.trans List.filter_sublist.subset)

end Diagram

/-- The diagrams can vary with both the subround assignments and the
marking coins. The physical ground and the route tables are fixed. -/
abbrev Study (n : Nat) (D : Data h L k r) := ∀ v ∈ draw D.ws, Diagram n D v

noncomputable def charge (P : Study n D) (v : State) :=
  if m : v ∈ draw D.ws then (P v m).removed.length else 0

noncomputable def survey (hp : 0 < h) (P : Study n D) : Survey n h L k r where
  wheels := D.ws
  positive := positive hp
  cycles := ((rounds h+1)*n) / girth h L
  loops := (rounds h*n) / (girth h L-4*h)
  cycleLengths := Nat.div_mul_le_self _ _
  loopLengths := Nat.div_mul_le_self _ _
  ids := ids k D.eligible.length
  many := by rw [ids,List.length_range']; exact D.eligible_limit
  coins := fun _ hit => coin hit
  directions := D.starts.map D.crosses
  starts := by rw [List.length_map]; exact D.start_limit
  explore := by
    intro f m
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
    exact search _ (D.index _ (D.mem_starts.mp ms)) _
  opened := charge P
  pay := by
    intro v m
    change v ∈ draw D.ws at m
    rw [charge,dif_pos m]
    have pos : 4*h < girth h L := by unfold girth; omega
    apply Nat.le_trans (P v m).removal_cost
    exact Nat.add_le_add_right (Nat.add_le_add_right (by
      have c := (Nat.le_div_iff_mul_le (by omega : 0 < girth h L)).mpr (P v m).cycle_count
      have l := (Nat.le_div_iff_mul_le (by omega : 0 < girth h L - 4*h)).mpr (P v m).loop_count
      omega) _) _

theorem choose (P : Study n D) (hh : 4 ≤ h) (rh : r ≤ 2*h)
    (hl : 1 ≤ L) (big : n ≤ k*h^2*L) :
    ∃ v, ∃ m : v ∈ draw D.ws, (P v m).removed.length ≤ 10*k := by
  obtain ⟨v,m,e⟩ := (survey (by omega : 0 < h) P).select hh rh hl big
  change v ∈ draw D.ws at m
  change charge P v ≤ _ at e
  rw [charge,dif_pos m] at e
  exact ⟨v,m,e⟩

end BurntLimit.Rate.Freezing
