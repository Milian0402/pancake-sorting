import rate.Probes
import rate.FrozenPieces

/-!
Build the deletion diagrams from partial matchings on the individual
items. All subrounds use the same local successor table. The packed
diagrams cover every circuit and every consecutive pair of active marks
even on a closed component with no distinguished first vertex.
-/
namespace BurntLimit.Rate.Freezing
open Clocks Scan

variable {n h k r L t : Nat} {D : Data h L k r} {v : State} {S : Signals}
    {x y z : Nat} {xs : List Nat} {stop : Nat → Prop}

/-- Install the table determined by the local rules before any draw. -/
noncomputable def Data.instrument (D : Data h L k r) (S : Signals) : Data h L k r :=
  { D with probe := S.query }

def activeMark (D : Data h L k r) (v : State) (t i : Nat) :=
  ∃ b ∈ D.bands, v b.row = t ∧ b.item = i

abbrev Roads (n : Nat) (D : Data h L k r) (S : Signals) (v : State) :=
  ∀ t : Nat, Road n D S v t

namespace Roads
variable (M : Roads n D S v)

structure Circuit (c : Ring) : Prop where
  time : c.turn ≤ rounds h
  path : (M c.turn).graph.Span (fun _ => False) c.root c.items c.root
  simple : c.items.Nodup
  labels : c.links = c.items.flatMap (M c.turn).labels

structure Between (a : Gap) : Prop where
  time : a.turn < rounds h
  path : (M a.turn).graph.Span (activeMark D v a.turn) a.start.1.item a.items a.finish.item
  simple : a.items.Nodup
  labels : a.links = a.items.flatMap (M a.turn).labels
  band : a.start.1 ∈ D.bands
  other : a.finish ∈ D.bands
  diff : a.start.1 ≠ a.finish
  leaves : v a.start.1.row = a.turn
  enters : v a.finish.row = a.turn
  side : a.start.2 = (M a.turn).side a.start.1.item

variable {M} {c : Ring} {a : Gap} {j : Nat} {arc : Arc}

private theorem budget (lt : arc.turn < j) (nd : arc.items.Nodup) {M : Roads n D S v}
    (span : (M arc.turn).graph.Span stop x arc.items y) :
    arc.tags.Nodup ∧ arc.tags ⊆ tags j n ∧ arc.tags ≠ [] := by
  refine ⟨List.pairwise_map.mpr (nd.imp (fun ne eq => ne (Prod.mk.inj eq).2)),?_,?_⟩
  · intro s m
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    obtain ⟨z,e,_⟩ := span.walk.has_next mi
    exact List.mem_flatMap.mpr ⟨arc.turn,List.mem_range.mpr lt,
      List.mem_map_of_mem ((M _).position _ _ e)⟩
  · simpa only [Arc.tags,ne_eq,List.map_eq_nil_iff] using span.ne

theorem Circuit.cycle (p : Circuit M c) :
    (D.instrument S).Cycle v c := by
  have ne : c.links ≠ [] := by
    intro eq
    rw [p.labels] at eq
    have q := (M _).real_path p.path.walk eq p.path.ne
    exact Nat.lt_irrefl _ q.2
  refine ⟨⟨ne,by rw [p.labels];exact (M _).simple p.simple,?_⟩,?_⟩
  · intro e me
    rw [p.labels] at me
    obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp me
    exact (M _).free _ _ hit
  · rw [p.labels]
    exact (M _).walk p.path.walk

theorem Between.interval (p : Between M a) :
    (D.instrument S).Interval v a := by
  have ne : a.links ≠ [] := by
    intro eq
    rw [p.labels] at eq
    have q := (M _).real_path p.path.walk eq p.path.ne
    exact p.diff ((M _).apart _ p.band _ p.other p.leaves p.enters q.1)
  refine ⟨⟨ne,by rw [p.labels];exact (M _).simple p.simple,?_⟩,?_,p.band,p.other,
    p.leaves,p.enters,?_⟩
  · intro e me
    rw [p.labels] at me
    obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp me
    exact (M _).free _ _ hit
  · rw [p.labels]
    exact (M _).walk p.path.walk
  · intro diff
    have e : a.start = (a.start.1,(M a.turn).side a.start.1.item) := by
      exact Prod.ext rfl p.side
    rw [e,p.labels]
    exact (M _).entries p.band p.other p.leaves diff p.path.walk p.simple

private theorem covers {a b : Arc} {u w : Nat} {M : Roads n D S v}
    {stop : Nat → Nat → Prop}
    (la : a.links = a.items.flatMap (M a.turn).labels)
    (lb : b.links = b.items.flatMap (M b.turn).labels)
    (pa : (M a.turn).graph.Span (stop a.turn) x a.items y)
    (pb : (M b.turn).graph.Span (stop b.turn) u b.items w)
    {s : Nat × Nat} (sa : s ∈ a.tags) (sb : s ∈ b.tags) :
    a.links ⊆ b.links := by
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp sa
  obtain ⟨l,ml,e⟩ := List.mem_map.mp sb
  obtain ⟨same,rfl⟩ := Prod.mk.inj e
  rw [same] at pb lb
  rw [la,lb]
  intro q hq
  obtain ⟨i,hit,p⟩ := List.mem_flatMap.mp hq
  exact List.mem_flatMap.mpr ⟨_,pa.covers pb mi ml hit,p⟩

/-- Each bad connection contains the links of a selected witness. -/
def Covers (M : Roads n D S v) (G : Diagram n (D.instrument S) v) : Prop :=
  (∀ c, Circuit M c → ∃ d ∈ G.rings, d.links ⊆ c.links) ∧
  (∀ a, Between M a → ∃ b ∈ G.gaps, b.links ⊆ a.links)

theorem construct (M : Roads n D S v) :
    ∃ G : Diagram n (D.instrument S) v, Covers M G := by
  obtain ⟨cs,cycle,cnd,csub,call⟩ := pack (Circuit M) (fun c => c.tags) (rounds h+1) n
    (fun c p => budget (arc := c.toArc) (M := M) (Nat.lt_succ_of_le p.time) p.simple p.path)
  obtain ⟨gs,gap,gnd,gsub,gall⟩ := pack (Between M) (fun a => a.tags) (rounds h) n
    (fun a p => budget (arc := a.toArc) (M := M) p.time p.simple p.path)
  have rings : Disjoint (rounds h+1) n (cs.map Ring.toArc) := by
    unfold Disjoint
    rw [List.flatMap_map]
    exact ⟨cnd,csub⟩
  have gaps : Disjoint (rounds h) n (gs.map Gap.toArc) := by
    unfold Disjoint
    rw [List.flatMap_map]
    exact ⟨gnd,gsub⟩
  refine ⟨⟨cs,gs,fun _ m => (cycle _ m).cycle,fun _ m => (gap _ m).interval,rings,gaps⟩,?_,?_⟩
  · intro c p
    obtain ⟨d,m,z,hit,tag⟩ := call c p
    have q := cycle _ m
    exact ⟨d,m,covers (M := M) (a := d.toArc) (b := c.toArc) (stop := fun _ _ => False)
      q.labels p.labels q.path p.path hit tag⟩
  · intro a p
    obtain ⟨b,m,z,hit,tag⟩ := gall a p
    have q := gap _ m
    exact ⟨b,m,covers (M := M) (a := b.toArc) (b := a.toArc) (stop := activeMark D v)
      q.labels p.labels q.path p.path hit tag⟩

end Roads
end BurntLimit.Rate.Freezing
