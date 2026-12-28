import rate.Classes

/-!
Bind colors, times and the actual visit records to the physical
rosters. The chosen row orientations survive arbitrary withdrawals.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Assembly Phases Wiring Timing FinalSteps Readings Clocks

namespace Schedule

variable {xs ys : Word} {h i N : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {past : List Phase} {keep fired : List Nat} {display : Display}
    {ws : List Wheel} {es : List End} {marks : Word}

/-- A physical end carries a sign and a position in the class order.
Only ends with actual clock readings have a prescribed position. -/
structure Ink (free goal : Edges) (h : Nat) (side : Visit → Bool)
    (project : Cell → Nat) (v : State) (trace : List (Int × Visit)) where
  sign : Int → Bool
  time : Int → Nat
  crosses : Polarity.Crosses sign (free ++ goal)
  same : Classes.Same time (free ++ goal)
  bound : ∀ z, time z < numClasses h
  roles : ∀ z t, (z,t) ∈ trace → sign z = side t
  ticks : ∀ z t, (z,t) ∈ trace → time z = project (tick v t)

def Ink.assign {α : Type} {v : State} {trace : List (Int × Visit)}
    {side : Visit → Bool} {project : Cell → Nat}
    (c : Int → Bool) (hc : Polarity.Crosses c (red ++ E))
    (seen : ∀ z t, (z,t) ∈ trace → c z = side t)
    (f : Int → α) (hf : ∀ e ∈ red ++ E, f (-e.1) = f e.2)
    (rank : α → Nat)
    (stamps : ∀ z t, (z,t) ∈ trace → rank (f z) = project (tick v t))
    (cap : ∀ z t, (z,t) ∈ trace → project (tick v t) < numClasses h) :
    Ink red E h side project v trace where
  sign := c
  time z := min (rank (f z)) (clocks h).cells
  crosses := hc
  same := fun e m => by simp only [hf _ m]
  bound := fun _ => Nat.lt_succ_of_le (Nat.min_le_right _ _)
  roles := seen
  ticks z t m := by rw [stamps _ _ m,Nat.min_eq_left (Nat.le_of_lt_succ (cap _ _ m))]

abbrev traceAt (marks : Word) (ws : List Wheel) (es : List End) (i : Nat) :=
  marks.zip (Domains.readings es (atTrial ws i))

structure Sequence (xs ys : Word) (past : List Phase) (keep : List Nat) (display : Display)
    (h : Nat) (ws : List Wheel) (es : List End) (i : Nat) (marks : Word) where
  a : Roster (active xs ys past) (picked xs ys keep) h
  b : Roster (unpicked xs ys keep) (Incidences.installed xs ys past) h
  ea : a.initial = (IdealRows.changes xs ys past display h).map (atCut (active xs ys past))
  eb : b.initial = (IdealRows.exterior xs ys).map (atCut (residual ys xs))
  oa : a.out = PhaseRows.out (active xs ys past)
  ob : b.out = PhaseRows.out (residual ys xs)
  left : Ink (active xs ys past) (picked xs ys keep) h
    (fun t => t.timed.slot.p) (Classes.redTime h) (atTrial ws i) (traceAt marks ws es i)
  right : Ink (unpicked xs ys keep) (Incidences.installed xs ys past) h
    (fun t => t.timed.slot.q.dir) (Classes.blueTime h) (atTrial ws i) (traceAt marks ws es i)

namespace Sequence
variable (s : Sequence xs ys past keep display h ws es i marks)

def x (fired : List Nat) := Thinning.trim s.a xs.length fired (Polarity.direction s.a.out s.left.sign)
def y (fired : List Nat) := Thinning.trim s.b 0 fired (Polarity.direction s.b.out s.right.sign)

def names (fired : List Nat) := exposedEnds xs (s.x fired) (s.y fired).lost

theorem signed {z : Int} {t : Visit} (hit : (z,t) ∈ traceAt marks ws es i)
    (m : z ∈ tips s.a.out (s.x fired).live) (n : z ∈ tips s.b.out (s.y fired).live) :
    z ∈ (s.x fired).live.map (Arrows.endAt s.a.out t.timed.slot.p) ∧
    z ∈ (s.y fired).live.map (Arrows.endAt s.b.out t.timed.slot.q.dir) :=
  ⟨Polarity.role s.left.crosses (s.left.roles z t hit) m,
    Polarity.role s.right.crosses (s.right.roles z t hit) n⟩

abbrev Data (fired : List Nat) := Records (s.x fired) (s.y fired) (s.names fired)
  (clocks h).ticks (clocks h).K (clocks h).keys ws es i

structure Bound (fired : List Nat) where
  data : s.Data fired
  actual : data.ts = (traceAt marks ws es i).map (Domains.number (s.names fired))
  red : Classes.Stamped data s.left.time (Classes.redTime h)
  blue : Classes.Stamped data s.right.time (Classes.blueTime h)

theorem unique (l r : s.Data fired) (eq : l.ts = r.ts) : l = r := by
  cases l
  cases r
  congr

def bind
    (pm : (marks ++ (picked xs ys keep).flatMap ports).Perm ((active xs ys past).flatMap ports))
    (fresh : marks.Nodup) (distinct : (s.names fired).Nodup)
    (len : marks.length = (Domains.readings es (atTrial ws i)).length)
    (gridOk : ∀ t ∈ Domains.readings es (atTrial ws i),
      tick (atTrial ws i) t ∈ grid (clocks h).ticks (clocks h).K (clocks h).keys) :
    s.Bound fired := by
  have inside : marks ⊆ s.names fired := Domains.included (s.x fired) xs (s.y fired).lost pm
  have both : Domains.Compatible (s.x fired) (s.y fired) marks (atTrial ws i)
      es (clocks h).ticks (clocks h).K (clocks h).keys := by
    intro z l r t m
    exact ⟨gridOk _ (List.of_mem_zip m).2,s.signed m l r⟩
  let data := Domains.record (ws := ws) (i := i) len fresh inside distinct
    (Domains.covers_of_local pm len both)
  have found {j : Nat} {t : Visit} (hit : (j,t) ∈ data.ts) :
      (label (s.names fired) j,t) ∈ traceAt marks ws es i := by
    obtain ⟨⟨z,u⟩,m,e⟩ := List.mem_map.mp hit
    change ((s.names fired).idxOf z,u) = (j,t) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [label_find (inside (List.of_mem_zip m).1)]
    exact m
  exact ⟨data,rfl,fun _ _ m => s.left.ticks _ _ (found m),
    fun _ _ m => s.right.ticks _ _ (found m)⟩

theorem physical (book : s.Bound fired)
    (play : Directions book.data (clocks h).unique xs ys (common xs ys) (Incidences.size xs ys)) :
    PhysicalTrial xs ys past keep display h (clocks h) ws es i fired marks := by
  refine ⟨s.a,s.b,s.ea,s.eb,s.oa,s.ob,Polarity.direction s.a.out s.left.sign,
    Polarity.direction s.b.out s.right.sign,fun _ m n _ hit => s.signed hit m n,?_⟩
  intro data eq
  have same := s.unique data book.data (eq.trans book.actual.symm)
  rw [same]
  exact play

end Sequence
end Schedule
end BurntLimit.Rate
