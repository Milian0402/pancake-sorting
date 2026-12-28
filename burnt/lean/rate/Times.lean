import rate.Decoding

/-!
Preserve both the sign and clock reading at an interval. Each pair of
input incidences shares its early bit and shifted input time. The
staggered target pairs instead share the target window and time.
-/
namespace BurntLimit.Rate.Times
open Assembly Wiring Timing Clocks Domains

abbrev Color := Bool × Bool × Nat
abbrev QColor := Bool × Nat × Nat

def flip {α : Type} (x : Bool × α) := (!x.1,x.2)

@[simp] theorem flip_flip {α : Type} (x : Bool × α) : flip (flip x) = x := by
  simp [flip]

def red (v : State) (t : Visit) : Color :=
  (t.timed.slot.p,t.timed.slot.early,v t.input+t.timed.shift)

def blue (v : State) (t : Visit) : QColor :=
  (t.timed.slot.q.dir,t.timed.slot.q.win,v t.target)

inductive Pairs : List Color → Prop
  | nil : Pairs []
  | next (b : Color) {bs : List Color} (rest : Pairs bs) : Pairs (b :: flip b :: bs)

def pairsOf (ds : List QColor) := ds.flatMap (fun x => [x,flip x])

variable {n h : Nat} {p : Pool n h}

def stamp (f : Nat → Windows.Timing) : Nat → List Balance.Slot → List Visit
  | _, [] => []
  | j, x::xs => (f j).visit x :: stamp f (j+1) xs

private theorem to_stamp (f : Nat → Windows.Timing) (k : Nat) (xs : List Balance.Slot)
    (bound : xs.length ≤ k) (start : Nat) :
    (List.range k).filterMap (fun j => xs[j]?.map (f (start+j)).visit) =
      stamp f start xs := by
  induction xs generalizing k start with
  | nil => simp [stamp]
  | cons x xs ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map,stamp]
      rw [← ih k (Nat.le_of_succ_le_succ bound)]
      simp only [Function.comp_def,List.getElem?_cons_zero,List.getElem?_cons_succ,
        Option.map_some,Nat.add_zero,Nat.add_succ,Nat.succ_add]

theorem timed_readings (s : Segment) (g : Guide p) (nd : p.pieces.flatten.Nodup)
    (ax ws : List Wheel) (v : State) :
    readings ((s.wiring g nd).entries ax ws) v =
      stamp (s.assign p (s.view p (Windows.strip ws v))) 0
        (Balance.trace s.a s.b (Windows.world ax ws (s.path p) v)) := by
  have bound : (Balance.trace s.a s.b (Windows.world ax ws (s.path p) v)).length ≤ s.size := by
    have le := List.length_filter_le (Segment.openAt (arrows p (Windows.strip ws v))) s.links
    rw [trace_size,Segment.boundaries_eq,Segment.size_eq]
    omega
  have eq := to_stamp (s.assign p (s.view p (Windows.strip ws v))) _ _ bound 0
  simp only [Nat.zero_add] at eq
  rw [← eq,readings,Windows.Wiring.entries,List.filterMap_map]
  rfl

private theorem trace_pairs (a b : Balance.Port) (x : Balance.World)
    (f : Nat → Windows.Timing) (v : State)
    (same : ∀ i, (f (2*i)).input = (f (2*i+1)).input ∧ (f (2*i)).shift = (f (2*i+1)).shift) :
    Pairs ((stamp f 0 (Balance.trace a b x)).map (red v)) := by
  have cons (i : Nat) (u w : Balance.Port) (e d : Bool) (ts : List Balance.Slot)
      (rest : Pairs ((stamp f (2*(i+1)) ts).map (red v))) :
      Pairs ((stamp f (2*i) (⟨e,!d,u⟩ :: ⟨e,d,w⟩ :: ts)).map (red v)) := by
    have eq : 2*i+1+1 = 2*(i+1) := by omega
    rw [stamp,stamp,List.map_cons,List.map_cons,eq]
    simpa [red,Windows.Timing.visit,flip,(same i).1,(same i).2] using
      Pairs.next (red v ((f (2*i)).visit ⟨e,!d,u⟩)) rest
  have late (i : Nat) (a : Balance.Port) (ts : List (Bool × Bool)) :
      Pairs ((stamp f (2*i) (Balance.late a b x.last ts)).map (red v)) := by
    induction ts generalizing a i with
    | nil => exact cons i a b false x.last [] .nil
    | cons t ts ih =>
      obtain ⟨r,s⟩ := t
      exact cons i _ _ _ _ _ (ih _ _)
  unfold Balance.trace
  cases x.trial.early with
  | none => exact late 0 a _
  | some d => exact cons 0 a a.flip true d _ (late 1 a _)

/-- The state used to evaluate clocks is arbitrary. Shared input
coordinates and shifts are already fixed by the visit assignments. -/
theorem paired_at (s : Segment) (g : Guide p) (nd : p.pieces.flatten.Nodup)
    (ax ws : List Wheel) (v u : State) :
    Pairs ((readings ((s.wiring g nd).entries ax ws) v).map (red u)) := by
  rw [timed_readings]
  exact trace_pairs _ _ _ _ _ (s.shared_input p _)

theorem paired (s : Segment) (g : Guide p) (nd : p.pieces.flatten.Nodup)
    (ax ws : List Wheel) (v : State) :
    Pairs ((readings ((s.wiring g nd).entries ax ws) v).map (red v)) :=
  paired_at s g nd ax ws v v

private theorem trace_blue (a b : Balance.Port) (x : Balance.World)
    (f : Nat → Windows.Timing) (v : State)
    (same : ∀ i, (f (2*i+1)).target = (f (2*(i+1))).target) :
    ∃ ds, (stamp f 0 (Balance.trace a b x)).map (blue v) =
      (a.dir,a.win,v (f 0).target) :: (pairsOf ds ++
        [(b.dir,b.win,v (f (2*(x.trial.early.toList.length+x.trial.inner.length)+1)).target)]) := by
  have late (i : Nat) (a : Balance.Port) (ts : List (Bool × Bool)) :
      ∃ ds, (stamp f (2*i) (Balance.late a b x.last ts)).map (blue v) =
        (a.dir,a.win,v (f (2*i)).target) ::
          (pairsOf ds ++ [(b.dir,b.win,v (f (2*(i+ts.length)+1)).target)]) := by
    induction ts generalizing a i with
    | nil => exact ⟨[],rfl⟩
    | cons t ts ih =>
      obtain ⟨r,s⟩ := t
      obtain ⟨ds,roles⟩ := ih (i+1) ⟨a.win,!s⟩
      refine ⟨(s,a.win,v (f (2*i+1)).target)::ds,?_⟩
      rw [Balance.late,stamp,stamp,List.map_cons,List.map_cons,show 2*i+1+1 = 2*(i+1) by omega,
        roles,List.length_cons,show i+(ts.length+1) = i+1+ts.length by omega,← same i]
      rfl
  unfold Balance.trace
  cases x.trial.early with
  | none => exact late 0 a _
  | some d =>
    obtain ⟨ds,roles⟩ := late 1 a x.trial.inner
    refine ⟨(!a.dir,a.win,v (f 1).target)::ds,?_⟩
    rw [stamp,stamp,List.map_cons,List.map_cons]
    change _ :: _ :: List.map _ (stamp f (2*1) _) = _
    rw [roles,← same 0]
    simp [blue,Windows.Timing.visit,Balance.Port.flip,flip,pairsOf]

theorem left_start (s : Segment) (p : Pool n h) (chosen : List Nat) :
    (s.assign p chosen 0).target = target p s.left := by
  rfl

theorem right_start (s : Segment) (p : Pool n h) (chosen : List Nat) :
    (s.assign p chosen (2*(s.boundaries chosen).length+1)).target = target p s.right := by
  have ends (ls : List Nat) : (ls ++ [s.right])[ls.length]? = some s.right := by
    induction ls with
    | nil => rfl
    | cons l ls ih => exact ih
  have e := ends ((s.boundaries chosen).map Link.target)
  rw [List.length_map] at e
  have num : (2*(s.boundaries chosen).length+1+1)/2 = (s.boundaries chosen).length+1 := by omega
  simp only [Segment.assign,num,Segment.targets,List.getElem?_cons_succ,e,Option.getD_some]

/-- Taking u to be the identity reads the target keys themselves. -/
theorem blue_roles_at (s : Segment) (g : Guide p) (nd : p.pieces.flatten.Nodup)
    (ax ws : List Wheel) (v u : State) :
    ∃ ds, (readings ((s.wiring g nd).entries ax ws) v).map (blue u) =
      (s.a.dir,s.a.win,u (target p s.left)) ::
        (pairsOf ds ++ [(s.b.dir,s.b.win,u (target p s.right))]) := by
  let chosen := s.view p (Windows.strip ws v)
  let x := Windows.world ax ws (s.path p) v
  have len : x.trial.early.toList.length + x.trial.inner.length = (s.boundaries chosen).length := by
    have unchanged (o : Option Link) (f : Link → Bool) : (o.map f).toList.length = o.toList.length := by
      cases o <;> rfl
    simp only [x,Windows.world,Windows.Chain.orient,Segment.path,Segment.trial,
      unchanged,List.length_map,Segment.boundaries,List.length_append,chosen]
  rw [timed_readings]
  obtain ⟨ds,roles⟩ := trace_blue s.a s.b x _ u (s.shared_target p chosen)
  rw [len,left_start,right_start] at roles
  exact ⟨ds,roles⟩

theorem blue_roles (s : Segment) (g : Guide p) (nd : p.pieces.flatten.Nodup)
    (ax ws : List Wheel) (v : State) :
    ∃ ds, (readings ((s.wiring g nd).entries ax ws) v).map (blue v) =
      (s.a.dir,s.a.win,v (target p s.left)) ::
        (pairsOf ds ++ [(s.b.dir,s.b.win,v (target p s.right))]) :=
  blue_roles_at s g nd ax ws v v

end BurntLimit.Rate.Times
