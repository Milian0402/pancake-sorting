import rate.LocalTests

/-!
The split criterion removes pure tails with a permanently excluded
arrow. Every other pure tail that is a terminal of the sampled rows
occupies the first, early pair of its clock interval.
-/
namespace BurntLimit.Rate.Input
open Assembly Wiring Timing Clocks Phases Incidences Dependencies
open scoped Classical

variable {b : Board} {keep : List Nat} {x y z h : Nat} {qs : List Link}

private theorem first_of (walk : StringOf b keep y z qs)
    (inside : x ∈ red qs z) (no : ¬Head b x) : y = x := by
  induction walk with
  | point => exact (List.mem_singleton.mp inside).symm
  | next e _ ih =>
    rcases List.mem_cons.mp inside with eq|m
    · exact eq.symm
    · obtain rfl := ih m
      exact False.elim (no ⟨_,e.2.2⟩)

private theorem early_of (u : Interval) (path : Whole b keep u) (f : Instructions)
    (inside : x ∈ u.vertices) (no : ¬Head b x)
    (more : ¬Terminal b keep x) {picked : List Nat} (term : Terminal b picked x) :
    u.start = x ∧ ((ComponentOrder.segment b h f u).early picked).isSome := by
  have eq := first_of path.walk inside no
  refine ⟨eq,?_⟩
  obtain ⟨y,z,qs⟩ := u
  obtain ⟨_,_,sink,walk⟩ := path
  change StringOf b keep y z qs at walk
  change Terminal b keep z at sink
  change y = x at eq
  subst y
  cases walk with
  | point => exact False.elim (more sink)
  | @next x i y z qs e _ =>
    have off : i ∉ picked := fun m => term ⟨y,i,m,e.2⟩
    simp [ComponentOrder.segment,localize,Instructions.segment,Segment.early,no,
      Segment.openAt,off]

variable {xs ys : List Int} {past : List Phase} {disp : List Phase → Display}
    {bad right : Nat → Bool} {ps : List Piece} {p : Pool xs.length h}

local notation "board" => Dependencies.input xs ys past (disp past)

theorem pure_available (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (r : Wiring.Local board p ps right)
    (survives : x ∉ IdealRows.changes xs ys past (disp past) h)
    (pureTail : ¬Late board x) : ¬Terminal board (available p) x := by
  have trials : p.trials 1 ≠ [] := by
    have ne : List.range p.outcomes.length ≠ [] :=
      (Trimming.sample_fields h p.N r.pos p.blocked p.pieces p.graph).1
    simpa [Pool.trials] using ne
  obtain ⟨j,mj⟩ := List.exists_mem_of_ne_nil _ trials
  obtain ⟨i,loc,unblocked⟩ := IdealRows.pure_unblocked (pre.trimmed 1 j mj) pureTail survives
  have retainedSlot : tailSlot (disp past) i ∈ names (retained xs ys past) := by
    have eq := live_slots vx vy labels pre.trace
    rw [← sites_order] at eq
    obtain ⟨site,g,a⟩ := loc
    exact eq.subset (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? g,a⟩)
  have pick : i ∈ available p := by
    rw [available,pre.order,pre.blocked,flatten_pieces,pre.partition]
    exact List.mem_filter.mpr ⟨(physical_tails vx vy labels pre.trace).symm.subset
      (mem_names.mp retainedSlot),by simp [unblocked]⟩
  obtain ⟨_,y,e⟩ := r.present i pick
  exact fun sink => sink ⟨y,i,pick,loc,e.2.2⟩

theorem early_site (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (r : Wiring.Local board p ps right)
    (u : Interval) (path : Whole board (available p) u)
    (f : Instructions) (v : State) (x : Nat) (inside : x ∈ u.vertices)
    (survives : x ∉ IdealRows.changes xs ys past (disp past) h)
    (pureTail : ¬Late board x) (term : Terminal board (Timing.arrows p v) x) :
    u.start = x ∧ ((ComponentOrder.segment board h f u).early (Timing.arrows p v)).isSome :=
  early_of u path f inside (fun head => pureTail (.inr head))
    (pure_available vx vy labels pre r survives pureTail) term

/-- The same pair is present with the local query actually used by the clock. -/
theorem early_site_view (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (r : Wiring.Local board p ps right)
    (u : Interval) (path : Whole board (available p) u)
    (f : Instructions) (v : State) (x : Nat) (inside : x ∈ u.vertices)
    (survives : x ∉ IdealRows.changes xs ys past (disp past) h)
    (pureTail : ¬Late board x) (term : Terminal board (Timing.arrows p v) x) :
    let s := ComponentOrder.segment board h f u
    u.start = x ∧ (s.early (s.view p v)).isSome := by
  intro s
  apply early_of u path f inside (fun head => pureTail (.inr head))
    (pure_available vx vy labels pre r survives pureTail)
  rintro ⟨y,i,m,a⟩
  exact term ⟨y,i,ComponentOrder.sub s p v m,a⟩

end BurntLimit.Rate.Input
