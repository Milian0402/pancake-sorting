import rate.LocalTests

/-!
Identify the request behind each surviving two-visit target row.
The installed contact determines the two signed visit names, up to
interchange of its ends. Their colors determine which end comes first,
and the opening at that end carries the row's time.
-/
namespace BurntLimit.Rate.Schedule.Sequence
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences
open Assembly Phases Wiring Timing FinalSteps Readings Clocks

variable {xs ys : Word} {h i : Nat} {ps : List Piece} {keep : List Nat}
    {past : List Phase} {display : Display} {ws : List Wheel} {es : List End} {marks : Word}
    {disp : List Phase → Display} {bad : Nat → Bool}

private theorem read_name {blue : Edges} {u : Slot} {z : Int}
    (nd : (blue.flatMap ports).Nodup) (valid : z ≠ 0) (hit : visitIndex z ∈ ids blue)
    (live : u.1 ∈ ids blue) (out : PhaseRows.out blue z = -endpoint blue u) :
    z = PhaseRows.name u := by
  obtain ⟨b,e⟩ : ∃ b, z = PhaseRows.name (visitIndex z,b) := by
    cases z with
    | ofNat i =>
      cases i with
      | zero => contradiction
      | succ i => exact ⟨false,rfl⟩
    | negSucc i => exact ⟨true,rfl⟩
  have arm : PhaseRows.out blue z = -endpoint blue (visitIndex z,b) :=
    (congrArg (PhaseRows.out blue) e).trans (PhaseRows.output _ _)
  have eq := endpoint_inj nd (mem_names.mpr hit) (mem_names.mpr live)
    (Int.neg_inj.mp (arm.symm.trans out))
  exact e.trans (congrArg PhaseRows.name eq)

theorem which_pair (s : Sequence xs ys past keep display h ws es i marks)
    (vy : Valid ys) (ok : Admissible xs ys disp h past bad ps keep)
    (fired : List Nat) {a b : Int} (m : [a,b] ∈ (s.y fired).live) :
    ∃ r ∈ chosen past, ∃ u v : Slot,
      ((u = r.a ∧ v = r.b) ∨ (u = r.b ∧ v = r.a)) ∧
      [a,b] = PhaseRows.visits u v ∧
      s.right.sign (endpoint (residual ys xs) u) = true ∧
      s.right.sign (endpoint (residual ys xs) v) = false ∧
      s.right.time (entry s.b.out [a,b]) = s.right.time (endpoint (residual ys xs) u) := by
  let blue := residual ys xs
  have nd : (blue.flatMap ports).Nodup := (List.nodup_append.mp (unique_ports vy xs)).2.1
  have step : (s.b.out a,-s.b.out (-b)) ∈ Tally.both (s.y fired).saved := by
    rw [Trim.saved,(made_all _ _).1]
    exact List.mem_flatMap.mpr ⟨_,m,by simp [internal,Batching.joins,bond]⟩
  obtain ⟨e,me,hit⟩ := List.mem_flatMap.mp ((s.y fired).stock.subset (List.mem_append_left _ step))
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp me
  have bounds := (ok.trace.fresh (on_live xs ys)).2
  rw [← spent_eq] at bounds
  have live (j) (mj : j ∈ Phases.cuts r) : j ∈ ids blue :=
    (List.mem_filter.mp (bounds (List.mem_flatMap.mpr ⟨r,mr,mj⟩))).1
  obtain ⟨u,v,uv,first,second⟩ : ∃ u v : Slot,
      ((u = r.a ∧ v = r.b) ∨ (u = r.b ∧ v = r.a)) ∧
      s.b.out a = -endpoint blue u ∧ s.b.out (-b) = -endpoint blue v := by
    simp only [PhaseRows.both,bond,contact,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq,Int.neg_neg] at hit
    rcases hit with ⟨l,r'⟩|⟨l,r'⟩
    · exact ⟨r.a,r.b,.inl ⟨rfl,rfl⟩,l,by rw [← r',Int.neg_neg]⟩
    · exact ⟨r.b,r.a,.inr ⟨rfl,rfl⟩,l,by rw [← r',Int.neg_neg]⟩
  have both : u.1 ∈ ids blue ∧ v.1 ∈ ids blue := by
    rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨live _ (.head _),live _ (.tail _ (.head _))⟩
    · exact ⟨live _ (.tail _ (.head _)),live _ (.head _)⟩
  have valid := (s.y fired).single_use (unpicked_ports vy ok)
  have once := goal_indices vy ok s.b s.eb s.ob
  have name (z : Int) (mz : z ∈ [a,b]) : z ≠ 0 ∧ visitIndex z ∈ ids blue := by
    have mem : z ∈ (s.y fired).live.flatten := List.mem_flatten.mpr ⟨_,m,mz⟩
    exact ⟨fun h => valid.2 (List.mem_append_left _ (h ▸ mem)),
      once.subset (List.mem_append_right _ ((s.y fired).indices.subset
        (List.mem_append_left _ (List.mem_map_of_mem mem))))⟩
  have x := name a (.head _)
  have y := name b (.tail _ (.head _))
  have color := Polarity.monochrome s.right.crosses (a := s.b) m
  refine ⟨r,mr,u,v,uv,?_,?_,?_,?_⟩
  · rw [s.ob] at first second
    have aa := read_name nd x.1 x.2 both.1 first
    have bb := read_name nd (z := -b) (by omega) (by simpa [visitIndex] using y.2)
      both.2 second
    rw [PhaseRows.visits,← aa,← bb,Int.neg_neg]
  · have yes := (color a (.head _)).1
    rwa [first,Int.neg_neg] at yes
  · have no := (color b (.tail _ (.head _))).2
    rwa [second,Int.neg_neg] at no
  · have time := (s.right.same.split (s.y fired)).1 (s.b.out a,-s.b.out (-a))
      (List.mem_flatMap.mpr ⟨_,m,.head _⟩)
    change s.right.time (-s.b.out a) = s.right.time (-s.b.out (-a)) at time
    rw [first,Int.neg_neg] at time
    exact time.symm

private theorem arm_open {z : Int} {t : Slot} (blue : Edges) (ne : z ≠ 0)
    (id : t.1 = visitIndex z) :
    endpoint blue t ∈ labelsOf (openings (PhaseRows.out blue) [z]) := by
  have cases' : PhaseRows.name t = z ∨ PhaseRows.name t = -z := by
    obtain ⟨i,b⟩ := t
    change i = visitIndex z at id
    subst i
    cases z with
    | ofNat i =>
      cases i with
      | zero => contradiction
      | succ i =>
        cases b
        · exact .inl rfl
        · exact .inr rfl
    | negSucc i =>
      cases b
      · exact .inr rfl
      · exact .inl rfl
  have arm : endpoint blue t = -PhaseRows.out blue (PhaseRows.name t) := by
    rw [PhaseRows.output,Int.neg_neg]
  rw [arm]
  rcases cases' with eq|eq <;> simp [eq,labelsOf,openings,bond]

/-- A lone surviving visit cannot be a cut consumed by a phase pair.
Thinning removes whole rows, so this also excludes pairs whose rows
were removed. -/
theorem solo_free (s : Sequence xs ys past keep display h ws es i marks)
    (vy : Valid ys) (ok : Admissible xs ys disp h past bad ps keep)
    (fired : List Nat) {z : Int} (m : [z] ∈ (s.y fired).live) : visitIndex z ∉ spent past := by
  intro hit
  rw [← spent_eq] at hit
  obtain ⟨r,mr,index⟩ := List.mem_flatMap.mp hit
  let all : Trim s.b := ⟨(s.y fired).live ++ (s.y fired).gone,[],by simpa using (s.y fired).cover⟩
  have occurs : [z] ∈ all.live := List.mem_append_left _ m
  have nz : z ≠ 0 := by
    intro e
    exact (all.single_use (unpicked_ports vy ok)).2
      (List.mem_append_left _ (List.mem_flatten.mpr ⟨_,occurs,List.mem_singleton.mpr e.symm⟩))
  have inBoth : ∃ t : Slot, t.1 = visitIndex z ∧
      endpoint (residual ys xs) t ∈ labelsOf (both (Incidences.installed xs ys past)) := by
    have link : contact (residual ys xs) r ∈ Incidences.installed xs ys past :=
      List.mem_map_of_mem mr
    rw [both_ports]
    rcases List.mem_cons.mp index with l|l
    · exact ⟨r.a,l.symm,List.mem_flatMap.mpr ⟨_,link,by simp [contact,ports]⟩⟩
    · exact ⟨r.b,(List.mem_singleton.mp l).symm,List.mem_flatMap.mpr ⟨_,link,.tail _ (.head _)⟩⟩
  obtain ⟨t,id,endUsed⟩ := inBoth
  have mark : endpoint (residual ys xs) t ∈ labelsOf (openings s.b.out [z]) := by
    rw [s.ob]
    exact arm_open _ nz id
  have stock := all.stock
  rw [show both all.lost = [] from rfl,List.append_nil,Trim.saved,(made_all _ _).1] at stock
  obtain ⟨e,me,eq⟩ := List.mem_map.mp endUsed
  obtain ⟨w,mw,contact⟩ := List.mem_flatMap.mp (stock.symm.subset me)
  have cut := (row_ports s.b.out w (all.short w mw).1).symm.subset
    (List.mem_append_left _ (show endpoint (residual ys xs) t ∈ labelsOf (internal s.b.out w) from
      List.mem_map.mpr ⟨_,contact,eq⟩))
  have inv := (all.inventory []).symm.map (fun x : Int × Int => -x.1)
  rw [List.append_nil,List.map_append,List.map_flatMap] at inv
  have unique := unpicked_ports vy ok
  rw [← both_ports] at unique
  have once := (List.nodup_append.mp (inv.nodup unique)).1
  have same := Mounting.unique_part once occurs mw mark cut
  rw [← same] at contact
  contradiction

end BurntLimit.Rate.Schedule.Sequence
