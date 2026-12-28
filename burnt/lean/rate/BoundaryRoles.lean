import rate.Assignments

/-!
Expose both ends of each interval in physical coordinates. The two
ports not consumed by a phase pair occur at interval boundaries, even
when later thinning breaks the interval into individual cuts.
-/
namespace BurntLimit.Rate
open Assembly Wiring Timing Incidences Phases Trimming Clocks Dependencies
open scoped Classical

variable {n h i j x y z : Nat} {xs ys : List Int} {past : List Phase}
    {disp : List Phase → Display} {ps : List Piece} {bad : Nat → Bool}
    {d : Display} {keep : List Nat} {p : Pool xs.length h} {us : List Interval}

structure Facing (xs ys : List Int) (past : List Phase) (d : Display)
    (keep : List Nat) (dir : Nat → Bool) : Prop where
  out : ∀ x i y, Edge (Dependencies.input xs ys past d) keep x i y →
    side xs ys past x (dir x) = some (tailSlot d i)
  incoming : ∀ x i y, Edge (Dependencies.input xs ys past d) keep x i y →
    side xs ys past y (!(dir y)) = some (headSlot d i)

theorem facing (ok : Sound (Dependencies.input xs ys past d) keep h) :
    ∃ dir, Facing xs ys past d keep dir := by
  let b := Dependencies.input xs ys past d
  have pick (x : Nat) : ∃ t,
      (∀ i y, Edge b keep x i y → side xs ys past x t = some (tailSlot d i)) ∧
      (∀ i y, Edge b keep y i x → side xs ys past x (!t) = some (headSlot d i)) := by
    by_cases next : ∃ i y, Edge b keep x i y
    · obtain ⟨i,y,e⟩ := next
      have t : ∃ k, side xs ys past x k = some (tailSlot d i) :=
        (side_of_slot e.2.1).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
      obtain ⟨k,whereAt⟩ := t
      refine ⟨k,fun j z r => (forward ok e r).1 ▸ whereAt,?_⟩
      intro j z c
      have ne : tailSlot d i ≠ headSlot d j := by simp [tailSlot,headSlot]; intro a; simp [a]
      have m : side xs ys past x true = some (headSlot d j) ∨
          side xs ys past x false = some (headSlot d j) := side_of_slot c.2.2
      cases k <;> simp only [Bool.not_true,Bool.not_false] <;> grind
    · have off : ∀ i y, Edge b keep x i y → False := fun i y e => next ⟨i,y,e⟩
      by_cases prev : ∃ i y, Edge b keep y i x
      · obtain ⟨i,y,e⟩ := prev
        have t : ∃ k, side xs ys past x k = some (headSlot d i) :=
          (side_of_slot e.2.2).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
        obtain ⟨k,whereAt⟩ := t
        refine ⟨!k,fun i y a => (off i y a).elim,?_⟩
        intro j z r
        rw [Bool.not_not,← (backward ok e r).1,whereAt]
      exact ⟨false,fun i y a => (off i y a).elim,fun i y a => (prev ⟨i,y,a⟩).elim⟩
  exact ⟨fun x => (pick x).choose,fun x => (pick x).choose_spec.1,
    fun x i y => (pick y).choose_spec.2 i x⟩

private theorem toEnd {s : Slot} {r : Bool}
    (m : side xs ys past x r = some s) :
    endpoint (active xs ys past) (x,r) = endpoint (residual ys xs) s := by
  unfold side at m
  obtain ⟨e,he,eq⟩ := Option.bind_eq_some_iff.mp m
  rw [(lookup_sound eq).2]
  simp [endpoint,atCut,List.getD_eq_getElem?_getD,he]

def inlet (red : List Cut) (dir : Nat → Bool) (x : Nat) := endpoint red (x,!(dir x))
def outlet (red : List Cut) (dir : Nat → Bool) (x : Nat) := endpoint red (x,dir x)

def intervalEnds (red : List Cut) (dir : Nat → Bool) (u : Interval) :=
  [inlet red dir u.start,outlet red dir u.finish]

variable {dir : Nat → Bool}

theorem edgePorts (face : Facing xs ys past d keep dir)
    (e : Edge (Dependencies.input xs ys past d) keep x i y) :
    [outlet (active xs ys past) dir x,inlet (active xs ys past) dir y].Perm
      (ports (atCut (residual ys xs) i)) := by
  rw [outlet,inlet,toEnd (face.out _ _ _ e),toEnd (face.incoming _ _ _ e)]
  cases eq : d.reversed i
  · simp [tailSlot,headSlot,eq,ports,endpoint]
    exact .swap _ _ _
  · simp [tailSlot,headSlot,eq,ports,endpoint]

def endsAt (red : List Cut) (i : Nat) := ports (atCut red i)

theorem arrangedPair (rs : List Cut) (dir : Nat → Bool) (x : Nat) :
    (endsAt rs x).Perm [inlet rs dir x,outlet rs dir x] := by
  cases eq : dir x
  · simp [endsAt,ports,inlet,outlet,eq,endpoint]
    exact .swap _ _ _
  · simp [endsAt,ports,inlet,outlet,eq,endpoint]

theorem expose {qs : List Link} (face : Facing xs ys past d keep dir)
    (path : StringOf (Dependencies.input xs ys past d) keep x z qs) :
    let a := active xs ys past
    ((red qs z).flatMap (endsAt a)).Perm
      ([inlet a dir x,outlet a dir z] ++ (qs.map Link.blue).flatMap (endsAt (residual ys xs))) := by
  induction path with
  | point x => exact arrangedPair _ _ _
  | @next x i y z qs e _ ih =>
    let a := active xs ys past
    let es := endsAt (residual ys xs) i
    let tail := (qs.map Link.blue).flatMap (endsAt (residual ys xs))
    have pair : [outlet a dir x,inlet a dir y].Perm es := edgePorts face e
    have q := (arrangedPair a dir x).append ih
    refine q.trans (.cons _ ?_)
    change (outlet a dir x :: inlet a dir y :: outlet a dir z :: tail).Perm
      (outlet a dir z :: (es ++ tail))
    exact ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)).trans
      (.cons _ (pair.append_right tail))

theorem ends_at_ids (es : List Cut) : (ids es).flatMap (endsAt es) = es.flatMap ports := by
  have eq : (ids es).map (atCut es) = es := by
    apply List.ext_getElem (by simp [ids])
    intro i hi hj
    simp [ids, atCut, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have z := congrArg (List.flatMap ports) eq
  rw [List.flatMap_map] at z
  exact z

theorem boundaries (face : Facing xs ys past d keep dir)
    (part : Partition (Dependencies.input xs ys past d) keep us)
    (stat : Static (Dependencies.input xs ys past d) p)
    (fresh : keep.Nodup) (eq : keep = available p) :
    let a := active xs ys past
    (a.flatMap ports).Perm (us.flatMap (intervalEnds a dir) ++ keep.flatMap (endsAt (residual ys xs))) := by
  let a := active xs ys past
  let c := residual ys xs
  have walk : ∀ vs : List Interval, vs ⊆ us →
      ((vs.flatMap Interval.vertices).flatMap (endsAt a)).Perm
        (vs.flatMap (intervalEnds a dir) ++ ((vs.flatMap Interval.steps).map Link.blue).flatMap (endsAt c)) := by
    intro vs sub
    induction vs with
    | nil => exact .nil
    | cons t ts ih =>
      have q := (expose face (part.paths _ (sub (.head _))).walk).append
        (ih (fun _ m => sub (.tail _ m)))
      simp only [List.flatMap_cons,List.flatMap_append,List.map_append,List.append_assoc]
      refine q.trans ?_
      dsimp only [intervalEnds] at *
      rw [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm_assoc ..)
  subst keep
  have v : (us.flatMap Interval.vertices).Perm (ids a) := by
    have w := part.vertices
    simpa [Dependencies.input,sites,ids,a] using w
  have z := (v.flatMap_right (endsAt a)).symm
  rw [ends_at_ids] at z
  have labels := IdealRows.labels part stat.ok fresh stat.present
  exact (z.trans (walk us (fun _ m => m))).trans
    ((labels.flatMap_right _).append_left _)

def arms (past : List Phase) := (chosen past).flatMap slots

theorem arm_indices (past : List Phase) : (arms past).map Prod.fst = spent past := by
  induction past with
  | nil => rfl
  | cons p ps ih =>
    change ((p.pairs ++ chosen ps).flatMap slots).map Prod.fst =
      p.pairs.flatMap cuts ++ spent ps
    rw [List.flatMap_append,List.map_append,← ih]
    suffices ∀ rs : List Request, (rs.flatMap slots).map Prod.fst = rs.flatMap cuts from
      congrArg (· ++ (arms ps).map Prod.fst) (this _)
    intro rs
    induction rs with
    | nil => rfl
    | cons a rs ih => rw [List.flatMap_cons,List.map_append,ih]; rfl

theorem avail_inside (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys disp h past bad ps p) :
    available p ⊆ retained xs ys past := by
  intro i hit
  have m := (List.mem_filter.mp hit).1
  rw [pre.order,flatten_pieces,pre.partition] at m
  exact (physical_tails vx vy labels pre.trace).subset m

theorem active_distinct (vx : Valid xs) (vy : Valid ys)
    (pre : Physical.Prepared xs ys disp h past bad ps p) :
    ((active xs ys past).flatMap ports).Nodup := by
  have spec := installed_spec vy pre.trace
  have d := (List.nodup_append.mp (unique_ports vx ys)).2.1
  have perm := Tally.remove_reserved (Tally.ports_nodup d) spec.1 spec.2.1
  have nd := d.perm (perm.flatMap_right ports)
  rw [List.flatMap_append,List.nodup_append] at nd
  exact nd.2.1

theorem installed_arm {z : Int} (m : z ∈ (installed xs ys past).flatMap ports) :
    ∃ a ∈ arms past, endpoint (residual ys xs) a = z := by
  obtain ⟨e,me,w⟩ := List.mem_flatMap.mp m
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp me
  simp [ports,contact] at w
  rcases w with rfl|rfl
  · exact ⟨_,List.mem_flatMap.mpr ⟨_,mr,.head _⟩,rfl⟩
  · exact ⟨_,List.mem_flatMap.mpr ⟨_,mr,.tail _ (.head _)⟩,rfl⟩

theorem paired_tips (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (stat : Static (Dependencies.input xs ys past (disp past)) p)
    (face : Facing xs ys past (disp past) (available p) dir)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (s : Slot) (hit : s ∈ arms past) :
    endpoint (residual ys xs) (across s) ∈ us.flatMap (intervalEnds (active xs ys past) dir) := by
  have fd : (available p).Nodup := List.filter_sublist.nodup pre.distinct
  have perm := boundaries face part stat fd rfl
  have nd := (List.nodup_append.mp (unique_ports vy xs)).2.1
  have fresh := pre.trace.fresh (on_live xs ys)
  rw [← arm_indices] at fresh
  have seen (a) (ha : a ∈ arms past) : a.1 ∈ initial xs ys :=
    fresh.2 (List.mem_map_of_mem ha)
  have site : across s ∈ names (ids (residual ys xs)) :=
    mem_names.mpr (List.mem_filter.mp (seen s hit)).1
  have orig := on_red vx vy labels (s := across s) (seen s hit)
  obtain ⟨e,me,mark⟩ := List.mem_flatMap.mp orig
  have activeHere : e ∈ active xs ys past := by
    refine List.mem_filter.mpr ⟨me,decide_eq_true ?_⟩
    intro used
    obtain ⟨t,mt,eq⟩ := installed_arm (List.mem_flatMap.mpr ⟨e,used,mark⟩)
    have same := endpoint_inj nd (s := t)
      (mem_names.mpr (List.mem_filter.mp (seen t mt)).1) site eq
    have same' := Tiles.Orbit.inject_names fresh.1 mt hit (by rw [same];rfl)
    rw [same'] at same
    have eq : s.2 = !s.2 := congrArg Prod.snd same
    simp at eq
  have m := perm.subset (List.mem_flatMap.mpr ⟨e,activeHere,mark⟩)
  apply (List.mem_append.mp m).resolve_right
  intro elsewhere
  obtain ⟨i,mi,v⟩ := List.mem_flatMap.mp elsewhere
  have live := List.mem_filter.mp (avail_inside vx vy labels pre mi)
  have inv : ∃ t : Slot, t.1 = i ∧ endpoint (residual ys xs) t = endpoint (residual ys xs) (across s) := by
    rcases List.mem_cons.mp v with l|r
    · exact ⟨(i,false),rfl,l.symm⟩
    · exact ⟨(i,true),rfl,(List.mem_singleton.mp r).symm⟩
  obtain ⟨t,idx,eq⟩ := inv
  have same := endpoint_inj nd (s := t)
    (mem_names.mpr (by rw [idx];exact (List.mem_filter.mp live.1).1)) site eq
  have e : s.1 = i := by rw [← idx,same]; rfl
  have cast : s.1 ∈ spent past := by rw [← arm_indices]; exact List.mem_map_of_mem hit
  exact of_decide_eq_true live.2 (e ▸ cast)

/-- Name the two surviving ends of each phase row by its job and
the side of the pair. -/
def keyOf (past : List Phase) (s : Slot) : Wiring.Name :=
  let j := ownerBlue (chosen past) s.1
  (j,decide (j ≠ s.1))

/-- A target singleton outside the intervals still needs one common
clock and opposite roles at its two ends. Only exterior or invalid
ends use the extra namespace above the physical jobs. -/
noncomputable def spare (n : Nat) (blue : List Cut) (past : List Phase)
    (z : Int) : Wiring.Name :=
  if has : ∃ s : Slot, s.1 < n ∧ s.1 ∉ spent past ∧ s.1 ∈ ids blue ∧
      endpoint blue s = z then has.choose
  else (n+z.natAbs,decide (z < 0))

private theorem spare_outside (n : Nat) (b : List Cut) (past : List Phase) (z : Int) :
    n ≤ (spare n b past z).1 ∨ (spare n b past z).1 ∉ spent past := by
  unfold spare
  split
  · rename_i h
    exact .inr h.choose_spec.2.1
  · exact .inl (Nat.le_add_right _ _)

private theorem spare_injective {n : Nat} {b : List Cut} {s t : Int}
    (eq : spare n b past s = spare n b past t) : s = t := by
  unfold spare at eq
  split at eq <;> split at eq
  · rename_i a c
    rw [← a.choose_spec.2.2.2,← c.choose_spec.2.2.2,eq]
  · rename_i a _
    have := a.choose_spec.1
    rw [eq] at this
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) this)
  · rename_i _ c
    have := c.choose_spec.1
    rw [← eq] at this
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) this)
  · simp only [Prod.mk.injEq,decide_eq_decide] at eq
    omega

noncomputable def encode (xs ys : List Int) (past : List Phase) (z : Int) : Wiring.Name :=
  if hit : ∃ s ∈ arms past, endpoint (residual ys xs) (across s) = z then
    keyOf past hit.choose
  else spare xs.length (residual ys xs) past z

theorem encode_arm (vy : Valid ys)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    {s : Slot} (m : s ∈ arms past) :
    encode xs ys past (endpoint (residual ys xs) (across s)) = keyOf past s := by
  let z := endpoint (residual ys xs) (across s)
  have seen : ∃ a ∈ arms past, endpoint (residual ys xs) (across a) = z := ⟨s,m,rfl⟩
  have fresh := pre.trace.fresh (on_live xs ys)
  rw [← arm_indices] at fresh
  have hit {q} (hq : q ∈ arms past) : across q ∈ names (ids (residual ys xs)) :=
    mem_names.mpr (List.mem_filter.mp (fresh.2 (List.mem_map_of_mem hq))).1
  have same := endpoint_inj (List.nodup_append.mp (unique_ports vy xs)).2.1
    (hit seen.choose_spec.1) (hit m) seen.choose_spec.2
  have eq := Tiles.Orbit.inject_names fresh.1 seen.choose_spec.1 m (by
    change (across seen.choose).1 = (across s).1
    rw [same])
  rw [encode,dif_pos seen]
  exact congrArg _ eq

theorem encode_injective (blue : Targets xs.length past)
    {s t : Int} (e : encode xs ys past s = encode xs ys past t) : s = t := by
  have clean : ((arms past).map Prod.fst).Nodup := by
    rw [arm_indices,← spent_eq]
    exact blue.unique
  have inside {q} (m : q ∈ arms past) : (keyOf past q).1 < xs.length := by
    have m' : q.1 ∈ (chosen past).flatMap cuts := by
      rw [spent_eq,← arm_indices]
      exact List.mem_map_of_mem m
    exact blue.bound _ (List.mem_range.mp (blue.inside m'))
  have disjoint {q z} (m : q ∈ arms past) :
      keyOf past q ≠ spare xs.length (residual ys xs) past z := by
    have used : (keyOf past q).1 ∈ spent past := by
      change ownerBlue (chosen past) q.1 ∈ spent past
      rcases blue_member blue.unique q.1 with h|h
      · rw [h,← arm_indices]
        exact List.mem_map_of_mem m
      · rw [← spent_eq]
        exact h.2
    intro eq
    have h := spare_outside xs.length (residual ys xs) past z
    rw [← eq] at h
    exact (h.resolve_left (Nat.not_le_of_lt (inside m))) used
  have undo (q : Slot) :
      (if (keyOf past q).2 then partner (chosen past) (keyOf past q).1
        else (keyOf past q).1) = q.1 := by
    unfold keyOf
    dsimp only
    by_cases id : ownerBlue (chosen past) q.1 = q.1
    · simp [id]
    simp only [decide_eq_true_eq,if_pos id]
    exact ((blue_member blue.unique _).resolve_left id).1
  unfold encode at e
  split at e <;> split at e
  · rename_i a b
    have same := Tiles.Orbit.inject_names clean a.choose_spec.1 b.choose_spec.1 (by
      rw [← undo a.choose,← undo b.choose,e])
    rw [← a.choose_spec.2,← b.choose_spec.2,same]
  · rename_i a _
    exact False.elim (disjoint a.choose_spec.1 e)
  · rename_i _ b
    exact False.elim (disjoint b.choose_spec.1 e.symm)
  · exact spare_injective e

theorem encode_singleton (vy : Valid ys)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    {s : Slot} (lt : s.1 < xs.length) (free : s.1 ∉ spent past)
    (valid : s.1 ∈ ids (residual ys xs)) :
    encode xs ys past (endpoint (residual ys xs) s) = s := by
  have nd := (List.nodup_append.mp (unique_ports vy xs)).2.1
  unfold encode
  split
  · rename_i hit
    obtain ⟨a,m,e⟩ := hit
    have spent : a.1 ∈ Phases.spent past := by rw [← arm_indices]; exact List.mem_map_of_mem m
    have ok := (pre.trace.fresh (on_live xs ys)).2 spent
    have eq := endpoint_inj nd (s := across a)
      (mem_names.mpr (List.mem_filter.mp ok).1) (mem_names.mpr valid) e
    rw [← eq] at free
    exact False.elim (free spent)
  · unfold spare
    split
    · rename_i hit
      exact endpoint_inj nd (mem_names.mpr hit.choose_spec.2.2.1) (mem_names.mpr valid)
        hit.choose_spec.2.2.2
    · rename_i no
      exact False.elim (no ⟨s,lt,free,valid,rfl⟩)

def targetIds (past : List Phase) := (chosen past).map (fun r => r.a.1)

theorem targetIds_unique (blue : Targets n past) : (names (targetIds past)).Nodup := by
  have d : (targetIds past).Nodup := by
    have sub (rs : List Request) : (rs.map (fun r => r.a.1)).Sublist (rs.flatMap cuts) := by
      induction rs with
      | nil => exact .slnil
      | cons r rs ih => exact List.Sublist.cons_cons _ (.cons _ ih)
    exact (sub _).nodup blue.unique
  generalize targetIds past = ids at d ⊢
  induction ids with
  | nil => exact .nil
  | cons i ids ih =>
    rw [List.nodup_cons] at d
    change ((i,false) :: (i,true) :: names ids).Nodup
    simp [List.nodup_cons,mem_names,d.1,ih d.2]

theorem listed (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (stat : Static (Dependencies.input xs ys past (disp past)) p)
    (face : Facing xs ys past (disp past) (available p) dir)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (blue : Targets xs.length past) :
    names (targetIds past) ⊆ (us.flatMap (intervalEnds (active xs ys past) dir)).map
      (encode xs ys past) := by
  rintro ⟨i,side⟩ m
  have index : i ∈ targetIds past := mem_names.mp m
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp index
  obtain ⟨a,b,_⟩ := blue_pair blue.unique mr
  have see (s : Slot) (hit : s ∈ arms past) :
      keyOf past s ∈ (us.flatMap (intervalEnds (active xs ys past) dir)).map (encode xs ys past) :=
    List.mem_map.mpr ⟨_,paired_tips vx vy labels pre stat face part _ hit,encode_arm vy pre hit⟩
  cases side
  · simpa [keyOf,a] using see r.a (List.mem_flatMap.mpr ⟨_,mr,.head _⟩)
  · simpa [keyOf,b,r.distinct] using see r.b (List.mem_flatMap.mpr ⟨_,mr,.tail _ (.head _)⟩)

theorem ends_census (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (stat : Static (Dependencies.input xs ys past (disp past)) p)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us) :
    us.length = p.F + p.splits + (p.pieces.flatten.filter p.blocked).length := by
  have d : (available p).Nodup := List.filter_sublist.nodup pre.distinct
  have len := (IdealRows.labels part stat.ok d stat.present).length_eq
  rw [List.length_map] at len
  have count : (us.flatMap Interval.vertices).length =
      (us.flatMap Interval.steps).length + us.length := by
    clear part len
    induction us with
    | nil => rfl
    | cons a t ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,ih]
      simp only [Interval.vertices,red,List.length_append,List.length_map,List.length_singleton]
      omega
  have vertices := part.vertices.length_eq
  rw [count,len,List.length_range] at vertices
  simp only [Dependencies.input,sites,List.length_map] at vertices
  have census := active_count vx vy pre.trace
  rw [physical_size vx vy labels,← pre.pairs] at census
  have n := pre.count
  unfold size at n
  have remaining : (p.pieces.flatten.filter p.blocked).length + (available p).length =
      p.pieces.flatten.length := by
    simpa [available] using (List.filter_append_perm p.blocked p.pieces.flatten).length_eq
  have := p.live_count
  omega

end BurntLimit.Rate
