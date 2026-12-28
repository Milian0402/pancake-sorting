import PhaseRows
import Physical

/-!
Physical bond inventories for the two schedules. A cut contributes two
directed bonds, one in each orientation. Common bonds are counted once
in the shared inventory, including when adjacent contractions overlap.
-/
namespace BurntLimit.Tally
open Phases Incidences Ledger

variable {xs ys : List Int} {disp : List Phase → Display} {h : Nat}
    {past : List Phase} {bad : Nat → Bool} {ps : List Piece} {keep : List Nat}

def both (es : Edges) := es.flatMap PhaseRows.both
def common (xs ys : List Int) := both (shared xs ys)

theorem both_length (es : Edges) : (both es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (PhaseRows.both e ++ both es).length = _
    rw [List.length_append,ih]
    simp [PhaseRows.both,Batching.bond]
    omega

theorem common_length (a : Admissible xs ys disp h past bad ps keep) :
    (common xs ys).length = 2*(xs.length-size xs ys) := by
  rw [common,both_length]
  have eq := a.total
  change _ + (shared xs ys).length = _ at eq
  omega

private theorem left_ends (es : Edges) :
    (both es).map (fun e => -e.1) = es.flatMap ports := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change List.map _ (PhaseRows.both e ++ both es) = _
    rw [List.map_append,ih]
    simp [ports,PhaseRows.both,Batching.bond]

theorem both_nodup {es : Edges} (nd : (es.flatMap ports).Nodup) : (both es).Nodup := by
  rw [← left_ends] at nd
  exact nd.of_map _ (fun a b ne eq => ne (by rw [eq]))

theorem ports_nodup {es : Edges} (nd : (es.flatMap ports).Nodup) : es.Nodup := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    exact List.nodup_cons.mpr ⟨fun hm =>
      nd.2.2 _ (.head _) _ (List.mem_flatMap.mpr ⟨e,hm,.head _⟩) rfl,ih nd.2.1⟩

private theorem directed_nd (v : Valid xs) : ((directed xs).flatMap ports).Nodup := by
  have nd := (List.nodup_append.mp (unique_ports v [])).2.1
  have e : residual xs [] = directed xs := by
    apply List.filter_eq_self.mpr
    simp [bonds,directed,flip]
  rwa [e] at nd

private theorem snoc (p : List Int) (a b : Int) :
    directed (p ++ [a,b]) = directed (p ++ [a]) ++ [(a,b)] := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    cases p with
    | nil => rfl
    | cons d p =>
      simp only [List.cons_append,directed] at ih ⊢
      rw [ih]

theorem bonds_both (xs : List Int) : (bonds xs).Perm (both (directed xs)) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => exact .nil
    | cons b xs =>
      have t : flip (a::b::xs) = flip xs ++ [-b,-a] := by simp [flip]
      have r : flip (b::xs) = flip xs ++ [-b] := by simp [flip]
      rw [bonds,t,snoc,← r,directed,List.cons_append,← List.append_assoc]
      exact List.Perm.cons _ ((List.perm_append_comm (l₁ := bonds (b::xs))).trans
        (List.Perm.cons _ ih))

theorem bonds_partition (xs ys : List Int) :
    (bonds xs).Perm (common xs ys ++ both (residual xs ys)) := by
  have p := (List.filter_append_perm (fun e => decide (e ∈ bonds ys))
    (directed xs)).flatMap_right PhaseRows.both
  rw [List.flatMap_append] at p
  exact (bonds_both xs).trans p.symm

private theorem eq_of_mem {α : Type} [BEq α] [LawfulBEq α] {es fs : List α} (nd : es.Nodup) (fd : fs.Nodup)
    (same : ∀ i, i ∈ es ↔ i ∈ fs) : es.Perm fs := by
  apply List.perm_iff_count.mpr
  intro i
  have := List.nodup_iff_count.mp nd i
  have := List.nodup_iff_count.mp fd i
  specialize same i
  rw [← List.count_pos_iff,← List.count_pos_iff] at same
  omega

private theorem common_nd (v : Valid xs) (ys : List Int) : (common xs ys).Nodup :=
  (List.nodup_append.mp ((both_nodup (directed_nd v)).perm
    ((bonds_both xs).symm.trans (bonds_partition xs ys)))).1

theorem mem_common {e : Cut} :
    e ∈ common xs ys ↔ e ∈ bonds xs ∧ e ∈ bonds ys := by
  constructor
  · intro m
    obtain ⟨⟨a,b⟩,h,p⟩ := List.mem_flatMap.mp m
    obtain ⟨l,r⟩ := List.mem_filter.mp h
    have left : (a,b) ∈ bonds xs := List.mem_append_left _ l
    have right : (a,b) ∈ bonds ys := of_decide_eq_true r
    simp only [PhaseRows.both,Batching.bond,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl
    · exact ⟨left,right⟩
    · exact ⟨Fragments.swap left,Fragments.swap right⟩
  · rintro ⟨m,n⟩
    obtain ⟨⟨a,b⟩,l,p⟩ := List.mem_flatMap.mp ((bonds_both xs).subset m)
    have r : (a,b) ∈ bonds ys := by
      simp only [PhaseRows.both,Batching.bond,List.mem_cons,List.not_mem_nil,or_false] at p
      rcases p with rfl|rfl
      · exact n
      · simpa using Fragments.swap n
    exact List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨l,decide_eq_true r⟩,p⟩

theorem common_perm (v : Valid xs) (u : Valid ys) :
    (common ys xs).Perm (common xs ys) :=
  eq_of_mem (common_nd u _) (common_nd v _) fun _ => by rw [mem_common,mem_common,and_comm]

/-- The order of the reservations need not agree with the order of the
cuts in the source word. -/
theorem remove_reserved {α : Type} [BEq α] [LawfulBEq α] {es fs : List α} (nd : es.Nodup) (fd : fs.Nodup) (sub : fs ⊆ es) :
    es.Perm (fs ++ es.filter (fun e => e ∉ fs)) := by
  have eq := eq_of_mem fd (List.filter_sublist.nodup nd)
    (fs := es.filter (fun e => decide (e ∈ fs))) (by intro i; simp; exact fun m => sub m)
  have p := (List.filter_append_perm (fun e => decide (e ∈ fs)) es).symm
  simp only [decide_not]
  exact p.trans (eq.symm.append_right _)

def unpicked (xs ys : List Int) (keep : List Nat) :=
  (residual ys xs).filter (fun e => e ∉ picked xs ys keep)

theorem red_perm (v : Valid xs) (u : Valid ys)
    (a : Admissible xs ys disp h past bad ps keep) :
    (residual xs ys).Perm (installed xs ys past ++ active xs ys past) :=
  remove_reserved (List.filter_sublist.nodup (ports_nodup (directed_nd v)))
    (installed_spec u a.trace).1 a.red

theorem blue_perm (u : Valid ys) (a : Admissible xs ys disp h past bad ps keep) :
    (residual ys xs).Perm (picked xs ys keep ++ unpicked xs ys keep) :=
  remove_reserved (List.filter_sublist.nodup (ports_nodup (directed_nd u)))
    (List.nodup_append.mp (ports_nodup a.matching)).2.1 a.blue

theorem unpicked_length (u : Valid ys) (a : Admissible xs ys disp h past bad ps keep) :
    (unpicked xs ys keep).length + keep.length + 1 = size xs ys := by
  have n := (blue_perm u a).length_eq
  rw [List.length_append,picked,List.length_map] at n
  unfold size
  omega

theorem active_length (v : Valid xs) (u : Valid ys)
    (a : Admissible xs ys disp h past bad ps keep) :
    (active xs ys past).length + countPairs past + 1 = size xs ys := by
  have ne : xs ≠ [] := by
    have := a.total
    unfold size at this
    rintro rfl
    simp at this
  have := a.total
  rw [active_count v u a.trace]
  have := residual_count ne ys
  omega

theorem red_inventory (v : Valid xs) (u : Valid ys)
    (a : Admissible xs ys disp h past bad ps keep) :
    (bonds xs).Perm (common xs ys ++ both (installed xs ys past) ++ both (active xs ys past)) := by
  have p := (red_perm v u a).flatMap_right PhaseRows.both
  rw [List.flatMap_append] at p
  rw [List.append_assoc]
  exact (bonds_partition xs ys).trans (p.append_left _)

theorem blue_inventory (v : Valid xs) (u : Valid ys)
    (a : Admissible xs ys disp h past bad ps keep) :
    (bonds ys).Perm (common xs ys ++ both (picked xs ys keep) ++ both (unpicked xs ys keep)) := by
  have p := (blue_perm u a).flatMap_right PhaseRows.both
  rw [List.flatMap_append] at p
  rw [List.append_assoc]
  exact (bonds_partition ys xs).trans ((common_perm v u).append p)

/-- After the common and side-specific contractions, count each remaining
cut exactly once in its original orientation. -/
theorem inventory (v : Valid xs) (u : Valid ys)
    (a : Admissible xs ys disp h past bad ps keep) :
    ∃ red blue : Edges,
      (bonds xs).Perm (common xs ys ++ both (installed xs ys past) ++ both red) ∧
      (bonds ys).Perm (common xs ys ++ both (picked xs ys keep) ++ both blue) ∧
      red.length + countPairs past + 1 = size xs ys ∧
      blue.length + keep.length + 1 = size xs ys :=
  ⟨_,_,red_inventory v u a,blue_inventory v u a,active_length v u a,unpicked_length u a⟩

variable {N : Nat}

theorem split_length (t : Trace disp (requests xs ys) N h past) :
    (retained xs ys past).length + 2 * countPairs past + initialSplits xs ys + 1 =
      size xs ys := by
  unfold retained initial initialSplits size
  rw [t.live_count (on_live xs ys) (start_nodup _ _),start_size]

theorem selected (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    {p : Assembly.Pool xs.length h} (q : Physical.Prepared xs ys disp h past bad ps p)
    {copies i : Nat} (hi : i ∈ p.trials copies) :
    p.kept copies i ⊆ retained xs ys past := by
  have ord : p.pieces.flatten.Perm (retained xs ys past) := by
    rw [q.order,flatten_pieces,q.partition]
    exact physical_tails v u labels q.trace
  have incl : (p.kept copies i).Sublist p.pieces.flatten :=
    (Trimming.prune_sublist _ _ _ _ _ _).trans
      ((picks_sublist (choice_mem p hi)).trans List.filter_sublist)
  exact incl.subset.trans ord.subset

private theorem eq_full {es fs : Edges} (nd : es.Nodup) (sub : es ⊆ fs)
    (len : es.length = fs.length) : fs.Perm es := by
  induction es generalizing fs with
  | nil => rw [List.eq_nil_of_length_eq_zero len.symm]
  | cons e es ih =>
    obtain ⟨nm,d⟩ := List.nodup_cons.mp nd
    have m : e ∈ fs := sub (.head _)
    apply (List.perm_cons_erase m).trans
    apply List.Perm.cons
    apply ih d
    · intro f mf
      have ne : f ≠ e := fun g => nm (g ▸ mf)
      exact (List.mem_erase_of_ne ne).mpr (sub (.tail _ mf))
    · rw [List.length_erase_of_mem m]
      simp at len
      omega

private theorem exclusive {e : Cut} (m : e ∈ both (residual xs ys)) :
    e ∉ bonds ys := by
  obtain ⟨⟨a,b⟩,h,q⟩ := List.mem_flatMap.mp m
  have g : (a,b) ∉ bonds ys := by simpa using (List.mem_filter.mp h).2
  simp only [PhaseRows.both,Batching.bond,List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl
  · exact g
  · exact fun z => g (by simpa using Fragments.swap z)

private theorem subset_both {es fs : Edges} (s : es ⊆ fs) : both es ⊆ both fs := by
  intro i m
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨e,s he,h⟩

/-- All common pieces, installed red contacts and reserved blue contacts
are disjoint as directed bond lists. -/
theorem target_nd (v : Valid xs) (u : Valid ys)
    (t : Trace disp (requests xs ys) N h past)
    (nd : keep.Nodup) (sub : keep ⊆ retained xs ys past) :
    (common xs ys ++ both (installed xs ys past) ++ both (picked xs ys keep)).Nodup := by
  have adj := both_nodup (end_disjoint v u t nd sub)
  rw [both,List.flatMap_append] at adj
  rw [List.append_assoc,List.nodup_append]
  refine ⟨common_nd v ys,adj,?_⟩
  intro i mi j mj e
  subst j
  rcases List.mem_append.mp mj with l|r
  · exact exclusive (subset_both (installed_spec u t).2.1 l) (mem_common.mp mi).2
  · exact exclusive (subset_both (picked_sub sub) r) (mem_common.mp mi).1

private theorem present_both {ds : Orientation.Paths} {es : Edges}
    (seen : ∀ e ∈ es, Orientation.present ds e) : both es ⊆ ds.flatMap bonds := by
  intro i m
  obtain ⟨⟨a,b⟩,h,q⟩ := List.mem_flatMap.mp m
  obtain ⟨w,hw,g⟩ := List.mem_flatMap.mp (seen _ h)
  refine List.mem_flatMap.mpr ⟨_,hw,?_⟩
  simp only [PhaseRows.both,Batching.bond,List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl
  · exact g
  · exact Fragments.swap g

/-- All surviving edges of a realized target are accounted for. The
outside splits and the two cuts per red contact are counted exactly. -/
theorem after_phases (v : Valid xs) (u : Valid ys)
    (t : Trace disp (requests xs ys) N h past)
    {ds : Orientation.Paths} (run : Orientation.Execution xs ys past ds)
    (count : ds.length = initialSplits xs ys + 1 + countPairs past) :
    (ds.flatMap bonds).Perm (common xs ys ++ both (installed xs ys past) ++
      both (picked xs ys (retained xs ys past))) := by
  have cov := run.covers u t
  apply eq_full (target_nd v u t (retained_nodup _ _ _) (List.Subset.refl _))
  · intro e m
    rcases List.mem_append.mp m with a|b
    · rcases List.mem_append.mp a with c|f
      · exact present_both (es := shared xs ys) (fun _ z =>
          cov.common _ (List.mem_filter.mp z).1 (of_decide_eq_true (List.mem_filter.mp z).2)) c
      · exact present_both cov.added f
    · apply present_both (es := picked xs ys (retained xs ys past)) _ b
      intro q hq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
      exact cov.live i hi
  · obtain ⟨is,_,motion⟩ := run.account
    have pieces := motion.count
    have len := (PhaseRows.conservation motion).length_eq
    change (ds.flatMap bonds ++ is.flatMap _).length =
      ([ys].flatMap bonds ++ both (installed xs ys past)).length at len
    have cut : is.flatMap (fun i => PhaseRows.both (atCut (residual ys xs) i)) =
        both (picked xs ys is) := by rw [picked,both,List.flatMap_map]
    rw [cut,List.length_append,List.length_append,both_length,both_length,picked,
      List.length_map,List.flatMap_cons,List.flatMap_nil,List.append_nil] at len
    have orig := (bonds_partition ys xs).length_eq
    rw [List.length_append, (common_perm v u).length_eq,both_length] at orig
    have n := split_length t
    unfold size at n
    have f := (installed_spec u t).2.2
    rw [List.length_append,List.length_append,both_length,both_length,picked,List.length_map]
    rw [List.length_cons,List.length_nil] at pieces
    omega

def unused (xs ys : List Int) (past : List Phase) (keep : List Nat) :=
  (retained xs ys past).filter (fun i => i ∉ keep)

def base (xs ys : List Int) (past : List Phase) (keep : List Nat) :=
  common xs ys ++ both (installed xs ys past) ++ both (picked xs ys keep)

/-- The target plan visits both cuts per selected pair and every
remaining live cut outside the chosen blue set. -/
theorem target_count (t : Trace disp (requests xs ys) N h past)
    (nd : keep.Nodup) (sub : keep ⊆ retained xs ys past) :
    2 * countPairs past + (unused xs ys past keep).length + keep.length +
      (initialSplits xs ys + 1) = size xs ys := by
  have rest := (remove_reserved (retained_nodup _ _ _) nd sub).length_eq
  rw [List.length_append] at rest
  unfold unused
  have := split_length t
  omega

/-- After all selected red rows have been executed, open exactly the
unselected live blue cuts. The resulting signed paths realize the
common inventory and their number H satisfies H + |E| + |F| = N. -/
theorem target_paths (v : Valid xs) (u : Valid ys)
    (t : Trace disp (requests xs ys) N h past)
    {ds : Orientation.Paths} (run : Orientation.Execution xs ys past ds)
    (count : ds.length = initialSplits xs ys + 1 + countPairs past)
    (nd : keep.Nodup) (sub : keep ⊆ retained xs ys past) :
    ∃ ts : Orientation.Paths,
      Orientation.Motion (residual ys xs) ds (unused xs ys past keep) [] ts ∧
      (ts.flatMap bonds).Perm (base xs ys past keep) ∧
      ts.length + keep.length + countPairs past = size xs ys := by
  let rest := unused xs ys past keep
  have live : rest ⊆ retained xs ys past := List.filter_sublist.subset
  have valid : rest ⊆ ids (residual ys xs) :=
    fun _ m => (List.mem_filter.mp (List.mem_filter.mp (live m)).1).1
  obtain ⟨ts,act,_,n,_⟩ := Orientation.split_many (ds := ds) u xs
    (List.filter_sublist.nodup (retained_nodup _ _ _)) valid
    (fun _ m => (run.covers u t).live _ (live m))
  have before := after_phases v u t run count
  have perm : (retained xs ys past).Perm (keep ++ rest) :=
    remove_reserved (retained_nodup _ _ _) nd sub
  have order := (perm.map (atCut (residual ys xs))).flatMap_right PhaseRows.both
  rw [List.map_append,List.flatMap_append] at order
  refine ⟨ts,act,?_,?_⟩
  · have eq := PhaseRows.conservation act
    rw [List.flatMap_nil,List.append_nil] at eq
    apply (List.perm_append_right_iff (both (picked xs ys rest))).mp
    unfold base
    rw [List.append_assoc (common xs ys ++ both (installed xs ys past))]
    have eq' : (ts.flatMap bonds ++ both (picked xs ys rest)).Perm (ds.flatMap bonds) := by
      rw [picked,both,List.flatMap_map]
      exact eq
    exact eq'.trans (before.trans (order.append_left _))
  · have := target_count t nd sub
    change ts.length = ds.length + (unused xs ys past keep).length at n
    omega

end BurntLimit.Tally
