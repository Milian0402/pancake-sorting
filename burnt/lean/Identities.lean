import Rosters
import ClockLoss

/-!
Physical identities of the two rosters. Both signed versions of every
visit have distinct output ports. They can therefore be decoded by a
single inverse, independent of how rows are oriented or grouped.
-/

namespace BurntLimit.Payment
open Centers.Projection Batching Ledger Splices Tally Phases Incidences Assembly

variable {xs ys : Word} {h : Nat} {free goal : Edges}
  {disp : List Phase → Display} {past : List Phase} {bad : Nat → Bool}
  {ps : List Piece} {keep : List Nat}

def signs (w : Word) := w.flatMap (fun x => [x,-x])

private theorem port_list (es : Edges) :
    (both es).map (fun e => -e.1) = es.flatMap ports := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change List.map _ (PhaseRows.both e ++ both es) = _
    rw [List.map_append,ih]
    simp [ports,PhaseRows.both,bond]

private theorem open_list (out : Int → Int) (ws : Chain) :
    ((ws.flatMap (openings out)).map (fun e => -e.1)) =
      (signs ws.flatten).map (fun i => -out i) := by
  have one (w : Word) : (openings out w).map (fun e => -e.1) =
      (signs w).map (fun i => -out i) := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      change List.map _ (bond (out x) (-out (-x)) ++ openings out w) =
        List.map _ ([x,-x] ++ signs w)
      rw [List.map_append,List.map_append,ih]
      simp [bond]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons,List.map_append,one,ih,List.flatten_cons]
    simp only [signs,List.flatMap_append,List.map_append]

theorem Roster.port_partition (a : Roster free goal h) :
    (a.initial.flatMap ports ++ (signs a.rows.flatten).map (fun i => -a.out i)).Perm
      (free.flatMap ports) := by
  have stock := a.cuts.map (fun e => -e.1)
  rwa [List.map_append,port_list,open_list,port_list] at stock

theorem Roster.distinct (a : Roster free goal h) (nd : (free.flatMap ports).Nodup) :
    ((signs a.rows.flatten).map (fun i => -a.out i)).Nodup :=
  (List.nodup_append.mp (a.port_partition.symm.nodup nd)).2.1

private theorem valid_signs (w : Word) (nd : (signs w).Nodup) : Valid w := by
  induction w with
  | nil => simp [Valid]
  | cons x w ih =>
    change (x :: -x :: signs w).Nodup at nd
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons,not_or] at nd
    have tail := ih nd.2.2
    refine ⟨List.nodup_cons.mpr ⟨?_,tail.1⟩,?_⟩
    · intro m
      obtain ⟨y,my,e⟩ := List.mem_map.mp m
      have hit : y ∈ signs w := List.mem_flatMap.mpr ⟨y,my,.head _⟩
      rcases Int.natAbs_eq_natAbs_iff.mp e with rfl|e
      · exact nd.1.2 hit
      · exact nd.2.1 (e ▸ hit)
    · rw [List.mem_cons,not_or]
      exact ⟨fun eq => nd.1.1 (by rw [← eq]; rfl),tail.2⟩

theorem Roster.single_use (a : Roster free goal h) (nd : (free.flatMap ports).Nodup) :
    Valid a.rows.flatten :=
  valid_signs _ ((a.distinct nd).of_map _ fun _ _ ne eq => ne (by rw [eq]))

private theorem inverse (w : Word) (f : Int → Int) (nd : (w.map f).Nodup) :
    ∃ g : Int → Int, ∀ i ∈ w, g (f i) = i := by
  induction w with
  | nil => exact ⟨id,by simp⟩
  | cons x w ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨g,left⟩ := ih nd.2
    refine ⟨fun y => if y = f x then x else g y,?_⟩
    intro i mi
    rcases List.mem_cons.mp mi with rfl|m
    · simp
    · have ne : f i ≠ f x := fun e => nd.1 (List.mem_map.mpr ⟨i,m,e⟩)
      simp [ne,left _ m]

/-- A decoder for the new top after any orientation of a visit. -/
theorem Roster.decoder (a : Roster free goal h) (nd : (free.flatMap ports).Nodup) :
    ∃ cutID : Int → Int, ∀ i ∈ a.rows.flatten,
      cutID (-a.out i) = i ∧ cutID (-a.out (-i)) = -i := by
  obtain ⟨g,left⟩ := inverse _ _ (a.distinct nd)
  exact ⟨g,fun i m =>
    ⟨left i (List.mem_flatMap.mpr ⟨i,m,.head _⟩),
     left (-i) (List.mem_flatMap.mpr ⟨i,m,.tail _ (.head _)⟩)⟩⟩

theorem active_ports (v : Valid xs) (u : Valid ys)
    (ok : Admissible xs ys disp h past bad ps keep) :
    ((active xs ys past).flatMap ports).Nodup := by
  have nd := (List.nodup_append.mp (unique_ports v ys)).2.1
  have e := (red_perm v u ok).flatMap_right ports
  rw [List.flatMap_append] at e
  exact (List.nodup_append.mp (e.nodup nd)).2.1

theorem unpicked_ports (u : Valid ys)
    (ok : Admissible xs ys disp h past bad ps keep) :
    ((unpicked xs ys keep).flatMap ports).Nodup := by
  have nd := (List.nodup_append.mp (unique_ports u xs)).2.1
  have e := (blue_perm u ok).flatMap_right ports
  rw [List.flatMap_append] at e
  exact (List.nodup_append.mp (e.nodup nd)).2.1

variable {a : Roster free goal h}

/-- Turning, reordering and withdrawing whole rows preserves single
use across the retained and withdrawn lists together. -/
theorem Trim.distinct (t : Trim a) (nd : (free.flatMap ports).Nodup) :
    ((signs (t.live ++ t.gone).flatten).map (fun i => -a.out i)).Nodup := by
  let all : Trim a := ⟨t.live ++ t.gone, [], by simpa using t.cover⟩
  have inv := (all.inventory []).map (fun e => -e.1)
  rw [List.map_append,open_list,port_list,port_list,List.append_nil] at inv
  exact (List.nodup_append.mp (inv.symm.nodup nd)).1

theorem Trim.single_use (t : Trim a) (nd : (free.flatMap ports).Nodup) :
    Valid (t.live.flatten ++ t.gone.flatten) := by
  rw [← List.flatten_append]
  exact valid_signs _ ((t.distinct nd).of_map _ fun _ _ ne eq => ne (by rw [eq]))

theorem Trim.gone_once (t : Trim a) (nd : (free.flatMap ports).Nodup) :
    (t.gone.flatten.map Int.natAbs).Nodup := by
  have once := (t.single_use nd).1
  rw [List.map_append] at once
  exact (List.nodup_append.mp once).2.1

variable {p : Pool xs.length h} {copies W D M i : Nat}
  {clk : Assembly.Clocks p copies W D M}

/-- Build the two reference rosters for this particular clock outcome. -/
theorem trial_rosters (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ready : Physical.Prepared xs ys disp h past bad ps p)
    (good : Physical.Good disp ys past bad ps clk i)
    (ord : Positioned (disp past)) (hp : 2 ≤ h) :
    let keys := p.kept copies i
    ∃ (a : Roster (active xs ys past) (picked xs ys keys) h)
      (b : Roster (unpicked xs ys keys) (Incidences.installed xs ys past) h),
      a.initial = (IdealRows.changes xs ys past (disp past) h).map (atCut (active xs ys past)) ∧
      b.initial = (IdealRows.exterior xs ys).map (atCut (residual ys xs)) ∧
      a.out = PhaseRows.out (active xs ys past) ∧ b.out = PhaseRows.out (residual ys xs) ∧
      Valid a.rows.flatten ∧ Valid b.rows.flatten := by
  have sub := Tally.selected v u labels ready good.mem
  obtain ⟨left,right,f,s,r,t⟩ := rosters_exact v u labels good.contacts ord hp sub
  exact ⟨left,right,f,s,r,t,left.single_use (active_ports v u good.contacts),
    right.single_use (unpicked_ports u good.contacts)⟩

def visitIndex (x : Int) := x.natAbs - 1

private theorem index_opening (es : Edges) {x : Int} (ne : x ≠ 0) :
    (bond (PhaseRows.out es x) (-PhaseRows.out es (-x))).Perm
      (PhaseRows.both (atCut es (visitIndex x))) := by
  cases x with
  | ofNat x =>
    cases x with
    | zero => exact False.elim (ne rfl)
    | succ i =>
      change (bond (atCut es i).1 (- -(atCut es i).2)).Perm (PhaseRows.both (atCut es i))
      rw [Int.neg_neg]
      exact .refl _
  | negSucc i =>
    change (bond (-(atCut es i).2) (-(atCut es i).1)).Perm (PhaseRows.both (atCut es i))
    simp only [bond,PhaseRows.both,Int.neg_neg]
    exact .swap _ _ _

private theorem row_openings (es : Edges) (ws : Chain) (ne : 0 ∉ ws.flatten) :
    (ws.flatMap (openings (PhaseRows.out es))).Perm
      (both ((ws.flatten.map visitIndex).map (atCut es))) := by
  have eq : ws.flatMap (openings (PhaseRows.out es)) =
      openings (PhaseRows.out es) ws.flatten := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.flatMap_cons,List.flatten_cons,openings_cat,ih (by simp_all)]
  rw [eq]
  generalize ws.flatten = w at ne ⊢
  induction w with
  | nil => exact .nil
  | cons x w ih =>
    rw [List.mem_cons,not_or] at ne
    rw [List.map_cons,List.map_cons]
    exact (index_opening es (Ne.symm ne.1)).append (ih ne.2)

private theorem full_index {es : Edges} {is : List Nat} (nd : (es.flatMap ports).Nodup)
    (inv : (both (is.map (atCut es))).Perm (both es)) : is.Perm (ids es) := by
  have uniq := inv.symm.nodup (both_nodup nd)
  have no : (0,0) ∉ is.map (atCut es) := by
    intro m
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp m
    rw [eq,both_append] at uniq
    have := (List.nodup_append.mp uniq).2.1
    simp [both,PhaseRows.both,bond] at this
  have sub : is ⊆ ids es := by
    intro i mi
    apply List.mem_range.mpr
    apply Classical.byContradiction
    intro ng
    exact no (List.mem_map.mpr ⟨i,mi,by
      simp [atCut,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt ng)]⟩)
  have len := inv.length_eq
  rw [both_length,both_length,List.length_map] at len
  have q := inv.map (fun e => -e.1)
  rw [port_list,port_list] at q
  have once : is.Nodup := (ports_nodup (q.symm.nodup nd)).of_map _ fun _ _ ne eq => ne (by rw [eq])
  have eq : is.length = (ids es).length := by simp [ids]; omega
  have split := remove_reserved (show (ids es).Nodup from List.nodup_range) once sub
  have n := split.length_eq
  rw [List.length_append,eq] at n
  have empty := List.eq_nil_of_length_eq_zero
    (show ((ids es).filter (fun e => e ∉ is)).length = 0 by omega)
  rw [empty,List.append_nil] at split
  exact split.symm

/-- Every residual index occurs exactly once as a reservation, an
initial split or a visit. This rules out fallback indices of atCut. -/
theorem Roster.indices (a : Roster free goal h) {es : Edges} {held split : List Nat}
    (nd : (es.flatMap ports).Nodup) (inventory : es.Perm (held.map (atCut es) ++ free))
    (start : a.initial = split.map (atCut es)) (out : a.out = PhaseRows.out es) :
    (held ++ split ++ a.rows.flatten.map visitIndex).Perm (ids es) := by
  have inv := inventory.flatMap_right ports
  rw [List.flatMap_append] at inv
  have valid := a.single_use (List.nodup_append.mp (inv.nodup nd)).2.1
  have cuts := a.cuts
  rw [start,out] at cuts
  have all := inventory.flatMap_right PhaseRows.both
  rw [List.flatMap_append] at all
  apply full_index nd
  rw [List.map_append,List.map_append,both_append,both_append,List.append_assoc]
  have eq := (row_openings es a.rows valid.2).symm.append_left (both (split.map (atCut es)))
  exact ((eq.trans cuts).append_left _).trans all.symm

theorem input_indices (v : Valid xs) (u : Valid ys)
    (ok : Admissible xs ys disp h past bad ps keep)
    (a : Roster (active xs ys past) (picked xs ys keep) h)
    (start : a.initial = (IdealRows.changes xs ys past (disp past) h).map (atCut (active xs ys past)))
    (out : a.out = PhaseRows.out (active xs ys past)) :
    (IdealRows.changes xs ys past (disp past) h ++ a.rows.flatten.map visitIndex).Perm
      (ids (active xs ys past)) :=
  a.indices (held := []) (active_ports v u ok) (.refl _) start out

theorem goal_indices (u : Valid ys) (ok : Admissible xs ys disp h past bad ps keep)
    (b : Roster (unpicked xs ys keep) (Incidences.installed xs ys past) h)
    (start : b.initial = (IdealRows.exterior xs ys).map (atCut (residual ys xs)))
    (out : b.out = PhaseRows.out (residual ys xs)) :
    (keep ++ IdealRows.exterior xs ys ++ b.rows.flatten.map visitIndex).Perm
      (ids (residual ys xs)) :=
  b.indices (List.nodup_append.mp (unique_ports u xs)).2.1 (blue_perm u ok) start out

private theorem key_indices (ws : Chain) :
    ((ws.map blockKey).flatten.map visitIndex).Perm (ws.flatten.map visitIndex) := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_cons,List.map_append,List.map_append]
    apply List.Perm.append _ ih
    unfold blockKey
    split
    · exact .refl _
    · rw [flip,List.map_map,List.map_reverse]
      have eq : visitIndex ∘ Neg.neg = visitIndex := by
        funext x
        simp [visitIndex]
      rw [eq]
      exact List.reverse_perm _

theorem Trim.indices (t : Trim a) :
    (t.live.flatten.map visitIndex ++ t.gone.flatten.map visitIndex).Perm
      (a.rows.flatten.map visitIndex) := by
  rw [← List.map_append,← List.flatten_append]
  exact (key_indices _).symm.trans ((t.cover.flatten.map visitIndex).trans (key_indices _))

theorem index_once {ws : Word} (ok : Valid ws) : (ws.map visitIndex).Nodup := by
  induction ws with
  | nil => exact .nil
  | cons x ws ih =>
    simp only [Valid,List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ok
    apply List.nodup_cons.mpr
    refine ⟨?_,ih ⟨ok.1.2,ok.2.2⟩⟩
    intro m
    obtain ⟨y,my,e⟩ := List.mem_map.mp m
    have := ok.2.1
    have neg : 0 ≠ y := fun eq => ok.2.2 (eq ▸ my)
    unfold visitIndex at e
    exact ok.1.1 (List.mem_map.mpr ⟨y,my,by omega⟩)

theorem Trim.gone_indices (t : Trim a) (nd : (free.flatMap ports).Nodup) :
    (t.gone.flatten.map visitIndex).Nodup :=
  (List.nodup_append.mp (t.indices.symm.nodup (index_once (a.single_use nd)))).2.1

/-- Encode a visit by a row identifier and one bit for the first or
second occurrence of that row. -/
private theorem encode (w : List Nat) (f : Nat → Nat) (nd : w.Nodup)
    (cap : ∀ j, (w.map f).count j ≤ 2) :
    ∃ g : Nat → Nat, (w.map g).Nodup ∧ ∀ x ∈ w,
      2*f x ≤ g x ∧ g x < 2*f x + (w.map f).count (f x) := by
  induction w with
  | nil => exact ⟨id,by simp⟩
  | cons x w ih =>
    rw [List.nodup_cons] at nd
    have small : ∀ j, (w.map f).count j ≤ 2 := by
      intro j
      specialize cap j
      rw [List.map_cons,List.count_cons] at cap
      split at cap <;> omega
    obtain ⟨g,uniq,range⟩ := ih nd.2 small
    let enc := fun i => if i = x then 2*f x + (w.map f).count (f x) else g i
    have same : ∀ i ∈ w, enc i = g i := by
      intro i mi
      have ne : i ≠ x := fun e => nd.1 (e ▸ mi)
      simp [enc,ne]
    refine ⟨enc,?_,?_⟩
    · rw [List.map_cons,List.map_inj_left.mpr same,List.nodup_cons]
      refine ⟨?_,uniq⟩
      intro m
      obtain ⟨i,mi,eq⟩ := List.mem_map.mp m
      have h := range i mi
      simp only [enc,↓reduceIte] at eq
      have := small (f i)
      specialize cap (f x)
      rw [List.map_cons,List.count_cons_self] at cap
      have z : f i = f x := by omega
      rw [z] at h
      omega
    · intro i mi
      rcases List.mem_cons.mp mi with rfl|m
      · simp [enc]
      · rw [same _ m,List.map_cons,List.count_cons]
        have := range i m
        split <;> omega

theorem Trim.encode_tags (t : Trim a) (nd : (free.flatMap ports).Nodup) (f : Nat → Nat)
    (cap : ∀ j, ((t.gone.flatten.map visitIndex).map f).count j ≤ 2) :
    ∃ tag : Int → Nat, (t.gone.flatten.map tag).Nodup ∧
      ∀ i ∈ t.gone.flatten, tag i / 2 = f (visitIndex i) := by
  obtain ⟨g,uniq,range⟩ := encode _ f (t.gone_indices nd) cap
  rw [List.map_map] at uniq
  refine ⟨g ∘ visitIndex,uniq,?_⟩
  intro i mi
  have := range (visitIndex i) (List.mem_map_of_mem mi)
  specialize cap (f (visitIndex i))
  rw [Function.comp_apply]
  omega

end BurntLimit.Payment
