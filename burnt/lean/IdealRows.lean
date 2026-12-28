import Tally
import Wiring

/-!
Physical row inventories before clock omissions. These rows prescribe
the bonds that each traversal opens and makes. Realizing a family of
rows simultaneously still requires a legal schedule.
-/
namespace BurntLimit.IdealRows
open Phases Incidences Ledger Tally Batching Dependencies
open Wiring (Interval StringOf)
open PhaseRows (name opposite out)
open Centers.Projection (Word)

variable {xs ys : List Int} {d : Display} {past : List Phase}
  {keep : List Nat} {h x y z i j : Nat}

def opened (red : Edges) (i : Nat) := PhaseRows.both (atCut red i)
def openedAll (red : Edges) (is : List Nat) := is.flatMap (opened red)

private theorem opens (red : Edges) (i : Nat) (r : Bool) :
    (openings (out red) [name (i,r)]).Perm (opened red i) := by
  rw [openings,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    ← PhaseRows.name_opp,PhaseRows.output,PhaseRows.output]
  cases r
  · simp [opened,PhaseRows.both,opposite,endpoint]
  · simp [opened,PhaseRows.both,opposite,endpoint,bond]
    exact .swap _ _ _

private theorem toEnd {s : Slot} {r : Bool}
    (m : side xs ys past x r = some s) :
    endpoint (active xs ys past) (x,r) = endpoint (residual ys xs) s := by
  unfold side at m
  obtain ⟨e,he,eq⟩ := Option.bind_eq_some_iff.mp m
  rw [(lookup_sound eq).2]
  simp [endpoint,atCut,List.getD_eq_getElem?_getD,he]

private theorem label {s : Slot} (a : At (input xs ys past d) x s) :
    ∃ r, side xs ys past x r = some s :=
  (side_of_slot a).elim (fun p => ⟨true,p⟩) (fun p => ⟨false,p⟩)

private theorem makes {r s : Bool}
    (a : side xs ys past x r = some (tailSlot d i))
    (b : side xs ys past y (!s) = some (headSlot d i)) :
    let f := out (active xs ys past)
    (bond (f (name (x,r))) (-f (-name (y,s)))).Perm (opened (residual ys xs) i) := by
  dsimp only
  rw [← PhaseRows.name_opp,PhaseRows.output,PhaseRows.output,opposite,toEnd a,toEnd b,
    Int.neg_neg]
  cases e : d.reversed i
  · simp [endpoint,tailSlot,headSlot,e,opened,PhaseRows.both,bond]
    exact .swap _ _ _
  · simp [endpoint,tailSlot,headSlot,e,opened,PhaseRows.both]

private theorem traversal {qs : List Timing.Link}
    (path : StringOf (input xs ys past d) keep x z qs)
    (start : Bool → Prop)
    (choice : ∃ r, start r)
    (compatible : ∀ i r, side xs ys past x r = some (tailSlot d i) → start r) :
    ∃ r t, start r ∧
      let w := name (x,r) :: t
      w.length = qs.length + 1 ∧
      (openings (out (active xs ys past)) w).Perm
        (openedAll (active xs ys past) (Wiring.red qs z)) ∧
      (internal (out (active xs ys past)) w).Perm
        (openedAll (residual ys xs) (qs.map Timing.Link.blue)) := by
  induction path generalizing start with
  | point x =>
    obtain ⟨r,h⟩ := choice
    refine ⟨r,[],h,rfl,?_,.nil⟩
    simpa [openedAll,Wiring.red] using opens (active xs ys past) x r
  | @next x i y z qs edge _ ih =>
    obtain ⟨r,hr⟩ := label edge.2.1
    obtain ⟨s,hs⟩ := label edge.2.2
    have comp (q : Nat) (w : Bool) (g : side xs ys past y w = some (tailSlot d q)) :
        side xs ys past y (!w) = some (headSlot d i) := by
      have ne : w ≠ s := by
        intro eq
        subst w
        have both := Option.some.inj (g.symm.trans hs)
        change tailSlot d q = headSlot d i at both
        simp [tailSlot,headSlot] at both
        obtain ⟨rfl,e⟩ := both
        simp at e
      rw [show (!w) = s by cases w <;> cases s <;> simp_all only [Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false]]
      exact hs
    obtain ⟨v,t,hv,len,op,mk⟩ :=
      ih (fun v => side xs ys past y (!v) = some (headSlot d i))
        ⟨!s,by simpa using hs⟩ comp
    refine ⟨r, name (y,v)::t, compatible i _ hr,?_,?_,?_⟩
    · exact congrArg Nat.succ len
    · have h := (opens (active xs ys past) x r).append op
      simp only [openings,List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
      exact h
    · have h := (makes (d := d) hr hv).append mk
      simp only [internal,joins,Int.neg_neg] at h ⊢
      exact h

variable {us : List Interval} {b : Board} {qs : List Timing.Link}

private theorem src_seen (t : StringOf b keep x z qs)
    {q : Timing.Link} (m : q ∈ qs) : q.blue ∈ keep ∧ At b q.src (tailSlot b.d q.blue) := by
  induction t with
  | point => contradiction
  | next e _ ih =>
    rcases List.mem_cons.mp m with rfl|a
    · exact ⟨e.1,e.2.1⟩
    · exact ih a

private theorem slot_inj {vs : List Site} {s : Slot} (unique : vs.flatten.Nodup)
    (a : s ∈ vs[x]?.getD []) (c : s ∈ vs[y]?.getD []) : x = y := by
  induction vs generalizing x y with
  | nil => simp at a
  | cons r rs ih =>
    rw [List.flatten_cons,List.nodup_append] at unique
    have away (j : Nat) (m : s ∈ rs[j]?.getD []) (h : s ∈ r) : False := by
      cases eq : rs[j]? with
      | none => simp [eq] at m
      | some p =>
        rw [eq] at m
        exact unique.2.2 s h s (List.mem_flatten.mpr ⟨p,List.mem_of_getElem? eq,m⟩) rfl
    cases x <;> cases y
    · rfl
    · exact False.elim (away _ c a)
    · exact False.elim (away _ a c)
    · exact congrArg Nat.succ (ih unique.2.1 a c)

private theorem src_sub (ls : List Interval) :
    ((ls.flatMap Interval.steps).map Timing.Link.src).Sublist (ls.flatMap Interval.vertices) := by
  induction ls with
  | nil => exact .slnil
  | cons t ts ih =>
    rw [List.flatMap_cons,List.map_append,List.flatMap_cons]
    exact (List.sublist_append_left _ _).append ih

theorem labels (part : Wiring.Partition b keep us) (ok : Sound b keep h)
    (nd : keep.Nodup) (present : ∀ i ∈ keep, ∃ x y, Edge b keep x i y) :
    ((us.flatMap Interval.steps).map Timing.Link.blue).Perm keep := by
  have d := (src_sub us).nodup (part.vertices.symm.nodup List.nodup_range)
  have every {q : Timing.Link} (m : q ∈ us.flatMap Interval.steps) :
      q.blue ∈ keep ∧ At b q.src (tailSlot b.d q.blue) := by
    obtain ⟨u,mu,hq⟩ := List.mem_flatMap.mp m
    exact src_seen (part.paths u mu).walk hq
  have once : ((us.flatMap Interval.steps).map Timing.Link.blue).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp d)
    intro q r mq mr ne eq
    have a := (every mq).2
    rw [eq] at a
    exact ne (slot_inj ok.nd (Wiring.at_iff.mp a) (Wiring.at_iff.mp (every mr).2))
  have same (i : Nat) : i ∈ (us.flatMap Interval.steps).map Timing.Link.blue ↔ i ∈ keep := by
    constructor
    · intro m
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
      exact (every mq).1
    · intro m
      obtain ⟨x,y,e⟩ := present i m
      obtain ⟨t,mt,q⟩ := part.contains ok e
      exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨t,mt,q⟩,rfl⟩
  apply List.perm_iff_count.mpr
  intro i
  have := List.nodup_iff_count.mp once i
  have := List.nodup_iff_count.mp nd i
  specialize same i
  rw [← List.count_pos_iff, ← List.count_pos_iff] at same
  omega

private theorem index_all (es : Edges) : (ids es).map (atCut es) = es := by
  apply List.ext_getElem (by simp [ids])
  intro i _ h
  simp [ids,atCut,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

theorem index_open (es : Edges) : openedAll es (ids es) = both es := by
  have h := congrArg (List.flatMap PhaseRows.both) (index_all es)
  rw [List.flatMap_map] at h
  exact h

def validRows (rows : List Word) (k : Nat) :=
  ∀ w ∈ rows, w ≠ [] ∧ w.length ≤ k

private theorem combine (hp : 0 < h) (s : Sound (input xs ys past d) keep h)
    (all : ∀ u ∈ us, Wiring.Whole (input xs ys past d) keep u) :
    ∃ rows : List Word, validRows rows h ∧ rows.length = us.length ∧
      rows.flatten.length = (us.flatMap Interval.vertices).length ∧
      (rows.flatMap (openings (out (active xs ys past)))).Perm
        (openedAll (active xs ys past) (us.flatMap Interval.vertices)) ∧
      (rows.flatMap (internal (out (active xs ys past)))).Perm
        (openedAll (residual ys xs) ((us.flatMap Interval.steps).map Timing.Link.blue)) := by
  induction us with
  | nil => exact ⟨[],by simp [validRows],rfl,rfl,.nil,.nil⟩
  | cons u us ih =>
    obtain ⟨rs,good,m,l,op,mk⟩ := ih (fun q hq => all q (.tail _ hq))
    have path := all u (.head _)
    obtain ⟨r,t,_,len,a,b⟩ := traversal path.walk (fun _ => True) ⟨false,trivial⟩ (by simp)
    let w := name (u.start,r) :: t
    have size : w.length = u.steps.length + 1 := len
    refine ⟨w::rs,?_,by simp [m],?_,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|e
      · have lower := path.walk.route.short hp s
        exact ⟨by simp [w], Nat.le_trans (Nat.le_of_eq size) lower⟩
      · exact good _ e
    · rw [List.flatten_cons,List.length_append,List.flatMap_cons,List.length_append,l,size]
      simp [Interval.vertices,Wiring.red]
    · rw [List.flatMap_cons,List.flatMap_cons,openedAll,List.flatMap_append]
      exact a.append op
    · rw [List.flatMap_cons,List.flatMap_cons,List.map_append,openedAll,List.flatMap_append]
      exact b.append mk

variable {disp : List Phase → Display} {bad : Nat → Bool} {ps : List Piece}

noncomputable def history (disp : List Phase → Display) : List Phase → List Word
  | [] => []
  | p::past => p.pairs.map (PhaseRows.plan (disp past) p) ++ history disp past

private theorem phase_rows (d : Display) (p : Phase) (rs : List Request) (blue : Edges) :
    let ws := rs.map (PhaseRows.plan d p)
    validRows ws 2 ∧ ws.flatten.length = 2*rs.length ∧
    (ws.flatMap (openings (out blue))).Perm (openedAll blue (rs.flatMap cuts)) ∧
    (ws.flatMap (internal (out blue))).Perm (both (rs.map (contact blue))) := by
  induction rs with
  | nil => exact ⟨by simp [validRows],rfl,.nil,.nil⟩
  | cons r rs ih =>
    obtain ⟨small,len,op,mk⟩ := ih
    rw [List.map_cons]
    refine ⟨?_,?_,?_,?_⟩
    · intro w m
      rcases List.mem_cons.mp m with rfl|e
      · have := PhaseRows.plan_length d p r
        exact ⟨fun h => by rw [h] at this; contradiction, Nat.le_of_eq this⟩
      · exact small _ e
    · rw [List.flatten_cons,List.length_append,PhaseRows.plan_length,len,List.length_cons]
      omega
    · rw [List.flatMap_cons,List.flatMap_cons,openedAll,List.flatMap_append]
      exact (PhaseRows.plan_open blue d p r).append op
    · rw [List.flatMap_cons,List.map_cons,both,List.flatMap_cons]
      exact (PhaseRows.plan_make blue d p r).append mk

theorem phase_history (disp : List Phase → Display) (past : List Phase) (xs ys : List Int) :
    let ws := history disp past
    let blue := residual ys xs
    validRows ws 2 ∧ ws.length = countPairs past ∧ ws.flatten.length = 2*countPairs past ∧
    (ws.flatMap (openings (out blue))).Perm (openedAll blue (spent past)) ∧
    (ws.flatMap (internal (out blue))).Perm (both (installed xs ys past)) := by
  induction past with
  | nil => exact ⟨by simp [validRows,history],rfl,rfl,.nil,.nil⟩
  | cons p past ih =>
    obtain ⟨small,m,len,op,mk⟩ := ih
    obtain ⟨s,n,a,b⟩ := phase_rows (disp past) p p.pairs (residual ys xs)
    dsimp only [history]
    refine ⟨fun w mw => (List.mem_append.mp mw).elim (s w) (small w),?_,?_,?_,?_⟩
    · simp [m,countPairs]
    · rw [List.flatten_append,List.length_append,n,len,← Nat.mul_add]
      simp [countPairs]
    · rw [List.flatMap_append,spent,List.flatMap_cons,openedAll,List.flatMap_append]
      exact a.append op
    · rw [List.flatMap_append,installed,chosen,List.flatMap_cons,List.map_append,both,
        List.flatMap_append]
      exact b.append mk

def singles (is : List Nat) := is.map (fun i => [name (i,false)])

private theorem singles_spec (es : Edges) (is : List Nat) :
    validRows (singles is) 2 ∧ (singles is).length = is.length ∧
    (singles is).flatten.length = is.length ∧
    ((singles is).flatMap (openings (out es))).Perm (openedAll es is) ∧
    (singles is).flatMap (internal (out es)) = [] := by
  induction is with
  | nil => exact ⟨by simp [validRows,singles],rfl,rfl,.nil,rfl⟩
  | cons i is ih =>
    obtain ⟨s,m,n,op,mk⟩ := ih
    change validRows ([name (i,false)] :: singles is) 2 ∧ _
    refine ⟨fun _ a => (List.mem_cons.mp a).elim (fun h => by simp [h]) (s _),
      by simp [singles],?_,?_,?_⟩
    · change ([name (i,false)] :: singles is).flatten.length = _
      simp [n]
    · exact (opens es i false).append op
    · exact mk

def exterior (xs ys : List Int) :=
  (ids (residual ys xs)).filter (splitAtEnd (outside xs) (residual ys xs))

theorem exterior_length (xs ys : List Int) : (exterior xs ys).length = initialSplits xs ys :=
  (List.countP_eq_length_filter ..).symm

theorem exterior_all (xs ys : List Int) :
    (exterior xs ys ++ initial xs ys).Perm (ids (residual ys xs)) :=
  List.filter_append_perm _ _

theorem target_ids (ok : Admissible xs ys disp h past bad ps keep)
    (sub : keep ⊆ retained xs ys past) :
    (exterior xs ys ++ (spent past ++ unused xs ys past keep) ++ keep).Perm
      (ids (residual ys xs)) := by
  have kd := (List.nodup_append.mp (ports_nodup ok.matching)).2.1
  have nd : keep.Nodup := kd.of_map _ (fun _ _ ne eq => ne (by rw [eq]))
  have p := remove_reserved (retained_nodup _ _ _) nd sub
  have a : (unused xs ys past keep ++ keep).Perm (retained xs ys past) :=
    List.perm_append_comm.trans p.symm
  have prev := ok.trace.fresh (on_live xs ys)
  have b : (initial xs ys).Perm (spent past ++ retained xs ys past) :=
    remove_reserved (start_nodup _ _) prev.1 prev.2
  rw [List.append_assoc,List.append_assoc]
  exact ((a.append_left _).trans b.symm).append_left _ |>.trans (exterior_all xs ys)

theorem target_rows (u : Valid ys) (ok : Admissible xs ys disp h past bad ps keep)
    (sub : keep ⊆ retained xs ys past) :
    ∃ rows : List Word, validRows rows 2 ∧
      rows.flatten.length + keep.length + (initialSplits xs ys + 1) = size xs ys ∧
      rows.length + countPairs past = rows.flatten.length ∧
      (openedAll (residual ys xs) (exterior xs ys) ++
        rows.flatMap (openings (out (residual ys xs)))).Perm (both (unpicked xs ys keep)) ∧
      (rows.flatMap (internal (out (residual ys xs)))).Perm (both (installed xs ys past)) := by
  let blue := residual ys xs
  have kd := (List.nodup_append.mp (ports_nodup ok.matching)).2.1
  have nd : keep.Nodup := kd.of_map _ (fun _ _ ne eq => ne (by rw [eq]))
  obtain ⟨s,m,n,op,mk⟩ := phase_history disp past xs ys
  obtain ⟨s',m',n',op',mk'⟩ := singles_spec blue (unused xs ys past keep)
  refine ⟨history disp past ++ singles (unused xs ys past keep),
    fun w mw => (List.mem_append.mp mw).elim (s w) (s' w),?_,?_,?_,?_⟩
  · rw [List.flatten_append,List.length_append,n,n']
    exact target_count ok.trace nd sub
  · rw [List.flatten_append,List.length_append,List.length_append,m,m',n,n']
    omega
  · have z := (target_ids ok sub).flatMap_right (opened blue)
    have zz : (openedAll blue (exterior xs ys) ++
        (openedAll blue (spent past) ++ openedAll blue (unused xs ys past keep)) ++
        openedAll blue keep).Perm (both blue) := by
      rw [← index_open blue]
      simpa only [List.flatMap_append,openedAll] using z
    rw [List.flatMap_append]
    apply (List.perm_append_right_iff (both (picked xs ys keep))).mp
    have want : (both blue).Perm (both (unpicked xs ys keep) ++ both (picked xs ys keep)) := by
      have w := (blue_perm u ok).flatMap_right PhaseRows.both
      rw [List.flatMap_append] at w
      exact w.trans List.perm_append_comm
    have t : both (picked xs ys keep) = openedAll blue keep := by
      rw [picked,both,List.flatMap_map]; rfl
    conv => lhs; rw [t]
    exact (((op.append op').append_left _).append_right _).trans (zz.trans want)
  · rw [List.flatMap_append]
    change (_ ++ (singles _).flatMap (internal (out blue))).Perm _
    rw [mk',List.append_nil]
    exact mk

open scoped Classical

private theorem marked {vs : List (List Nat)} {zs : List Nat} {s : List Nat}
    (cut : Every h vs zs) (at_pos : vs[x]? = some s)
    (periodic : h ∣ x+1) : s ⊆ zs := by
  induction cut generalizing x with
  | last short =>
    obtain ⟨less,_⟩ := List.getElem?_eq_some_iff.mp at_pos
    have := Nat.le_of_dvd (by omega) periodic
    omega
  | @mark pre a tail kept full more ih =>
    by_cases earlier : x < pre.length
    · have := Nat.le_of_dvd (by omega) periodic
      omega
    rw [List.getElem?_append_right (by omega)] at at_pos
    by_cases here : x = pre.length
    · subst x
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at at_pos
      subst s
      exact List.subset_append_left _ _
    · have step : x - pre.length = x - h + 1 := by omega
      rw [step,List.getElem?_cons_succ] at at_pos
      have again : h ∣ x-h+1 := by
        have eq : x+1 = h + (x-h+1) := by omega
        rw [eq] at periodic
        simpa [Nat.dvd_iff_mod_eq_zero,Nat.add_mod_left] using periodic
      exact (ih at_pos again).trans (List.subset_append_right _ _)

private theorem divided (h m : Nat) :
    (List.range m).countP (fun x => decide (h ∣ x+1)) = m / h := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.countP_append,ih,Nat.succ_div]
    simp

/-- A cut with ends but no permanently available incident arrow is
split before the clocks run. This includes a pure tail whose only arrow
was already forbidden when the original chains were partitioned. -/
noncomputable def blockedSite (bad : Nat → Bool) (s : Site) :=
  decide (s ≠ [] ∧ ∀ t ∈ s, bad t.1 = true)

private theorem blocked_sites (bad : Nat → Bool) (vs : List Site) :
    vs.countP (blockedSite bad) ≤ vs.flatten.countP (fun t => bad t.1) := by
  induction vs with
  | nil => simp
  | cons s vs ih =>
    rw [List.countP_cons,List.flatten_cons,List.countP_append]
    by_cases closed : s ≠ [] ∧ ∀ t ∈ s, bad t.1 = true
    · have eq : s.countP (fun t => bad t.1) = s.length := by
        rw [List.countP_eq_length_filter,List.filter_eq_self.mpr closed.2]
      have := List.length_pos_iff.mpr closed.1
      rw [if_pos (show blockedSite bad s = true from decide_eq_true closed)]
      omega
    · simp only [blockedSite,decide_eq_false closed,Bool.false_eq_true,↓reduceIte] at ih ⊢
      omega

private theorem slot_count {es : List Cut} {is : List Nat} (bad : Nat → Bool)
    {vs : Word} (unique : vs.Nodup) (di : is.Nodup) :
    (vs.filterMap (lookup es is)).countP (fun t => bad t.1) ≤ 2*(is.filter bad).length := by
  have uniq : (vs.filterMap (lookup es is)).Nodup := by
    clear di
    induction vs with
    | nil => simp
    | cons a vs ih =>
      rw [List.nodup_cons] at unique
      rw [List.filterMap_cons]
      cases h : lookup es is a with
      | none => exact ih unique.2
      | some t =>
        refine List.nodup_cons.mpr ⟨?_,ih unique.2⟩
        intro m
        obtain ⟨z,hz,eq⟩ := List.mem_filterMap.mp m
        exact unique.1 (((lookup_sound eq).2.symm.trans (lookup_sound h).2) ▸ hz)
  have both {js : List Nat} (nd : js.Nodup) : (names js).Nodup := by
    induction js with
    | nil => simp [names]
    | cons j js ih =>
      rw [List.nodup_cons] at nd
      change ((j,false) :: (j,true) :: names js).Nodup
      simp [mem_names,nd.1,ih nd.2]
  rw [List.countP_eq_length_filter]
  have sub : (vs.filterMap (lookup es is)).filter (fun t => bad t.1) ⊆ names (is.filter bad) := by
    intro t m
    obtain ⟨mt,hit⟩ := List.mem_filter.mp m
    obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp mt
    exact mem_names.mpr (List.mem_filter.mpr ⟨(lookup_sound eq).1,hit⟩)
  have count := (remove_reserved (both (List.filter_sublist.nodup di))
    (List.filter_sublist.nodup uniq) sub).length_eq
  have pairs (js : List Nat) : (names js).length = 2*js.length := by
    simp [names,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  rw [pairs,List.length_append] at count
  omega

/-- Split the periodic sites even when they have no remaining slots.
In addition, isolate each position that is not inward. -/
noncomputable def dummy (h : Nat) (b : Board) (i : Nat) :=
  decide (h ∣ i+1) || decide (¬ normal b.d (Wiring.siteAt b i))

private theorem site_list (b : Board) :
    (List.range b.vs.length).map (Wiring.siteAt b) = b.vs := by
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp [Wiring.siteAt,List.getElem?_eq_getElem hj]

private theorem or_count (l : List Nat) (p q : Nat → Bool) :
    l.countP (fun i => p i || q i) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.countP_cons]
    cases p i <;> cases q i <;> simp <;> omega

/-- The extra split criterion uses the same exclusions as the clock
intervals. A site with no incident slots needs no special handling. -/
noncomputable def splitSite (h : Nat) (b : Board) (bad : Nat → Bool) (i : Nat) :=
  decide (h ∣ i+1) || blockedSite bad (Wiring.siteAt b i)

noncomputable def changes (xs ys : List Int) (past : List Phase) (d : Display) (h : Nat) :=
  let bad := blockedFor d (remaining (requests xs ys) past) (retained xs ys past)
    (redPositions xs ys past) h (size xs ys)
  (ids (active xs ys past)).filter (splitSite h (input xs ys past d) bad)

theorem changes_eq (ok : Admissible xs ys disp h past bad ps keep) :
    changes xs ys past (disp past) h =
      (ids (active xs ys past)).filter (splitSite h (input xs ys past (disp past)) bad) := by
  rw [ok.prepared.canonical]
  rfl

theorem changes_iff (ok : Admissible xs ys disp h past bad ps keep) :
    x ∈ changes xs ys past (disp past) h ↔
      x ∈ ids (active xs ys past) ∧ (h ∣ x+1 ∨
        let s := Wiring.siteAt (input xs ys past (disp past)) x
        s ≠ [] ∧ ∀ t ∈ s, bad t.1 = true) := by
  simp [changes_eq ok,splitSite,blockedSite]

theorem dummy_split (v : Valid xs) (u : Valid ys) (ord : Positioned (disp past))
    (ok : Admissible xs ys disp h past bad ps keep)
    (ix : x ∈ ids (active xs ys past))
    (cut : dummy h (input xs ys past (disp past)) x = true) :
    x ∈ changes xs ys past (disp past) h := by
  refine (changes_iff ok).mpr ⟨ix,?_⟩
  have lt : x < (sites xs ys past).length := by
    simpa [sites,ids] using ix
  have m : Wiring.siteAt (input xs ys past (disp past)) x ∈ sites xs ys past := by
    simp [Wiring.siteAt,input,List.getElem?_eq_getElem lt]
  simp only [dummy,Bool.or_eq_true,decide_eq_true_eq] at cut
  rcases cut with per|no
  · exact .inl per
  exact .inr ((site_dichotomy v u ord ok.prepared m).resolve_left no)

/-- Every remaining pure tail occurs on an available arrow, including
before any parity choices are made. -/
theorem pure_unblocked (ok : Admissible xs ys disp h past bad ps keep)
    (tail : ¬ Late (input xs ys past (disp past)) x)
    (left : x ∉ changes xs ys past (disp past) h) :
    ∃ i, At (input xs ys past (disp past)) x (tailSlot (disp past) i) ∧ bad i = false := by
  let b := input xs ys past (disp past)
  have has : Has b x := Classical.byContradiction fun m => tail (.inl m)
  obtain ⟨i,loc⟩ := has
  obtain ⟨site,g,a⟩ := loc
  have ix : x ∈ ids (active xs ys past) := by
    simpa [b,input,sites,ids] using (List.getElem?_eq_some_iff.mp g).choose
  apply Classical.byContradiction
  intro none
  apply left
  refine (changes_iff ok).mpr ⟨ix,.inr ?_⟩
  change Wiring.siteAt b x ≠ [] ∧ _
  rw [Wiring.siteAt,g,Option.getD_some]
  refine ⟨List.ne_nil_of_mem a,?_⟩
  rintro ⟨j,r⟩ m
  by_cases head : r = (disp past).reversed j
  · subst r
    exact False.elim (tail (.inr ⟨j,site,g,m⟩))
  have side : r = !(disp past).reversed j := by cases r <;> simp_all
  subst r
  cases eq : bad j with
  | false => exact False.elim (none ⟨j,⟨site,g,m⟩,eq⟩)
  | true => rfl

theorem changes_budget (ok : Admissible xs ys disp h past bad ps keep)
    (v : Valid xs) (u : Valid ys) :
    h * (changes xs ys past (disp past) h).length ≤ 11*size xs ys := by
  let b := input xs ys past (disp past)
  have length : (ids (active xs ys past)) = List.range b.vs.length := by
    simp [b,input,sites,ids]
  have yes := or_count (List.range b.vs.length) (fun x => decide (h ∣ x+1))
    (fun i => blockedSite bad (Wiring.siteAt b i))
  have count : (List.range b.vs.length).countP (fun i => blockedSite bad (Wiring.siteAt b i)) ≤
      2*((retained xs ys past).filter bad).length := by
    have nd := (List.nodup_append.mp (unique_ports v ys)).2.1
    have e := (red_perm v u ok).flatMap_right ports
    rw [List.flatMap_append] at e
    have unique := (List.nodup_append.mp (e.nodup nd)).2.1
    have s := blocked_sites bad (sites xs ys past)
    rw [sites_order] at s
    have le := Nat.le_trans s (slot_count bad unique (retained_nodup _ _ _))
    change b.vs.countP _ ≤ _ at le
    rw [← site_list b,List.countP_map] at le
    exact le
  rw [divided] at yes
  rw [changes_eq ok,length,← List.countP_eq_length_filter]
  apply Nat.le_trans (Nat.mul_le_mul_left _ yes)
  rw [Nat.mul_add]
  have := Nat.mul_div_le b.vs.length h
  have more := Nat.mul_le_mul_left h count
  rw [Nat.mul_left_comm h 2] at more
  have := ok.prepared.few
  have length' : b.vs.length = (active xs ys past).length := by simp [b,input,sites]
  have := active_length v u ok
  omega

theorem changes_bound (ok : Admissible xs ys disp h past bad ps keep)
    (v : Valid xs) (u : Valid ys) :
    h * (changes xs ys past (disp past) h).length ≤ 23*size xs ys + h := by
  have := changes_budget ok v u
  omega

theorem real (ok : Admissible xs ys disp h past bad ps keep)
    {t : Slot} (loc : At (input xs ys past (disp past)) x t) (hit : t.1 ∈ keep) :
    splitSite h (input xs ys past (disp past)) bad x = false := by
  obtain ⟨site,g,a⟩ := loc
  have notcut : ¬ h ∣ x+1 := by
    intro cut
    obtain ⟨zs,steps,banned⟩ := ok.prepared.regular
    have e : (redPositions xs ys past)[x]? = some (site.map Prod.fst) := by
      change (sites xs ys past)[x]? = some site at g
      rw [redPositions,List.getElem?_map,g]
      rfl
    have yes := banned t.1 (marked steps e cut (List.mem_map_of_mem a))
    rw [ok.unblocked _ hit] at yes
    contradiction
  have notblocked : ¬ (site ≠ [] ∧ ∀ t ∈ site, bad t.1 = true) :=
    fun m => Bool.false_ne_true ((ok.unblocked _ hit).symm.trans (m.2 _ a))
  rw [splitSite,decide_eq_false notcut,Bool.false_or,Wiring.siteAt,g,Option.getD_some]
  exact decide_eq_false notblocked

private theorem purge {skip : Nat → Bool} (clean : ∀ x i y, Edge b keep x i y →
    skip x = false ∧ skip y = false)
    (all : ∀ u ∈ us, Wiring.Whole b keep u) :
    let rs := us.filter (fun u => !skip u.finish)
    rs.flatMap Interval.vertices = (us.flatMap Interval.vertices).filter (fun x => !skip x) ∧
    rs.flatMap Interval.steps = us.flatMap Interval.steps := by
  have intact {x z : Nat} {qs : List Timing.Link} (path : StringOf b keep x z qs)
      (hit : qs ≠ []) : ∀ i ∈ Wiring.red qs z, skip i = false := by
    induction path with
    | point => contradiction
    | @next x i y z qs e tail ih =>
      intro j m
      change j ∈ x :: Wiring.red qs z at m
      rcases List.mem_cons.mp m with rfl|a
      · exact (clean _ _ _ e).1
      by_cases endp : qs = []
      · subst qs
        cases tail
        simpa [List.mem_singleton.mp a] using (clean _ _ _ e).2
      exact ih endp _ a
  induction us with
  | nil => exact ⟨rfl,rfl⟩
  | cons u us ih =>
    obtain ⟨vertices,steps⟩ := ih (fun q m => all q (.tail _ m))
    have whole := all _ (.head _)
    dsimp only
    by_cases empty : u.steps = []
    · have eq : u.vertices = [u.finish] := by simp [Interval.vertices,Wiring.red,empty]
      cases m : skip u.finish <;> simp [m,eq,empty,vertices,steps]
    have unchanged := intact whole.walk empty
    have keepEnd := unchanged u.finish (by simp [Wiring.red])
    have retained : u.vertices.filter (fun x => !skip x) = u.vertices :=
      List.filter_eq_self.mpr fun i mi => by simp [unchanged i mi]
    simp [keepEnd,List.filter_append,vertices,steps,retained]

private theorem raw_rows (v : Valid xs) (u : Valid ys)
    (eq : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (ord : Positioned (disp past)) (hp : 0 < h)
    (sub : keep ⊆ retained xs ys past) (skip : Nat → Bool)
    (clean : ∀ x i y, Edge (input xs ys past (disp past)) keep x i y →
      skip x = false ∧ skip y = false) :
    let drop := (ids (active xs ys past)).filter skip
    ∃ rows : List Word, validRows rows h ∧
      rows.flatten.length + drop.length + countPairs past + 1 = size xs ys ∧
      rows.length + keep.length = rows.flatten.length ∧
      (openedAll (active xs ys past) drop ++ rows.flatMap (openings (out (active xs ys past)))).Perm (both (active xs ys past)) ∧
      (rows.flatMap (internal (out (active xs ys past)))).Perm (both (picked xs ys keep)) := by
  intro drop
  let b := input xs ys past (disp past)
  have s : Sound b keep h := sound_input v u eq ok ord
  have represented (i) (m : i ∈ keep) : ∃ x y, Edge b keep x i y := by
    have all := live_slots v u eq ok.trace
    rw [← sites_order] at all
    have get (t : Slot) (a : t.1 = i) : ∃ x, At b x t := by
      have mt : t ∈ names (retained xs ys past) := mem_names.mpr (a.symm ▸ sub m)
      obtain ⟨site,location,hit⟩ := List.mem_flatten.mp (all.mem_iff.mpr mt)
      obtain ⟨x,lt,hx⟩ := List.getElem_of_mem location
      exact ⟨x,site,(List.getElem?_eq_getElem lt).trans (congrArg some hx),hit⟩
    obtain ⟨x,l⟩ := get (tailSlot (disp past) i) rfl
    obtain ⟨y,r⟩ := get (headSlot (disp past) i) rfl
    exact ⟨x,y,m,l,r⟩
  obtain ⟨us,part⟩ := Wiring.partitioned hp s
  have kd := (List.nodup_append.mp (ports_nodup ok.matching)).2.1
  have nd : keep.Nodup := kd.of_map _ (fun _ _ ne eq => ne (by rw [eq]))
  have all := labels part s nd represented
  have verts : (us.flatMap Interval.vertices).Perm (ids (active xs ys past)) := by
    simpa [ids,b,input,sites] using part.vertices
  let rs := us.filter (fun t => !skip t.finish)
  obtain ⟨indices,links⟩ := purge clean part.paths
  have indexed : (drop ++ rs.flatMap Interval.vertices).Perm (ids (active xs ys past)) := by
    change (drop ++ (us.filter _).flatMap Interval.vertices).Perm _
    rw [indices]
    exact ((verts.filter _).append_left drop).trans (List.filter_append_perm _ _)
  have every : ∀ r ∈ rs, Wiring.Whole b keep r :=
    fun r m => part.paths r (List.mem_filter.mp m).1
  obtain ⟨rows,short,m,l,op,mk⟩ := combine hp s every
  refine ⟨rows,short,?_,?_,?_,?_⟩
  · rw [l,Nat.add_comm _ drop.length,← List.length_append,indexed.length_eq,ids,List.length_range]
    exact active_length v u ok
  · have card (ts : List Interval) :
        (ts.flatMap Interval.vertices).length = ts.length + (ts.flatMap Interval.steps).length := by
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        rw [List.flatMap_cons,List.length_append,List.flatMap_cons,List.length_append,ih,
          List.length_cons,Interval.vertices,Wiring.red,List.length_append,List.length_map]
        simp only [List.length_cons,List.length_nil]
        omega
    rw [m,l,card,links,← all.length_eq,List.length_map]
  · rw [← index_open (active xs ys past)]
    have z := indexed.flatMap_right (opened (active xs ys past))
    rw [List.flatMap_append] at z
    exact (op.append_left _).trans z
  · apply mk.trans
    rw [picked,both,List.flatMap_map,links]
    exact all.flatMap_right _

theorem input_rows (v : Valid xs) (u : Valid ys)
    (eq : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (ord : Positioned (disp past)) (hp : 0 < h)
    (sub : keep ⊆ retained xs ys past) :
    ∃ rows : List Word, validRows rows h ∧
      rows.flatten.length + countPairs past + 1 = size xs ys ∧
      rows.length + keep.length = rows.flatten.length ∧
      (rows.flatMap (openings (out (active xs ys past)))).Perm (both (active xs ys past)) ∧
      (rows.flatMap (internal (out (active xs ys past)))).Perm (both (picked xs ys keep)) := by
  have e : (ids (active xs ys past)).filter (fun _ => false) = [] :=
    List.filter_eq_nil_iff.mpr (by simp)
  simpa [openedAll,e] using raw_rows v u eq ok ord hp sub (fun _ => false) (by simp)

theorem split_input_rows (v : Valid xs) (u : Valid ys)
    (eq : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (ord : Positioned (disp past)) (hp : 0 < h)
    (sub : keep ⊆ retained xs ys past) :
    let drop := changes xs ys past (disp past) h
    ∃ rows : List Word, validRows rows h ∧
      rows.flatten.length + drop.length + countPairs past + 1 = size xs ys ∧
      rows.length + keep.length = rows.flatten.length ∧
      (openedAll (active xs ys past) drop ++ rows.flatMap (openings (out (active xs ys past)))).Perm
        (both (active xs ys past)) ∧
      (rows.flatMap (internal (out (active xs ys past)))).Perm (both (picked xs ys keep)) := by
  rw [changes_eq ok]
  exact raw_rows v u eq ok ord hp sub (splitSite h (input xs ys past (disp past)) bad)
    (fun _ _ _ e => ⟨real ok e.2.1 e.1,real ok e.2.2 e.1⟩)

/-- Split the cuts named by the schedule, in index order. The uncut
inventory is exact, with no omission term. -/
theorem split (red : Edges) {ds : Orientation.Paths} {rest : Edges}
    {is : List Nat} (valid : is ⊆ ids red)
    (inv : (ds.flatMap bonds).Perm (openedAll red is ++ rest)) :
    ∃ ts : Orientation.Paths, Orientation.Motion red ds is [] ts ∧
      ds.flatten.Perm ts.flatten ∧ ts.length = ds.length + is.length ∧
      (ts.flatMap bonds).Perm rest := by
  induction is generalizing ds with
  | nil => exact ⟨ds,.shuffle (.refl _),.refl _,rfl,inv⟩
  | cons i is ih =>
    have index := valid (List.mem_cons_self ..)
    have present : Orientation.present ds (atCut red i) :=
      inv.symm.subset (List.mem_append_left _ (.head _))
    obtain ⟨ms,step,perm,n,_⟩ := Orientation.one_split index present
    have exchange := PhaseRows.conservation step
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at exchange
    have kept : (ms.flatMap bonds).Perm (openedAll red is ++ rest) := by
      apply (List.perm_append_left_iff (opened red i)).mp
      apply List.perm_append_comm.trans
      apply exchange.trans
      rw [openedAll,List.flatMap_cons,List.append_assoc] at inv
      exact inv
    obtain ⟨ts,run,eq,num,final⟩ := ih (fun _ m => valid (.tail _ m)) kept
    refine ⟨ts,(step.seq run).record List.perm_append_comm (.refl _),
      perm.trans eq,?_,final⟩
    rw [num,n,List.length_cons]
    omega

/-- The extra piece at the beginning of the stack is charged too.
For 1 ≤ h ≤ n, rounding n/h down costs at most a factor of two. -/
theorem changes_cost (v : Valid xs) (u : Valid ys)
    (ok : Admissible xs ys disp h past bad ps keep) (hp : 0 < h) (le : h ≤ xs.length) :
    (changes xs ys past (disp past) h).length + 1 ≤ 48*(xs.length/h) := by
  have b := changes_bound ok v u
  have fit : size xs ys ≤ xs.length := by have := ok.total; omega
  have one : 1 ≤ xs.length / h := Nat.div_pos le hp
  have more : h ≤ h*(xs.length / h) := Nat.le_mul_of_pos_right _ one
  have small : xs.length < h*(xs.length / h) + h := by
    have := Nat.lt_mul_div_succ xs.length hp
    rwa [Nat.mul_succ] at this
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm h 48]
  omega

end BurntLimit.IdealRows
