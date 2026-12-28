import Assembly

/-!
Physical incidences for the changing target. The two ports of a signed
item x in display order are x and -x. Contracting a common bond removes
its two ports from both lists without renaming any of the other ports.
Residual blue cuts are indexed from zero in their physical order.
-/

namespace BurntLimit.Incidences

open Phases

abbrev Cut := Int × Int

def ports (e : Cut) := [-e.1,e.2]

def outside : List Int → List Int
  | [] => []
  | x :: xs => [x,-(x::xs).getLastD 0]

def shared (xs ys : List Int) :=
  (directed xs).filter (fun e => e ∈ bonds ys)

def residual (xs ys : List Int) :=
  (directed xs).filter (fun e => !(decide (e ∈ bonds ys)))

def frontier (xs ys : List Int) := outside xs ++ (residual xs ys).flatMap ports

private def allEnds (xs : List Int) := xs.flatMap (fun x => [x,-x])

variable {xs ys : List Int} {es : List Cut}

private theorem port_count (es : List Cut) :
    (es.flatMap ports).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
    rfl

private theorem all_count (xs : List Int) : (allEnds xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x :: -x :: allEnds xs).length = _
    simp only [List.length_cons, ih, Nat.mul_succ]

private theorem distinct (v : Valid xs) : (allEnds xs).Nodup := by
  induction xs with
  | nil => simp [allEnds]
  | cons a xs ih =>
    simp only [Valid,List.map_cons,List.nodup_cons,List.mem_cons,not_or] at v
    have nd := ih ⟨v.1.2,v.2.2⟩
    have nz := v.2.1
    have dis (b : Int) (hb : b ∈ xs) : a.natAbs ≠ b.natAbs :=
      fun eq => v.1.1 (List.mem_map.mpr ⟨b,hb,eq.symm⟩)
    change (a :: -a :: allEnds xs).Nodup
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, nd⟩ <;> simp [allEnds] <;> grind

private theorem displays (xs : List Int) :
    (allEnds xs).Perm ((xs.map Int.natAbs).flatMap (fun i => [Int.ofNat i, -Int.ofNat i])) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.map_cons, List.flatMap_cons]
    change ([x,-x] ++ allEnds xs).Perm _
    apply List.Perm.append _ ih
    rcases Int.natAbs_eq_natAbs_iff.mp
      (show x.natAbs = (Int.ofNat x.natAbs).natAbs by simp) with h | h
    · exact List.Perm.of_eq (by conv => lhs; rw [h])
    · have h' := congrArg Neg.neg h
      rw [Int.neg_neg] at h'
      simpa only [← h',Int.neg_neg] using (List.Perm.swap (-x) x [])

private theorem chain (x : Int) (xs : List Int) :
    allEnds (x::xs) = x :: ((directed (x::xs)).flatMap ports ++ [-(x::xs).getLastD 0]) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    change x :: -x :: allEnds (y::ys) = _
    rw [ih]
    rfl

private theorem accounting (xs ys : List Int) :
    ((shared xs ys).flatMap ports ++ frontier xs ys).Perm (allEnds xs) := by
  have split := (List.filter_append_perm (fun e => decide (e ∈ bonds ys))
    (directed xs)).flatMap_right ports
  rw [List.flatMap_append] at split
  have perm : (outside xs ++ (directed xs).flatMap ports).Perm (allEnds xs) := by
    cases xs with
    | nil => exact .nil
    | cons x xs =>
      rw [chain]
      exact List.Perm.cons _ (List.perm_append_comm (l₁ := [-(x::xs).getLastD 0]))
  apply List.perm_iff_count.mpr
  intro i
  have a := List.perm_iff_count.mp split i
  have b := List.perm_iff_count.mp perm i
  simp only [shared,frontier,residual,List.count_append] at a b ⊢
  omega

theorem unique_ports (v : Valid xs) (ys : List Int) : (frontier xs ys).Nodup :=
  (List.nodup_append.mp ((accounting xs ys).symm.nodup (distinct v))).2.1

theorem residual_count (ne : xs ≠ []) (ys : List Int) :
    (residual xs ys).length + 1 + commonCount xs ys = xs.length := by
  have len := (accounting xs ys).length_eq
  have out : (outside xs).length = 2 := by cases xs <;> simp_all [outside]
  rw [List.length_append,frontier,List.length_append,port_count,port_count,
    out,all_count] at len
  change _ + 1 + (shared xs ys).length = _
  omega

private theorem shared_sub : (shared xs ys).flatMap ports ⊆ (shared ys xs).flatMap ports := by
  intro a ha
  obtain ⟨⟨b,c⟩,m,h⟩ := List.mem_flatMap.mp ha
  have first := (List.mem_filter.mp m).1
  have second : (b,c) ∈ bonds ys := of_decide_eq_true (List.mem_filter.mp m).2
  rcases List.mem_append.mp second with u | u
  · exact List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr
      ⟨u,decide_eq_true (List.mem_append_left _ first)⟩,h⟩
  · have t : (-c,-b) ∈ directed ys := by simpa only [flip_flip] using Fragments.rev_mem u
    refine List.mem_flatMap.mpr ⟨(-c,-b),List.mem_filter.mpr
      ⟨t,decide_eq_true (List.mem_append_right _ (Fragments.rev_mem first))⟩,?_⟩
    simpa [ports,or_comm] using h

private theorem perm_of_nodup {α : Type} [DecidableEq α] {s t : List α}
    (l : s.Nodup) (r : t.Nodup) (iff : ∀ i, i ∈ s ↔ i ∈ t) : s.Perm t := by
  apply List.perm_iff_count.mpr
  intro i
  have := List.nodup_iff_count.mp l i
  have := List.nodup_iff_count.mp r i
  specialize iff i
  rw [← List.count_pos_iff, ← List.count_pos_iff] at iff
  omega

/-- After common contractions the same endpoints remain, in both displays. -/
theorem frontier_perm (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) :
    (frontier xs ys).Perm (frontier ys xs) := by
  have left := accounting xs ys
  have right := accounting ys xs
  have sharedEq := perm_of_nodup
    (List.nodup_append.mp (left.symm.nodup (distinct v))).1
    (List.nodup_append.mp (right.symm.nodup (distinct u))).1
    (fun _ => ⟨fun h => shared_sub h,fun h => shared_sub h⟩)
  have both := ((left.trans (displays xs)).trans
    (labels.flatMap_right _)).trans (right.trans (displays ys)).symm
  apply List.perm_iff_count.mpr
  intro i
  have c := List.perm_iff_count.mp both i
  have d := List.perm_iff_count.mp sharedEq i
  rw [List.count_append,List.count_append,d] at c
  omega

def atCut (es : List Cut) (i : Nat) := es.getD i (0,0)

def endpoint (es : List Cut) (s : Slot) : Int :=
  if s.2 then (atCut es s.1).2 else -(atCut es s.1).1

def names (is : List Nat) := is.flatMap (fun i => [(i,false),(i,true)])

def ids (es : List Cut) := List.range es.length

theorem mem_names {s : Slot} {is : List Nat} : s ∈ names is ↔ s.1 ∈ is := by
  rcases s with ⟨i,b⟩
  cases b <;> simp [names]

private theorem atCut_map (es : List Cut) : (ids es).map (atCut es) = es := by
  apply List.ext_getElem (by simp [ids])
  intro i hi hj
  simp [ids, atCut, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

private theorem port_order (es : List Cut) :
    (names (ids es)).map (endpoint es) = es.flatMap ports := by
  calc
    _ = ((ids es).map (atCut es)).flatMap ports := by
      simp [names,List.map_flatMap,List.flatMap_map,ports,endpoint]
    _ = _ := by rw [atCut_map]

private theorem atCut_mem {i : Nat} (hi : i ∈ ids es) : atCut es i ∈ es :=
  by simpa only [atCut_map] using List.mem_map_of_mem (f := atCut es) hi

private theorem slot_mem {s : Slot} (hs : s ∈ names (ids es)) :
    endpoint es s ∈ es.flatMap ports := by
  rw [← port_order]
  exact List.mem_map_of_mem hs

private theorem inject {α β : Type} {f : α → β} {l : List α}
    (nd : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (eq : f a = f b) :
    a = b := by
  induction l with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp ha with rfl | ha₁
    · rcases List.mem_cons.mp hb with rfl | hb₁
      · rfl
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,hb₁,eq.symm⟩))
    · rcases List.mem_cons.mp hb with rfl | hb₁
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,ha₁,eq⟩))
      · exact ih nd.2 ha₁ hb₁

theorem endpoint_inj (nd : (es.flatMap ports).Nodup) {s t : Slot}
    (hs : s ∈ names (ids es)) (ht : t ∈ names (ids es))
    (eq : endpoint es s = endpoint es t) : s = t :=
  inject (f := endpoint es) (by rw [port_order];exact nd) hs ht eq

/-- Only cuts incident with one of the source's exterior ports are split. -/
def splitAtEnd (out : List Int) (es : List Cut) (i : Nat) :=
  decide (endpoint es (i,false) ∈ out ∨ endpoint es (i,true) ∈ out)

def start (out : List Int) (es : List Cut) :=
  (ids es).filter (fun i => !splitAtEnd out es i)

def splits (out : List Int) (es : List Cut) :=
  (ids es).countP (splitAtEnd out es)

def reference (out : List Int) (es : List Cut) : Display where
  piece i := ((ids es).take i).countP (splitAtEnd out es)
  pos i := i
  reversed _ := false

theorem reference_order (out : List Int) (es : List Cut) :
    Positioned (reference out es) := fun _ _ ne _ => ne

theorem start_size (out : List Int) (es : List Cut) :
    (start out es).length + splits out es = es.length := by
  have eq := (List.filter_append_perm (splitAtEnd out es) (ids es)).length_eq
  rw [List.length_append,← List.countP_eq_length_filter] at eq
  unfold start splits
  rw [Nat.add_comm,eq]
  simp [ids]

private theorem split_cost (out : List Int) (es : List Cut) (is : List Nat) :
    is.countP (splitAtEnd out es) ≤
      ((names is).map (endpoint es)).countP (fun x => x ∈ out) := by
  induction is with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    change (i::is).countP _ ≤ (endpoint es (i,false) ::
      endpoint es (i,true) :: (names is).map (endpoint es)).countP _
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    rw [List.countP_map] at ih
    by_cases h : endpoint es (i,false) ∈ out <;>
      by_cases k : endpoint es (i,true) ∈ out <;> simp [splitAtEnd,h,k] <;> omega

private theorem subset_bound {α : Type} {l r : List α} (nd : l.Nodup)
    (sub : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (sub (List.mem_cons_self ..))
    rw [List.nodup_cons] at nd
    have le := ih (r := u ++ v) nd.2 (by
      intro b hb
      have m := sub (.tail a hb)
      have ne : a ≠ b := by rintro rfl; exact nd.1 hb
      simp at m ⊢
      grind)
    simp at le ⊢
    omega

theorem two_splits (xs : List Int) (nd : (es.flatMap ports).Nodup) :
    splits (outside xs) es ≤ 2 := by
  apply Nat.le_trans (split_cost _ _ _)
  rw [port_order,List.countP_eq_length_filter]
  have sub : (es.flatMap ports).filter (fun x => x ∈ outside xs) ⊆ outside xs :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  exact Nat.le_trans (subset_bound (List.filter_sublist.nodup nd) sub)
    (by cases xs <;> simp [outside])

def lookup (es : List Cut) (is : List Nat) (x : Int) : Option Slot :=
  (names is).find? (fun s => endpoint es s == x)

variable {is : List Nat} {s : Slot} {x : Int}

theorem lookup_sound (h : lookup es is x = some s) :
    s.1 ∈ is ∧ endpoint es s = x :=
  ⟨mem_names.mp (List.mem_of_find?_eq_some h), beq_iff_eq.mp (List.find?_some (p := fun s => endpoint es s == x) h)⟩

private theorem to_names (sub : is ⊆ ids es) (hs : s.1 ∈ is) :
    s ∈ names (ids es) := mem_names.mpr (sub hs)

theorem lookup_complete (nd : (es.flatMap ports).Nodup) (sub : is ⊆ ids es)
    (hs : s.1 ∈ is) : lookup es is (endpoint es s) = some s := by
  cases h : lookup es is (endpoint es s) with
  | none => exact False.elim (List.find?_eq_none.mp h _ (mem_names.mpr hs) (by simp))
  | some t =>
    have w := lookup_sound h
    exact congrArg some (endpoint_inj nd (to_names sub w.1) (to_names sub hs) w.2)

/-- Read the live slots in the order encountered on the input. -/
def physical (red blue : List Cut) (is : List Nat) :=
  (red.flatMap ports).filterMap (lookup blue is)

private theorem names_unique (ds : is.Nodup) : (names is).Nodup := by
  induction is with
  | nil => simp [names]
  | cons i is ih =>
    rw [List.nodup_cons] at ds
    change ((i,false) :: (i,true) :: names is).Nodup
    simp [mem_names,ds.1,ih ds.2]

private theorem decoded_unique {vs : List Int} (nd : vs.Nodup) :
    (vs.filterMap (lookup es is)).Nodup := by
  induction vs with
  | nil => simp
  | cons a vs ih =>
    rw [List.nodup_cons] at nd
    rw [List.filterMap_cons]
    cases h : lookup es is a with
    | none => exact ih nd.2
    | some s =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih nd.2⟩
      intro m
      obtain ⟨b,hb,eq⟩ := List.mem_filterMap.mp m
      have ab := (lookup_sound h).2.symm.trans (lookup_sound eq).2
      exact nd.1 (ab ▸ hb)

theorem start_nodup (out : List Int) (es : List Cut) : (start out es).Nodup :=
  List.filter_sublist.nodup List.nodup_range

theorem on_red (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (hs : s.1 ∈ start (outside xs) (residual ys xs)) :
    endpoint (residual ys xs) s ∈ (residual xs ys).flatMap ports := by
  have eq := frontier_perm v u labels
  have m := slot_mem (es := residual ys xs) (s := s)
    (mem_names.mpr (List.mem_filter.mp hs).1)
  have f := eq.mem_iff.mpr (List.mem_append_right _ m)
  apply (List.mem_append.mp f).resolve_left
  intro h
  have no := (List.mem_filter.mp hs).2
  rcases s with ⟨i,b⟩
  cases b <;> simp [splitAtEnd,h] at no

/-- Each slot of each live blue cut appears exactly once at a red position.
The statement holds after any subset of the live cuts is removed. -/
theorem occurrence (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (ds : is.Nodup)
    (sub : is ⊆ start (outside xs) (residual ys xs)) :
    (physical (residual xs ys) (residual ys xs) is).Perm (names is) := by
  have d := (List.nodup_append.mp (unique_ports v ys)).2.1
  apply perm_of_nodup (decoded_unique d) (names_unique ds)
  intro s
  rw [mem_names]
  constructor
  · intro h
    obtain ⟨x,_,eq⟩ := List.mem_filterMap.mp h
    exact (lookup_sound eq).1
  · intro hs
    have nd := (List.nodup_append.mp (unique_ports u xs)).2.1
    have inc : is ⊆ ids (residual ys xs) := fun _ h => (List.mem_filter.mp (sub h)).1
    exact List.mem_filterMap.mpr ⟨_,on_red v u labels (s := s) (sub hs),
      lookup_complete nd inc hs⟩

def request (blue : List Cut) (is : List Nat) (e : Cut) : Option Request :=
  match lookup blue is (-e.1), lookup blue is e.2 with
  | some a, some b => if h : a.1 ≠ b.1 then some ⟨a,b,h⟩ else none
  | _, _ => none

def requests (xs ys : List Int) :=
  (residual xs ys).filterMap (request (residual ys xs) (start (outside xs) (residual ys xs)))

private theorem request_fields {r : Request} {e : Cut} (h : request es is e = some r) :
    lookup es is (-e.1) = some r.a ∧ lookup es is e.2 = some r.b := by
  unfold request at h
  split at h
  · split at h
    · have eq := Option.some.inj h
      subst r
      exact ⟨by assumption, by assumption⟩
    · contradiction
  · contradiction

private theorem slot_sublist (red : List Cut) :
    ((red.filterMap (request es is)).flatMap slots).Sublist (physical red es is) := by
  induction red with
  | nil => exact .slnil
  | cons e red ih =>
    rw [List.filterMap_cons]
    unfold physical at ih ⊢
    rw [List.flatMap_cons, List.filterMap_append]
    cases h : request es is e with
    | none => exact ih.trans (List.sublist_append_right _ _)
    | some r =>
      have hr := request_fields h
      simp only [ports,List.filterMap_cons,hr.1,hr.2,List.filterMap_nil,List.flatMap_cons]
      exact ih.append_left (slots r)

theorem requests_unique (v : Valid xs) (ys : List Int) :
    ((requests xs ys).flatMap slots).Nodup :=
  (slot_sublist _).nodup
    (decoded_unique (List.nodup_append.mp (unique_ports v ys)).2.1)

theorem on_live (xs ys : List Int) :
    On (start (outside xs) (residual ys xs)) (requests xs ys) := by
  intro r hr
  obtain ⟨e,_,h⟩ := List.mem_filterMap.mp hr
  have hc := request_fields h
  exact ⟨(lookup_sound hc.1).1, (lookup_sound hc.2).1⟩

/-- Each request really connects the two ports of a residual red cut. -/
theorem requests_sound {r : Request} (m : r ∈ requests xs ys) :
    (-(endpoint (residual ys xs) r.a),endpoint (residual ys xs) r.b) ∈ residual xs ys := by
  obtain ⟨e,me,h⟩ := List.mem_filterMap.mp m
  have hc := request_fields h
  rw [(lookup_sound hc.1).2,(lookup_sound hc.2).2,Int.neg_neg]
  exact me

private theorem two_ids {a b : Slot} {e : Cut} (red : e ∈ directed xs)
    (sub : is ⊆ ids (residual ys xs))
    (h₁ : lookup (residual ys xs) is (-e.1) = some a)
    (h₂ : lookup (residual ys xs) is e.2 = some b)
    (ne : -e.1 ≠ e.2) : a.1 ≠ b.1 := by
  rcases a with ⟨i,p⟩
  rcases b with ⟨j,q⟩
  intro ij
  change i = j at ij
  subst j
  have l := (lookup_sound h₁).2
  have r := (lookup_sound h₂).2
  have m := atCut_mem (i := i) (sub (lookup_sound h₁).1)
  have miss : atCut (residual ys xs) i ∉ bonds xs := by simpa using (List.mem_filter.mp m).2
  have rev : (-e.2,-e.1) ∈ bonds xs :=
    List.mem_append_right _ (Fragments.rev_mem red)
  cases p <;> cases q
  · exact ne (l.symm.trans r)
  · apply miss
    simp [endpoint] at l r
    rw [show atCut (residual ys xs) i = e from Prod.ext l r]
    exact List.mem_append_left _ red
  · apply miss
    simp [endpoint] at l r
    rw [show atCut (residual ys xs) i = (-e.2,-e.1) from Prod.ext (by omega) l]
    exact rev
  · exact ne (l.symm.trans r)

/-- Every two-sided request is represented, including in the case of
oppositely displayed cuts. The loop case is excluded by contraction. -/
theorem requests_complete (v : Valid xs) {a b : Slot} {e : Cut}
    (red : e ∈ residual xs ys)
    (h₁ : lookup (residual ys xs) (start (outside xs) (residual ys xs)) (-e.1) = some a)
    (h₂ : lookup (residual ys xs) (start (outside xs) (residual ys xs)) e.2 = some b) :
    ∃ r ∈ requests xs ys, r.a = a ∧ r.b = b := by
  have nd := (List.nodup_append.mp (unique_ports v ys)).2.1
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp red
  rw [he,List.flatMap_append,List.flatMap_cons] at nd
  have d := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  have ne : -e.1 ≠ e.2 := by simpa [ports] using d
  have sep := two_ids (List.mem_filter.mp red).1
    (fun _ m => (List.mem_filter.mp m).1) h₁ h₂ ne
  exact ⟨⟨a,b,sep⟩,List.mem_filterMap.mpr ⟨e,red,by simp [request,h₁,h₂,sep]⟩,rfl,rfl⟩

def initial (xs ys : List Int) := start (outside xs) (residual ys xs)

def retained (xs ys : List Int) (past : List Phase) := live (initial xs ys) past

def contact (blue : List Cut) (r : Request) : Cut :=
  (-(endpoint blue r.a),endpoint blue r.b)

def chosen (past : List Phase) := past.flatMap Phase.pairs

/-- The set F of actual red cuts in input orientation. -/
def installed (xs ys : List Int) (past : List Phase) :=
  (chosen past).map (contact (residual ys xs))

def active (xs ys : List Int) (past : List Phase) :=
  (residual xs ys).filter (fun e => e ∉ installed xs ys past)

variable {disp : List Phase → Display} {N h : Nat} {past : List Phase}

private theorem spent_eq (past : List Phase) : (chosen past).flatMap cuts = spent past := by
  induction past with
  | nil => rfl
  | cons p ps ih =>
    change (p.pairs ++ chosen ps).flatMap cuts = p.pairs.flatMap cuts ++ spent ps
    rw [List.flatMap_append,ih]

private theorem selected {es : List Request} (t : Trace disp es N h past) :
    chosen past ⊆ es := by
  induction t with
  | nil => simp [chosen]
  | @next old p _ _ sel ih =>
    intro r hr
    change r ∈ p.pairs ++ chosen old at hr
    rcases List.mem_append.mp hr with m | m
    · exact (List.mem_filter.mp (sel.sub.mem m)).1
    · exact ih m

private theorem from_cuts {rs : List Request} {blue : List Cut}
    (nd : (blue.flatMap ports).Nodup) (valid : On (ids blue) rs)
    (fresh : (rs.flatMap cuts).Nodup) :
    (rs.map (contact blue)).Nodup := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,List.nodup_append] at fresh
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (fun _ m => valid _ (.tail _ m)) fresh.2.1⟩
    intro m
    obtain ⟨s,ms,eq⟩ := List.mem_map.mp m
    have same := congrArg Prod.fst eq
    simp [contact] at same
    have same' := endpoint_inj nd (s := s.a) (t := r.a)
      (mem_names.mpr (valid s (.tail _ ms)).1)
      (mem_names.mpr (valid r (.head _)).1) same
    exact fresh.2.2 _ (.head _) _ (List.mem_flatMap.mpr ⟨s,ms,.head _⟩)
      (congrArg Prod.fst same'.symm)

theorem installed_spec (u : Valid ys) (t : Trace disp (requests xs ys) N h past) :
    (installed xs ys past).Nodup ∧ installed xs ys past ⊆ residual xs ys ∧
    (installed xs ys past).length = countPairs past := by
  refine ⟨?_,?_,?_⟩
  · apply from_cuts (List.nodup_append.mp (unique_ports u xs)).2.1
    · intro r hr
      have l := on_live xs ys r (selected t hr)
      exact ⟨(List.mem_filter.mp l.1).1,(List.mem_filter.mp l.2).1⟩
    · rw [spent_eq]
      exact (t.fresh (on_live xs ys)).1
  · intro e he
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp he
    exact requests_sound (selected t m)
  · simp [installed,chosen,countPairs,List.flatMap_def,List.length_flatten,Function.comp_def]

private theorem residual_nodup (v : Valid xs) (ys : List Int) :
    (residual xs ys).Nodup := by
  have nd := (List.nodup_append.mp (unique_ports v ys)).2.1
  generalize residual xs ys = rs at nd ⊢
  induction rs with
  | nil => simp
  | cons e rs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    exact List.nodup_cons.mpr ⟨fun hm =>
      nd.2.2 _ (.head _) _ (List.mem_flatMap.mpr ⟨e,hm,.head _⟩) rfl,ih nd.2.1⟩

theorem active_count (v : Valid xs) (u : Valid ys)
    (t : Trace disp (requests xs ys) N h past) :
    (active xs ys past).length + countPairs past = (residual xs ys).length := by
  obtain ⟨nd,sub,l⟩ := installed_spec u t
  have eq := perm_of_nodup nd
    (List.filter_sublist.nodup (residual_nodup v ys))
    (t := (residual xs ys).filter (fun e => decide (e ∈ installed xs ys past)))
    (by intro i; simp; exact fun m => sub m)
  have size := (List.filter_append_perm (fun e => decide (e ∈ installed xs ys past))
    (residual xs ys)).length_eq
  rw [List.length_append,← eq.length_eq,l] at size
  unfold active
  simp only [decide_not]
  rw [Nat.add_comm]
  exact size

theorem disjoint (u : Valid ys) (t : Trace disp (requests xs ys) N h past)
    {e : Cut} (m : e ∈ installed xs ys past) :
    ∀ x ∈ ports e, lookup (residual ys xs) (retained xs ys past) x = none := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
  have nd := (List.nodup_append.mp (unique_ports u xs)).2.1
  have lr := on_live xs ys r (selected t hr)
  intro z hz
  cases eq : lookup (residual ys xs) (retained xs ys past) z with
  | none => rfl
  | some s =>
    have hit := lookup_sound eq
    have hs := List.mem_filter.mp hit.1
    have si := (List.mem_filter.mp hs.1).1
    have fresh : s.1 ∉ spent past := of_decide_eq_true hs.2
    exfalso
    apply fresh
    rw [← spent_eq]
    refine List.mem_flatMap.mpr ⟨r,hr,?_⟩
    simp [contact,ports] at hz
    rcases hz with h₁ | h₂
    · have eq' := endpoint_inj nd (s := s) (t := r.a) (mem_names.mpr si)
        (mem_names.mpr (List.mem_filter.mp lr.1).1) (hit.2.trans h₁)
      rw [eq']
      exact .head _
    · have eq' := endpoint_inj nd (s := s) (t := r.b) (mem_names.mpr si)
        (mem_names.mpr (List.mem_filter.mp lr.2).1) (hit.2.trans h₂)
      rw [eq']
      exact .tail _ (.head _)

private theorem active_eq (u : Valid ys) (t : Trace disp (requests xs ys) N h past) :
    physical (active xs ys past) (residual ys xs) (retained xs ys past) =
    physical (residual xs ys) (residual ys xs) (retained xs ys past) := by
  unfold active physical
  generalize residual xs ys = rs
  induction rs with
  | nil => rfl
  | cons e rs ih =>
    rw [List.filter_cons,List.flatMap_cons,List.filterMap_append]
    simp only [decide_not] at ih
    by_cases m : e ∈ installed xs ys past
    · have l := disjoint u t m (-e.1) (.head _)
      have r := disjoint u t m e.2 (.tail _ (.head _))
      simp [m,l,r,ports,ih]
    · simp [m,ih]

theorem retained_nodup (xs ys : List Int) (past : List Phase) :
    (retained xs ys past).Nodup := List.filter_sublist.nodup (start_nodup _ _)

theorem live_slots (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (t : Trace disp (requests xs ys) N h past) :
    (physical (active xs ys past) (residual ys xs) (retained xs ys past)).Perm
      (names (retained xs ys past)) := by
  rw [active_eq u t]
  exact occurrence v u labels (retained_nodup _ _ _) (fun _ m => (List.mem_filter.mp m).1)

/-- Cut-by-cut incidence lists for the periodic input splits. -/
def site (blue : List Cut) (is : List Nat) (e : Cut) :=
  (ports e).filterMap (lookup blue is)

def sites (xs ys : List Int) (past : List Phase) :=
  (active xs ys past).map (site (residual ys xs) (retained xs ys past))

def redPositions (xs ys : List Int) (past : List Phase) :=
  (sites xs ys past).map (List.map Prod.fst)

/-- Record the tail on each oriented live arrow, using its current
physical side rather than the original cut orientation. -/
def tail (v : Display) (s : Slot) : Option Nat :=
  if onRight v s false then some s.1 else none

private theorem tails (v : Display) (is : List Nat) :
    (names is).filterMap (tail v) = is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change ((i,false) :: (i,true) :: names is).filterMap _ = _
    rw [List.filterMap_cons,List.filterMap_cons,ih]
    cases h : v.reversed i <;> simp [tail,onRight,h]

theorem sites_order (xs ys : List Int) (past : List Phase) :
    (sites xs ys past).flatten =
      physical (active xs ys past) (residual ys xs) (retained xs ys past) := by
  unfold sites physical
  induction active xs ys past with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.flatten_cons,List.flatMap_cons,List.filterMap_append,ih]
    rfl

theorem physical_tails (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (t : Trace disp (requests xs ys) N h past) :
    ((sites xs ys past).flatten.filterMap (tail (disp past))).Perm (retained xs ys past) := by
  rw [sites_order]
  have ord := (live_slots v u labels t).filterMap (tail (disp past))
  rw [tails] at ord
  exact ord

theorem physical_size (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) :
    (residual xs ys).length = (residual ys xs).length := by
  have eq := (frontier_perm v u labels).length_eq
  have cnt := labels.length_eq
  rw [List.length_map,List.length_map] at cnt
  have n : (outside xs).length = (outside ys).length := by
    cases xs <;> cases ys <;> simp_all [outside]
  rw [frontier,frontier,List.length_append,List.length_append,n,port_count,port_count] at eq
  omega

def initialSplits (xs ys : List Int) := splits (outside xs) (residual ys xs)

def size (xs ys : List Int) := (residual ys xs).length + 1

/-- Two live ends on a remaining red position are still a request. -/
theorem live_request (v : Valid xs) (u : Valid ys) {a b : Slot}
    (m : [a,b] ∈ sites xs ys past) :
    ∃ r ∈ remaining (requests xs ys) past, r.a = a ∧ r.b = b := by
  obtain ⟨e,he,h⟩ := List.mem_map.mp m
  have red := (List.mem_filter.mp he).1
  let f := lookup (residual ys xs) (retained xs ys past)
  have both : f (-e.1) = some a ∧ f e.2 = some b := by
    change [-e.1,e.2].filterMap f = [a,b] at h
    cases l : f (-e.1) <;> cases r : f e.2 <;> simp [l,r] at h ⊢
    exact h
  have expand {i : Slot} {z : Int} (m : f z = some i) :
      lookup (residual ys xs) (initial xs ys) z = some i ∧ i.1 ∉ spent past := by
    have d := lookup_sound m
    have mem := List.mem_filter.mp d.1
    refine ⟨?_,of_decide_eq_true mem.2⟩
    rw [← d.2]
    exact lookup_complete (List.nodup_append.mp (unique_ports u xs)).2.1
      (fun _ hl => (List.mem_filter.mp hl).1) mem.1
  obtain ⟨la,fresh₁⟩ := expand both.1
  obtain ⟨lb,fresh₂⟩ := expand both.2
  obtain ⟨r,h,e₁,e₂⟩ := requests_complete v red la lb
  exact ⟨r,List.mem_filter.mpr ⟨h,by simp [e₁,e₂,fresh₁,fresh₂]⟩,e₁,e₂⟩

/-- A real double site has an incoming head and outgoing tail on one
reference path. The path labels strictly decrease along this arrow. -/
def joint (d : Display) (a b : Slot) : Prop :=
  a = headSlot d a.1 ∧ b = tailSlot d b.1 ∧
  d.piece a.1 = d.piece b.1 ∧ d.pos b.1 < d.pos a.1

def normal (d : Display) (x : List Slot) : Prop :=
  ∀ a b, x = [a,b] → joint d a b ∨ joint d b a

private theorem inward_joint {r : Request} {d : Display}
    (pos : Positioned d) (inward : eligible d r = false) :
    joint d r.a r.b ∨ joint d r.b r.a := by
  simp only [eligible, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
    decide_eq_false_iff_not, Classical.not_not] at inward
  have same := inward.1
  have diff := pos _ _ r.distinct same
  have k := inward.2
  simp only [localKind, same, if_pos, onRight, Bool.xor_false] at k
  have aux (a b c d : Bool) (k : pairKind (a ^^ b) (c ^^ d) = .inward) :
      a = !b ∧ c = d := by
    revert k
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  by_cases lt : d.pos r.a.1 < d.pos r.b.1
  · rw [decide_eq_true lt,if_pos rfl] at k
    have z := aux _ _ _ _ k
    exact .inr ⟨Prod.ext rfl z.2,Prod.ext rfl z.1,same.symm,lt⟩
  · rw [decide_eq_false lt,if_neg (by decide)] at k
    have z := aux _ _ _ _ k
    exact .inl ⟨Prod.ext rfl z.2,Prod.ext rfl z.1,same,by omega⟩

def ready (xs ys : List Int) (past : List Phase) (d : Display)
    (h : Nat) (bad : Nat → Bool) :=
  Prepared d (remaining (requests xs ys) past) (retained xs ys past)
    (redPositions xs ys past) h (size xs ys) bad

variable {d : Display} {bad : Nat → Bool}

theorem site_dichotomy (v : Valid xs) (u : Valid ys) (ord : Positioned d)
    (ok : ready xs ys past d h bad) {x : List Slot} (m : x ∈ sites xs ys past) :
    normal d x ∨ (x ≠ [] ∧ ∀ s ∈ x, bad s.1 = true) := by
  by_cases good : normal d x
  · exact .inl good
  right
  simp only [normal,Classical.not_forall] at good
  obtain ⟨a,b,rfl,no⟩ := good
  obtain ⟨r,hr,rfl,rfl⟩ := live_request v u m
  have yes : eligible d r = true := by
    cases he : eligible d r
    · exact False.elim (no (inward_joint ord he))
    · rfl
  refine ⟨by simp,?_⟩
  intro s hs
  apply ok.fixed
  refine List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨hr,yes⟩,?_⟩
  simp [cuts] at hs ⊢
  grind

abbrev Site := List Slot
abbrev Piece := List Site

/-- A piece is a short run of real cuts, or an isolated split site
whose incident labels are all blocked. The latter stands for dummies. -/
def legal (d : Display) (bad : Nat → Bool) (h : Nat) (p : Piece) :=
  (p.length < h ∧ ∀ x ∈ p, normal d x) ∨ (∃ x, p = [x] ∧ ∀ s ∈ x, bad s.1 = true)

private def blockedCount (bad : Nat → Bool) (vs : List Site) :=
  vs.flatten.countP (fun s => bad s.1)

private def acceptable (d : Display) (bad : Nat → Bool) (vs : List Site) :=
  ∀ x ∈ vs, normal d x ∨ (x ≠ [] ∧ ∀ s ∈ x, bad s.1 = true)

/-- Both sites of this adjacent pair belong to one physical piece. -/
def Together (ps : List Piece) (i : Nat) : Prop :=
  ∃ l p r, ps = l ++ p :: r ∧ l.flatten.length ≤ i ∧ i+1 < l.flatten.length + p.length

def Neighbors (d : Display) (allow : Nat → Prop) (ps : List Piece) : Prop :=
  ∀ i, i+1 < ps.flatten.length → allow i → allow (i+1) →
    normal d (ps.flatten[i]?.getD []) → normal d (ps.flatten[i+1]?.getD []) → Together ps i

private theorem single_neighbors (d : Display) (allow : Nat → Prop) (p : Piece) :
    Neighbors d allow [p] := by
  intro i hi _ _ _ _
  exact ⟨[],p,[],rfl,Nat.zero_le _,by simpa using hi⟩

private theorem join_neighbors {allow : Nat → Prop} {ps qs : List Piece} {x : Site}
    (left : Neighbors d (fun _ => True) ps) (right : Neighbors d allow qs)
    (skip : allow ps.flatten.length → ¬ normal d x)
    (shift : ∀ j, allow (ps.flatten.length + 1 + j) → allow j) :
    Neighbors d allow (ps ++ [x]::qs) := by
  intro i hi a b na nb
  simp only [List.flatten_append,List.flatten_cons,List.singleton_append,
    List.length_append,List.length_cons] at hi na nb
  by_cases first : i+1 < ps.flatten.length
  · rw [List.getElem?_append_left (by omega)] at na
    rw [List.getElem?_append_left first] at nb
    obtain ⟨l,p,r,rfl,lo,up⟩ := left i first trivial trivial na nb
    exact ⟨l,p,r ++ [x]::qs,by simp,lo,up⟩
  have off (k : Nat) (ok : allow k)
      (real : normal d ((ps.flatten ++ x :: qs.flatten)[k]?.getD [])) :
      k ≠ ps.flatten.length := by
    rintro rfl
    apply skip ok
    simpa [List.getElem?_append_right (Nat.le_refl _)] using real
  have before := off _ a na
  have after := off _ b nb
  let j := i - (ps.flatten.length + 1)
  have eql : ps.flatten.length + 1 + j = i := by unfold j; omega
  rw [List.getElem?_append_right (by omega),
    show i - ps.flatten.length = j+1 by omega,List.getElem?_cons_succ] at na
  rw [List.getElem?_append_right (by omega),
    show i+1 - ps.flatten.length = j+1+1 by omega,List.getElem?_cons_succ] at nb
  obtain ⟨l,p,r,rfl,lo,up⟩ := right j (by omega)
    (shift _ (by rwa [eql])) (shift _ (by rwa [← Nat.add_assoc,eql])) na nb
  refine ⟨ps ++ [x]::l,p,r,by simp,?_,?_⟩ <;>
    simp only [List.flatten_append,List.flatten_cons,List.length_append,List.length_cons,
      List.length_nil] <;> omega

private theorem periodic_neighbors {ps : List Piece} (ok : Neighbors d (fun _ => True) ps) :
    Neighbors d (fun i => ¬ h ∣ i+1) ps :=
  fun i bound _ _ => ok i bound trivial trivial

private theorem separate_exceptions (vs pre : List Site) (short : pre.length + vs.length < h)
    (before : ∀ x ∈ pre, normal d x) (ok : acceptable d bad vs) :
    ∃ ps : List Piece, ps.flatten = pre ++ vs ∧ (∀ p ∈ ps, legal d bad h p) ∧
      ps.length ≤ 1 + 2 * blockedCount bad vs ∧ Neighbors d (fun _ => True) ps := by
  induction vs generalizing pre with
  | nil =>
    rw [List.append_nil]
    refine ⟨[pre],by simp,?_,by simp,single_neighbors _ _ _⟩
    exact fun p m => by rw [List.mem_singleton.mp m]; exact .inl ⟨by simpa using short,before⟩
  | cons x vs ih =>
    rw [List.length_cons] at short
    have tail : acceptable d bad vs := fun y m => ok y (.tail _ m)
    have add : blockedCount bad (x::vs) =
        x.countP (fun s => bad s.1) + blockedCount bad vs := by simp [blockedCount]
    by_cases real : normal d x
    · obtain ⟨ps,eq,lg,len,near⟩ := ih (pre ++ [x]) (by simp; omega) (by
        intro y m
        rcases List.mem_append.mp m with l | r
        · exact before y l
        · rwa [List.mem_singleton.mp r]) tail
      exact ⟨ps,by simpa using eq,lg,by rw [add]; omega,near⟩
    · obtain ⟨ne,dropped⟩ := (ok x (.head _)).resolve_left real
      obtain ⟨ps,eq,lg,len,near⟩ := ih [] (by simp; omega) (by simp) tail
      have atLeast : 1 ≤ x.countP (fun s => bad s.1) := by
        rw [List.countP_eq_length_filter,List.filter_eq_self.mpr dropped]
        cases x <;> simp_all
      refine ⟨pre::[x]::ps,by simp [eq],?_,?_,
        join_neighbors (single_neighbors d _ pre) near (fun _ => real) (fun _ _ => trivial)⟩
      · intro p m
        rcases List.mem_cons.mp m with rfl | m
        · exact .inl ⟨by omega,before⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact .inr ⟨x,rfl,dropped⟩
        exact lg _ m
      · rw [List.length_cons,List.length_cons,add]
        omega

private theorem separate_periodic {vs : List Site} {zs : List Nat}
    (cut : Every h (vs.map (List.map Prod.fst)) zs)
    (dropped : ∀ i ∈ zs, bad i = true) (ok : acceptable d bad vs) :
    ∃ ps : List Piece, ps.flatten = vs ∧ (∀ p ∈ ps, legal d bad h p) ∧
      h*ps.length ≤ 2*vs.length + h*(1 + 2 * blockedCount bad vs) ∧
      Neighbors d (fun i => ¬ h ∣ i+1) ps := by
  generalize eq : vs.map (List.map Prod.fst) = vs' at cut
  induction cut generalizing vs with
  | @last xs small =>
    rw [← eq,List.length_map] at small
    obtain ⟨ps,flat,lg,len,near⟩ := separate_exceptions vs [] (by simpa using small) (by simp) ok
    exact ⟨ps,flat,lg,by have := Nat.mul_le_mul_left h len; omega,periodic_neighbors near⟩
  | @mark xs x ys zs full _ ih =>
    obtain ⟨pre,tail,eq₁,eq₂,eq₃⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨e,post,eq₄,eq₅,eq₆⟩ := List.map_eq_cons_iff.mp eq₃
    subst tail vs
    have left : acceptable d bad pre := fun y m => ok y (List.mem_append_left _ m)
    have right : acceptable d bad post :=
      fun y m => ok y (List.mem_append_right _ (.tail _ m))
    have edge : ∀ s ∈ e, bad s.1 = true := by
      intro s m
      apply dropped
      apply List.mem_append_left
      rw [← eq₅]
      exact List.mem_map_of_mem m
    rw [← eq₂,List.length_map] at full
    obtain ⟨ps,a,b,c,pl⟩ := separate_exceptions (h := h) pre [] (by simp; omega) (by simp) left
    obtain ⟨qs,u,v,w,qr⟩ := ih (fun i m => dropped i (List.mem_append_right _ m)) right eq₆
    refine ⟨ps ++ [e]::qs,by simp [a,u],?_,?_,?_⟩
    · intro p m
      rcases List.mem_append.mp m with l | r
      · exact b p l
      rcases List.mem_cons.mp r with rfl | r
      · exact .inr ⟨e,rfl,edge⟩
      exact v p r
    · have z := Nat.mul_le_mul_left h c
      have count : blockedCount bad (pre ++ e::post) =
          blockedCount bad pre + (e.countP (fun s => bad s.1) + blockedCount bad post) :=
        by simp [blockedCount]
      rw [List.length_append,List.length_cons,List.length_append,List.length_cons,count]
      simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm h 2] at z w ⊢
      omega
    · have length : ps.flatten.length + 1 = h := by rw [a,List.nil_append,full]
      apply join_neighbors pl qr
      · intro keep _
        exact keep (length.symm ▸ Nat.dvd_refl h)
      · intro j valid hit
        exact valid (by rw [length,Nat.add_assoc]; exact Nat.dvd_add (Nat.dvd_refl h) hit)

def pieces (d : Display) (blocks : List Piece) :=
  blocks.map (fun p => p.flatten.filterMap (tail d))

theorem flatten_pieces (d : Display) (blocks : List Piece) :
    (pieces d blocks).flatten = blocks.flatten.flatten.filterMap (tail d) := by
  induction blocks with
  | nil => rfl
  | cons p blocks ih =>
    simp only [pieces,List.map_cons,List.flatten_cons,List.flatten_append,List.filterMap_append]
    exact congrArg (List.append _) ih

private theorem names_count (bad : Nat → Bool) (is : List Nat) :
    (names is).countP (fun s => bad s.1) = 2*(is.filter bad).length := by
  rw [← List.countP_eq_length_filter]
  induction is with
  | nil => rfl
  | cons i is ih =>
    change ((i,false) :: (i,true) :: names is).countP _ = _
    rw [List.countP_cons,List.countP_cons,List.countP_cons,ih]
    simp only
    split <;> omega

/-- Cut the input in physical order. The extra isolated pieces represent
the split sites and are included even in the piece count. -/
private theorem partition_adjacent (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (t : Trace disp (requests xs ys) (size xs ys) h past) (ord : Positioned (disp past))
    (ok : ready xs ys past (disp past) h bad) :
    ∃ blocks, blocks.flatten = sites xs ys past ∧
      (∀ p ∈ blocks, legal (disp past) bad h p) ∧ h*blocks.length ≤ 22*size xs ys + h ∧
      Neighbors (disp past) (fun i => ¬ h ∣ i+1) blocks ∧
      (pieces (disp past) blocks).flatten.Perm (retained xs ys past) := by
  obtain ⟨zs,cut,drop⟩ := ok.regular
  have acc : acceptable (disp past) bad (sites xs ys past) :=
    fun _ m => site_dichotomy v u ord ok m
  obtain ⟨ps,flat,lg,ct,near⟩ := separate_periodic cut drop acc
  refine ⟨ps,flat,lg,?_,near,?_⟩
  · have hits := (live_slots v u labels t).countP_eq (fun s => bad s.1)
    rw [names_count] at hits
    have le := ok.few
    have sz := active_count v u t
    rw [physical_size v u labels] at sz
    unfold blockedCount at ct
    rw [sites_order,hits,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm h 2,
      Nat.mul_left_comm h 2] at ct
    rw [sites,List.length_map] at ct
    unfold size at le ⊢
    omega
  · rw [flatten_pieces,flat]
    exact physical_tails v u labels t

theorem partition (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (t : Trace disp (requests xs ys) (size xs ys) h past) (ord : Positioned (disp past))
    (ok : ready xs ys past (disp past) h bad) :
    ∃ blocks, blocks.flatten = sites xs ys past ∧
      (∀ p ∈ blocks, legal (disp past) bad h p) ∧ h*blocks.length ≤ 22*size xs ys + h ∧
      (pieces (disp past) blocks).flatten.Perm (retained xs ys past) := by
  obtain ⟨ps,flat,lg,ct,_,ord⟩ := partition_adjacent v u labels t ord ok
  exact ⟨ps,flat,lg,ct,ord⟩

/-- The order on the initial target is fixed by the physical blue cuts.
Only the updates after a nonempty history use the supplied display rule. -/
def evolve (xs ys : List Int) (later : List Phase → Display) : List Phase → Display
  | [] => reference (outside xs) (residual ys xs)
  | p :: ps => later (p :: ps)

theorem evolve_order (xs ys : List Int) {later : List Phase → Display}
    (ordered : ∀ ps, ps ≠ [] → Positioned (later ps)) :
    ∀ ps, Positioned (evolve xs ys later ps) := by
  intro ps
  cases ps with
  | nil => exact reference_order _ _
  | cons p ps => exact ordered _ (by simp)

theorem slots_per_site {x : List Nat} (m : x ∈ redPositions xs ys past) : x.length ≤ 2 := by
  obtain ⟨site',ms,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ms
  rw [List.length_map]
  exact List.length_filterMap_le _ _

/-- Selection and input splitting for arbitrary nonempty valid words.
The supplied display evolution affects which selections are useful.
This theorem does not assert that the later displays have been executed. -/
theorem prepare_input_adjacent (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 0 < h)
    (ordered : ∀ ps, Positioned (disp ps)) :
    ∃ past bad blocks,
      Trace disp (requests xs ys) (size xs ys) h past ∧ past.length ≤ 6*h ∧
      ready xs ys past (disp past) h bad ∧ blocks.flatten = sites xs ys past ∧
      (∀ p ∈ blocks, legal (disp past) bad h p) ∧ h*blocks.length ≤ 22*size xs ys + h ∧
      Neighbors (disp past) (fun i => ¬ h ∣ i+1) blocks ∧
      ∀ graph : List Nat → Trimming.Graph, ∃ pool : Assembly.Pool xs.length h,
        pool.N = size xs ys ∧ pool.F = countPairs past ∧ pool.splits = initialSplits xs ys ∧
        pool.pieces = pieces (disp past) blocks ∧ pool.blocked = bad ∧ pool.graph = graph := by
  have small : size xs ys ≤ xs.length := by
    have hl := labels.length_eq
    rw [List.length_map,List.length_map] at hl
    have le := residual_count ne xs
    unfold size
    omega
  have uncommon : (residual ys xs).flatMap ports |>.Nodup :=
    (List.nodup_append.mp (unique_ports u xs)).2.1
  have count : (initial xs ys).length + initialSplits xs ys + 1 = size xs ys :=
    congrArg (· + 1) (start_size (outside xs) (residual ys xs))
  obtain ⟨past,t,len,choose⟩ := Assembly.choose_pool disp ordered (on_live xs ys)
    (requests_unique v ys) (start_nodup _ _) count (two_splits xs uncommon) small hp
  have num : (redPositions xs ys past).length ≤ size xs ys := by
    rw [redPositions,sites,List.length_map,List.length_map]
    have eq := active_count v u t
    rw [physical_size v u labels] at eq
    unfold size
    omega
  obtain ⟨bad,b,make⟩ := choose _ num (fun _ m => slots_per_site m)
  obtain ⟨blocks,eq,lg,ct,near,ord⟩ := partition_adjacent v u labels t (ordered past) b
  exact ⟨past,bad,blocks,t,len,b,eq,lg,ct,near,make _ ord⟩

theorem prepare_input (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 0 < h)
    (ordered : ∀ ps, Positioned (disp ps)) :
    ∃ past bad blocks,
      Trace disp (requests xs ys) (size xs ys) h past ∧ past.length ≤ 6*h ∧
      ready xs ys past (disp past) h bad ∧ blocks.flatten = sites xs ys past ∧
      (∀ p ∈ blocks, legal (disp past) bad h p) ∧ h*blocks.length ≤ 22*size xs ys + h ∧
      ∀ graph : List Nat → Trimming.Graph, ∃ pool : Assembly.Pool xs.length h,
        pool.N = size xs ys ∧ pool.F = countPairs past ∧ pool.splits = initialSplits xs ys ∧
        pool.pieces = pieces (disp past) blocks ∧ pool.blocked = bad ∧ pool.graph = graph := by
  obtain ⟨past,bad,blocks,t,len,b,eq,lg,ct,_,make⟩ :=
    prepare_input_adjacent v u ne labels hp ordered
  exact ⟨past,bad,blocks,t,len,b,eq,lg,ct,make⟩

def picked (xs ys : List Int) (keep : List Nat) :=
  keep.map (atCut (residual ys xs))

private theorem nodup_ports {rs ps : List Cut} (nd : rs.Nodup)
    (all : (rs.flatMap ports).Nodup) (sub : ps ⊆ rs) (once : ps.Nodup) :
    (ps.flatMap ports).Nodup := by
  let test := fun e => decide (e ∈ ps)
  have f := perm_of_nodup once (List.filter_sublist.nodup nd) (t := rs.filter test)
    (by intro i; simp [test]; exact fun m => sub m)
  have small : ((rs.filter test).flatMap ports).Sublist (rs.flatMap ports) := by
    clear f sub all nd
    induction rs with
    | nil => exact .slnil
    | cons r rs ih =>
      rw [List.filter_cons,List.flatMap_cons]
      split
      · rw [List.flatMap_cons]
        exact ih.append_left _
      · exact ih.trans (List.sublist_append_right _ _)
  exact (f.flatMap_right ports).symm.nodup (small.nodup all)

private theorem picked_nodup (u : Valid ys) (nd : is.Nodup)
    (sub : is ⊆ ids (residual ys xs)) :
    (picked xs ys is).Nodup := by
  have all : ((ids (residual ys xs)).map (atCut (residual ys xs))).Nodup := by
    rw [atCut_map]
    exact residual_nodup u xs
  unfold picked
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons,List.nodup_cons]
    rw [List.nodup_cons] at nd
    refine ⟨?_,ih nd.2 (fun _ m => sub (.tail _ m))⟩
    intro m
    obtain ⟨j,hj,e⟩ := List.mem_map.mp m
    have eq := inject all (sub (.tail _ hj)) (sub (.head _)) e
    exact nd.1 (eq ▸ hj)

theorem picked_sub (sub : is ⊆ retained xs ys past) : picked xs ys is ⊆ residual ys xs := by
  intro e m
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
  exact atCut_mem (List.mem_filter.mp (List.mem_filter.mp (sub hi)).1).1

/-- The selected red and blue contacts form a matching of physical ports.
In particular they do not conflict even when displayed in reversed order. -/
theorem end_disjoint (v : Valid xs) (u : Valid ys)
    (t : Trace disp (requests xs ys) N h past)
    (nd : is.Nodup) (sub : is ⊆ retained xs ys past) :
    ((installed xs ys past ++ picked xs ys is).flatMap ports).Nodup := by
  have red := installed_spec u t
  have small : retained xs ys past ⊆ ids (residual ys xs) :=
    fun _ m => (List.mem_filter.mp (List.mem_filter.mp m).1).1
  have blue := picked_nodup u nd (fun _ m => small (sub m))
  have blueEnds := (List.nodup_append.mp (unique_ports u xs)).2.1
  rw [List.flatMap_append,List.nodup_append]
  refine ⟨nodup_ports (residual_nodup v ys)
    (List.nodup_append.mp (unique_ports v ys)).2.1 red.2.1 red.1,
    nodup_ports (residual_nodup u xs) blueEnds (picked_sub sub) blue,?_⟩
  intro x hx y hy eq
  subst y
  obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨f,hf,hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  have no := disjoint u t he x hx
  have yes (b : Bool) := lookup_complete blueEnds small (s := (i,b)) (sub hi)
  simp [ports] at hy
  rcases hy with rfl | rfl
  · have := no.symm.trans (yes false)
    contradiction
  · have := no.symm.trans (yes true)
    contradiction

private theorem peak {α : Type} (f : α → Nat) (ts : List α) (ne : ts ≠ []) :
    ∃ t ∈ ts, (ts.map f).sum ≤ ts.length * f t := by
  have best : ∃ t ∈ ts, ∀ a ∈ ts, f a ≤ f t := by
    induction ts with
    | nil => contradiction
    | cons x xs ih =>
      by_cases empty : xs = []
      · subst xs
        exact ⟨x,.head _,by simp⟩
      obtain ⟨y,hy,b⟩ := ih empty
      by_cases le : f x ≤ f y
      · exact ⟨y,.tail _ hy,fun a m => (List.mem_cons.mp m).elim
          (fun e => e.symm ▸ le) (b a)⟩
      · exact ⟨x,.head _,fun a m => (List.mem_cons.mp m).elim
          (fun e => Nat.le_of_eq (congrArg f e))
          (fun ha => Nat.le_trans (b a ha) (Nat.le_of_not_ge le))⟩
  obtain ⟨t,mt,high⟩ := best
  refine ⟨t,mt,?_⟩
  clear ne mt
  induction ts with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun a ha => high a (.tail _ ha))) (high x (.head _))

/-- The parity-and-mark experiment admits a single outcome with the
contact gain. Choosing this outcome alone need not balance the clocks. -/
theorem gain_outcome {n : Nat} (pool : Assembly.Pool n h) (hp : 0 < h) :
    let k := Trimming.keep h (List.range pool.N) pool.graph
    ∃ t ∈ pool.outcomes, t.1 ∈ picks pool.blocked pool.pieces ∧ (k t).Sublist t.1 ∧
      h*pool.N ≤ 2*h*((k t).length + pool.F) + (3*h + 10*pool.N) := by
  intro k
  have ne := (Trimming.sample_fields h pool.N hp pool.blocked pool.pieces pool.graph).1
  have pos : 0 < pool.outcomes.length := Nat.pos_of_ne_zero (List.range_ne_nil.mp ne)
  obtain ⟨t,mt,high⟩ := peak (fun t => (k t).length) pool.outcomes
    (by intro eq; rw [eq] at pos; contradiction)
  have inSet := mt
  obtain ⟨mark,_,found⟩ := List.mem_flatMap.mp inSet
  obtain ⟨p,hp',eq⟩ := List.mem_map.mp found
  have pick : t.1 ∈ picks pool.blocked pool.pieces := by rw [← eq]; exact hp'
  refine ⟨t,mt,pick,Trimming.prune_sublist _ _ _ _ _ _,?_⟩
  have average := Trimming.contact_gain h pool.N pool.F pool.splits hp pool.blocked pool.pieces
    pool.graph pool.live_count pool.few_splits pool.few_blocked
  have m : mass (pool.outcomes.map k) ≤ pool.outcomes.length * (k t).length := by
    rw [mass,List.map_map]
    exact high
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.add_mul,Nat.mul_assoc (2*h),Nat.mul_comm ((k t).length + pool.F),Nat.mul_add]
  exact Nat.le_trans average (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right m _)) _)

/-- Given reference displays and an arbitrary rule for row dependencies,
the selected contacts satisfy the physical, counting and alternation
requirements below. This predicate does not assert that any display is
reachable by flips or that the two clocks are balanced. -/
structure Admissible (xs ys : List Int) (disp : List Phase → Display) (h : Nat)
    (past : List Phase) (bad : Nat → Bool) (blocks : List Piece) (keep : List Nat) : Prop where
  trace : Trace disp (requests xs ys) (size xs ys) h past
  phases : past.length ≤ 6*h
  splits : initialSplits xs ys ≤ 2
  total : size xs ys + commonCount xs ys = xs.length
  prepared : ready xs ys past (disp past) h bad
  partition : blocks.flatten = sites xs ys past
  pieces_ok : ∀ p ∈ blocks, legal (disp past) bad h p
  few_pieces : h*blocks.length ≤ 22*size xs ys + h
  red : installed xs ys past ⊆ residual xs ys
  blue : picked xs ys keep ⊆ residual ys xs
  matching : ((installed xs ys past ++ picked xs ys keep).flatMap ports).Nodup
  unblocked : ∀ i ∈ keep, bad i = false
  spacing : ∀ i j u w, u ++ i::j::w ∈ pieces (disp past) blocks → i ∈ keep → j ∈ keep → False
  short : ∀ i m, Walk (disp past) (remaining (requests xs ys) past)
    (fun x => decide (x ∉ keep)) i m → m + 1 ≤ h

structure Selection (xs ys : List Int) (disp : List Phase → Display) (h : Nat)
    (past : List Phase) (bad : Nat → Bool) (blocks : List Piece) (keep : List Nat) : Prop
    extends Admissible xs ys disp h past bad blocks keep where
  gain : h*size xs ys ≤ 2*h*((picked xs ys keep).length + (installed xs ys past).length)
    + (3*h + 10*size xs ys)

/-- The matching, separation and row-length statements hold for every
subsequence, before and after the clock trials are evaluated. -/
theorem admissible {blocks : List Piece} {keep chosen : List Nat}
    (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (t : Trace disp (requests xs ys) (size xs ys) h past) (len : past.length ≤ 6*h)
    (ok : ready xs ys past (disp past) h bad) (flat : blocks.flatten = sites xs ys past)
    (lg : ∀ p ∈ blocks, legal (disp past) bad h p) (ct : h*blocks.length ≤ 22*size xs ys + h)
    (pick : chosen ∈ picks bad (pieces (disp past) blocks)) (trim : keep.Sublist chosen) :
    Admissible xs ys disp h past bad blocks keep := by
  have ord : (pieces (disp past) blocks).flatten.Perm (retained xs ys past) := by
    rw [flatten_pieces,flat]
    exact physical_tails v u labels t
  have once := ord.symm.nodup (retained_nodup _ _ _)
  have incl : keep.Sublist (pieces (disp past) blocks).flatten :=
    trim.trans ((picks_sublist pick).trans List.filter_sublist)
  have sub : keep ⊆ retained xs ys past := fun _ m => ord.mem_iff.mp (incl.mem m)
  have fi := installed_spec u t
  have nz : xs ≠ [] := by
    intro eq
    have l := labels.length_eq
    simp [eq] at l
    exact ne (List.length_eq_zero_iff.mp l.symm)
  have total : size xs ys + commonCount xs ys = xs.length := by
    rw [size,← physical_size v u labels]
    exact residual_count nz ys
  exact ⟨t,len,
    two_splits xs (List.nodup_append.mp (unique_ports u xs)).2.1,
    total,ok,flat,lg,ct,fi.2.1,picked_sub sub,end_disjoint v u t (incl.nodup once) sub,
    fun i m => by simpa using (List.mem_filter.mp ((picks_sublist pick).mem (trim.mem m))).2,
    picks_separated once pick trim,fun _ _ w => ok.picked_rows pick trim w⟩

theorem choice_mem {n copies i : Nat} (pool : Assembly.Pool n h)
    (hi : i ∈ pool.trials copies) :
    (pool.choice copies i).1 ∈ picks pool.blocked pool.pieces := by
  let ts := (List.replicate copies pool.outcomes).flatten
  have lt : i < ts.length := List.mem_range.mp hi
  have mem : pool.choice copies i ∈ ts := by
    change (ts[i]?).getD _ ∈ ts
    rw [List.getElem?_eq_getElem lt]
    exact List.getElem_mem lt
  obtain ⟨a,ma,m⟩ := List.mem_flatten.mp mem
  rw [(List.mem_replicate.mp ma).2] at m
  unfold Assembly.Pool.outcomes at m
  obtain ⟨_,_,mb⟩ := List.mem_flatMap.mp m
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp mb
  rw [← eq]
  exact hp

/-- Trial indices include repetitions used for clock and direction coins. -/
theorem all_trials {blocks : List Piece} {copies : Nat}
    (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (t : Trace disp (requests xs ys) (size xs ys) h past) (len : past.length ≤ 6*h)
    (ok : ready xs ys past (disp past) h bad) (flat : blocks.flatten = sites xs ys past)
    (lg : ∀ p ∈ blocks, legal (disp past) bad h p) (ct : h*blocks.length ≤ 22*size xs ys + h)
    (pool : Assembly.Pool xs.length h) (pp : pool.pieces = pieces (disp past) blocks)
    (pb : pool.blocked = bad) {i : Nat} (hi : i ∈ pool.trials copies) :
    Admissible xs ys disp h past bad blocks (pool.kept copies i) := by
  have pick := choice_mem pool hi
  rw [pp,pb] at pick
  exact admissible v u ne labels t len ok flat lg ct pick (Trimming.prune_sublist _ _ _ _ _ _)

theorem select_contacts (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 0 < h)
    (ordered : ∀ ps, Positioned (disp ps))
    (graph : List Phase → (Nat → Bool) → List Piece → List Nat → Trimming.Graph) :
    ∃ past bad blocks sample,
      sample ∈ Trimming.samples h (List.range (size xs ys))
        (picks bad (pieces (disp past) blocks)) ∧
      Selection xs ys disp h past bad blocks
        (Trimming.keep h (List.range (size xs ys)) (graph past bad blocks) sample) := by
  obtain ⟨past,bad,blocks,t,len,ok,flat,lg,ct,build⟩ :=
    prepare_input v u ne labels hp ordered
  obtain ⟨pool,pn,pf,_,pp,pb,pg⟩ := build (graph past bad blocks)
  obtain ⟨sample,mem,pick,trim,le⟩ := gain_outcome pool hp
  unfold Assembly.Pool.outcomes at mem
  rw [pn,pb,pp] at mem
  rw [pb,pp] at pick
  rw [pn,pg] at trim
  rw [pn,pg,pf] at le
  have fi := installed_spec u t
  refine ⟨past,bad,blocks,sample,mem,admissible v u ne labels t len ok flat lg ct pick trim,?_⟩
  rw [picked,List.length_map,fi.2.2]
  exact le

/-- All signed permutations of positive size give concrete contact
selections. The initial display is computed from the actual input and
sorted target. Later reference displays may depend on the whole history. -/
theorem signed_contacts {n : Nat} (positive : 0 < n)
    (labels : (xs.map Int.natAbs).Perm (List.range' 1 n)) (hp : 0 < h)
    (later : List Phase → Display)
    (ordered : ∀ ps, ps ≠ [] → Positioned (later ps))
    (graph : List Phase → (Nat → Bool) → List Piece → List Nat → Trimming.Graph) :
    let ds := evolve xs (sorted n) later
    ∃ past bad blocks sample,
      sample ∈ Trimming.samples h (List.range (size xs (sorted n)))
        (picks bad (pieces (ds past) blocks)) ∧
      Selection xs (sorted n) ds h past bad blocks
        (Trimming.keep h (List.range (size xs (sorted n))) (graph past bad blocks) sample) := by
  have lab : ((sorted n).map Int.natAbs).Perm (List.range' 1 n) := by
    simp [sorted,List.map_map,Function.comp_def]
  apply select_contacts (valid_of_labels labels) (valid_of_labels lab) _
    (labels.trans lab.symm) hp (evolve_order xs (sorted n) ordered) graph
  intro eq
  have len := lab.length_eq
  simp [eq] at len
  omega

/-- Follow selected arrows through actual red positions. The two
orientations of a position encode the same continuation. -/
inductive Chain (d : Display) (sites : List Site) (keep : List Nat) :
    Nat → Nat → Nat → Prop
  | one {i} (m : i ∈ keep) : Chain d sites keep i i 1
  | step {i j k length} (m : i ∈ keep)
      (next : [headSlot d i,tailSlot d j] ∈ sites ∨ [tailSlot d j,headSlot d i] ∈ sites)
      (rest : Chain d sites keep j k length) :
      Chain d sites keep i k (length+1)

variable {blocks : List Piece} {keep : List Nat}

private theorem continuation (v : Valid xs) (u : Valid ys)
    (sel : Admissible xs ys disp h past bad blocks keep)
    {i j : Nat} (hi : i ∈ keep)
    (next : [headSlot (disp past) i,tailSlot (disp past) j] ∈ sites xs ys past ∨
      [tailSlot (disp past) j,headSlot (disp past) i] ∈ sites xs ys past) :
    Link (disp past) (remaining (requests xs ys) past) i j := by
  have good (r : Request) (hr : r ∈ remaining (requests xs ys) past)
      (mi : i ∈ cuts r) : eligible (disp past) r = false := by
    cases he : eligible (disp past) r
    · rfl
    · have blocked := sel.prepared.fixed i
        (List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨hr,he⟩,mi⟩)
      rw [sel.unblocked i hi] at blocked
      contradiction
  rcases next with edge | edge
  · obtain ⟨r,m,a,b⟩ := live_request v u edge
    exact ⟨r,m,good r m (by simp [cuts,a,headSlot]),.inl ⟨a,b⟩⟩
  · obtain ⟨r,m,a,b⟩ := live_request v u edge
    exact ⟨r,m,good r m (by simp [cuts,b,headSlot]),.inr ⟨b,a⟩⟩

/-- A chain on the physical input cannot return to its starting cut.
The final visit after the last arrow is included in the length bound. -/
theorem chain_length (v : Valid xs) (u : Valid ys)
    (sel : Admissible xs ys disp h past bad blocks keep) (ord : Positioned (disp past))
    {i j m : Nat} (walk : Chain (disp past) (sites xs ys past) keep i j m) :
    m + 1 ≤ h ∧ (disp past).piece i = (disp past).piece j ∧
    (disp past).pos j + m ≤ (disp past).pos i + 1 := by
  suffices Walk (disp past) (remaining (requests xs ys) past)
        (fun x => decide (x ∉ keep)) i m ∧
      (disp past).piece i = (disp past).piece j ∧
      (disp past).pos j + m ≤ (disp past).pos i + 1 from ⟨sel.short _ _ this.1,this.2⟩
  induction walk with
  | one found => exact ⟨.single (by simp [found]),rfl,Nat.le_refl _⟩
  | step found next _ ih =>
    have link := continuation v u sel found next
    have less := decreases ord link
    exact ⟨.cons (by simp [found]) link ih.1,less.1.trans ih.2.1,by omega⟩

end BurntLimit.Incidences
