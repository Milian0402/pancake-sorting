import Physical

/-!
Physical reference paths for the changing target. We keep the original
signed items even inside a contracted block. Turning an entire path
changes the direction of all its surviving cuts. No labels are changed
when a red contact is installed.
-/

namespace BurntLimit.Orientation

open Phases Incidences

abbrev Paths := List (List Int)

variable {xs ys : List Int} {d : Display} {past : List Phase}
    {ds ts vs : Paths} {blue : List Cut} {a b c : Int} {i j : Nat}

def turn (e : Cut) : Cut := (-e.2,-e.1)

@[simp] theorem turn_twice (e : Cut) : turn (turn e) = e := by
  simp [turn]

def present (ds : Paths) (e : Cut) := e ∈ ds.flatMap bonds

/-- A signed value names the left end of its item in the current display
exactly when the value itself is displayed. -/
def front (ds : Paths) (a : Int) := decide (a ∈ ds.flatten)

private theorem separate (v : Valid xs) (m : a ∈ xs) : -a ∉ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [Valid,List.map_cons,List.nodup_cons,List.mem_cons,not_or] at v
    rcases List.mem_cons.mp m with e|hm
    · subst x
      intro n
      rcases List.mem_cons.mp n with e|n
      · omega
      · exact v.1.1 (List.mem_map.mpr ⟨_,n,Int.natAbs_neg _⟩)
    · intro n
      rcases List.mem_cons.mp n with e|n
      · subst x
        exact v.1.1 (List.mem_map.mpr ⟨_,hm,(Int.natAbs_neg _).symm⟩)
      · exact ih ⟨v.1.2,v.2.2⟩ hm n

private theorem letters (m : (a,b) ∈ directed xs) : a ∈ xs ∧ b ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      rcases List.mem_cons.mp m with e|m
      · simp at e
        simp [e]
      · exact ⟨.tail _ (ih m).1,.tail _ (ih m).2⟩

private theorem present_direct (m : present ds (a,b)) :
    (a,b) ∈ ds.flatMap directed ∨ (-b,-a) ∈ ds.flatMap directed := by
  obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp m
  rcases List.mem_append.mp e with l|r
  · exact .inl (List.mem_flatMap.mpr ⟨p,hp,l⟩)
  · exact .inr (List.mem_flatMap.mpr ⟨p,hp,by simpa only [flip_flip] using Fragments.rev_mem r⟩)

private theorem signs (v : Valid ds.flatten) (m : present ds (a,b)) :
    front ds a = front ds b ∧ front ds (-a) = !front ds a ∧ front ds (-b) = !front ds b := by
  have pair {x y : Int} (e : (x,y) ∈ ds.flatMap directed) :
      x ∈ ds.flatten ∧ y ∈ ds.flatten := by
    obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp e
    exact ⟨List.mem_flatten.mpr ⟨_,hp,(letters m).1⟩,List.mem_flatten.mpr ⟨_,hp,(letters m).2⟩⟩
  rcases present_direct m with l|r
  · obtain ⟨s,t⟩ := pair l
    simp [front,s,t,separate v s,separate v t]
  · obtain ⟨s,t⟩ := pair r
    have ns := separate v s
    have nt := separate v t
    rw [Int.neg_neg] at ns nt
    simp [front,s,t,ns,nt]

/-- Orient the live cut in the direction in which it is actually read. -/
def oriented (ds : Paths) (e : Cut) := if front ds e.1 then e else turn e

theorem read_cut (v : Valid ds.flatten) {e : Cut} (m : present ds e) :
    oriented ds e ∈ ds.flatMap directed := by
  obtain ⟨a,b⟩ := e
  rcases present_direct m with l|r
  · obtain ⟨p,hp,t⟩ := List.mem_flatMap.mp l
    have item := List.mem_flatten.mpr ⟨p,hp,(letters t).1⟩
    simpa [oriented,front,item] using l
  · obtain ⟨p,hp,t⟩ := List.mem_flatMap.mp r
    have no := separate v (List.mem_flatten.mpr ⟨p,hp,(letters t).2⟩)
    rw [Int.neg_neg] at no
    simpa [oriented,front,no,turn] using r

/-- Only indices outside the current paths receive a fallback position. -/
def rank (blue : List Cut) (ds : Paths) (i : Nat) :=
  if i ∈ ids blue then
    (ds.flatMap directed).idxOf? (oriented ds (atCut blue i))
  else none

def display (blue : List Cut) (ds : Paths) : Display where
  piece i := ds.findIdx (fun p => decide (atCut blue i ∈ bonds p))
  pos i := (rank blue ds i).getD ((ds.flatMap directed).length + i)
  reversed i := !front ds (atCut blue i).1

private theorem rank_hit (h : rank blue ds i = some j) :
    i ∈ ids blue ∧ (ds.flatMap directed)[j]? = some (oriented ds (atCut blue i)) := by
  unfold rank at h
  split at h
  · rename_i hi
    obtain ⟨lt,eq,_⟩ := List.idxOf?_eq_some_iff.mp h
    exact ⟨hi,List.getElem?_eq_some_iff.mpr ⟨lt,eq⟩⟩
  · contradiction

private theorem eq_id (nd : (blue.flatMap ports).Nodup) (hi : i ∈ ids blue)
    (hj : j ∈ ids blue) (eq : atCut blue i = atCut blue j ∨ atCut blue i = turn (atCut blue j)) :
    i = j := by
  rcases eq with e|e
  · exact congrArg Prod.fst (endpoint_inj nd (s := (i,true)) (t := (j,true))
      (mem_names.mpr hi) (mem_names.mpr hj) (by simp [endpoint,e]))
  · exact congrArg Prod.fst (endpoint_inj nd (s := (i,true)) (t := (j,false))
      (mem_names.mpr hi) (mem_names.mpr hj) (by simp [endpoint,e,turn]))

theorem ordered (nd : (blue.flatMap ports).Nodup) (ds : Paths) :
    Positioned (display blue ds) := by
  intro i j ne _ eq
  change (rank blue ds i).getD _ = (rank blue ds j).getD _ at eq
  cases a : rank blue ds i <;> cases b : rank blue ds j <;> simp only [a,b,Option.getD_some,Option.getD_none] at eq
  · exact ne (Nat.add_left_cancel eq)
  · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp (rank_hit b).2
    omega
  · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp (rank_hit a).2
    omega
  · rw [← eq] at b
    have e := Option.some.inj ((rank_hit a).2.symm.trans (rank_hit b).2)
    apply ne (eq_id nd (rank_hit a).1 (rank_hit b).1 _)
    unfold oriented at e
    split at e <;> split at e
    · exact .inl e
    · exact .inr e
    · exact .inr (by simpa using congrArg turn e)
    · exact .inl (by simpa using congrArg turn e)

/-- The two slots of a blue cut are read from the same signed path.
The slot on the right is the left end of its incident signed item. -/
theorem slot_sign (v : Valid ds.flatten) {s : Slot}
    (m : present ds (atCut blue s.1)) :
    onRight (display blue ds) s false = front ds (endpoint blue s) := by
  obtain ⟨i,r⟩ := s
  have h := signs (a := (atCut blue i).1) (b := (atCut blue i).2) v m
  cases r <;> simp [onRight,display,endpoint,h.1,h.2.1]

private def Along (ds : Paths) : Int → List Cut → Prop
  | _, [] => True
  | a, e::es => front ds a = front ds e.1 ∧ Along ds e.2 es

private theorem next (l : List Cut) (h : Along ds a l) {e f : Cut}
    (u : l[i]? = some e) (w : l[i+1]? = some f) :
    front ds e.2 = front ds f.1 := by
  induction l generalizing i a with
  | nil => simp at u
  | cons g l ih =>
    cases i with
    | zero =>
      have eq : g = e := Option.some.inj u
      subst g
      cases l with
      | nil => simp at w
      | cons q qs =>
        have eq : q = f := Option.some.inj w
        subst q
        exact h.2.1
    | succ i => exact ih h.2 u w

private theorem along (keep : Cut → Bool) (x : Int) (xs : List Int)
    (link : ∀ e ∈ directed (x::xs), keep e = false → front ds e.1 = front ds e.2) :
    Along ds x ((directed (x::xs)).filter keep) := by
  induction xs generalizing x with
  | nil => exact True.intro
  | cons y ys ih =>
    have t := ih y (fun e h => link e (.tail _ h))
    rw [directed,List.filter_cons]
    split
    · exact ⟨rfl,t⟩
    · rename_i h
      have l := link (x,y) (.head _) (Bool.eq_false_iff.mpr h)
      generalize ((directed (y::ys)).filter keep) = es at t ⊢
      cases es with
      | nil => exact True.intro
      | cons e es => exact ⟨l.trans t.1,t.2⟩

private theorem edge_mem {l : List Cut} (hi : i ∈ ids l) : atCut l i ∈ l := by
  have lt := List.mem_range.mp hi
  simp only [atCut,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
  exact List.getElem_mem lt

/-- All interiors of the contracted blocks are present on the reference
paths, as are the live blue cuts. -/
structure Covers (xs ys : List Int) (past : List Phase) (ds : Paths) : Prop where
  valid : Valid ds.flatten
  common : ∀ e ∈ directed xs, e ∈ bonds ys → present ds e
  added : ∀ e ∈ installed xs ys past, present ds e
  live : ∀ i ∈ retained xs ys past, present ds (atCut (residual ys xs) i)

theorem contracted (h : Covers xs ys past ds) {e f : Cut}
    (u : (active xs ys past)[i]? = some e)
    (w : (active xs ys past)[i+1]? = some f) :
    front ds e.2 = front ds f.1 := by
  simp only [active,residual,List.filter_filter] at u w
  cases xs with
  | nil => simp [directed] at u
  | cons x xs =>
    apply next _ (along _ x xs _) u w
    intro g hg bad
    by_cases c : g ∈ bonds ys
    · exact (signs h.valid (h.common _ hg c)).1
    have m : g ∈ installed (x::xs) ys past := by simpa [c] using bad
    exact (signs h.valid (h.added _ m)).1

/-- This holds even across an input piece boundary. -/
theorem coherent (h : Covers xs ys past ds)
    (orient : ∀ i ∈ retained xs ys past,
      d.reversed i = (display (residual ys xs) ds).reversed i)
    (ps : List Piece) : Dependencies.Coherent xs ys past d ps := by
  intro x a b _ s t
  unfold Dependencies.side at s t
  cases l : (active xs ys past)[x]? with
  | none => simp [l] at s
  | some e =>
    cases r : (active xs ys past)[x+1]? with
    | none => simp [r] at t
    | some f =>
      simp only [l,r,Option.bind_some,Bool.false_eq_true,if_true,if_false] at s t
      have role (z : Slot) (m : z.1 ∈ retained xs ys past) :
          onRight d z false = front ds (endpoint (residual ys xs) z) := by
        rw [← slot_sign (s := z) h.valid (h.live _ m)]
        simp only [onRight,orient _ m]
      obtain ⟨ma,ea⟩ := lookup_sound s
      obtain ⟨mb,eb⟩ := lookup_sound t
      rw [role a ma,role b mb,ea,eb,contracted h l r]
      let z := atCut (residual ys xs) b.1
      have m : present ds (z.1,z.2) := h.live _ mb
      have neg : front ds (-f.1) = !front ds f.1 := by
        change (if b.2 then z.2 else -z.1) = -f.1 at eb
        split at eb
        · have u := (signs h.valid m).2.2
          rw [eb,Int.neg_neg] at u
          rw [u]; simp
        · have u := (signs h.valid m).2.1
          simp only [Int.neg_inj] at eb
          rwa [eb] at u
      rw [neg]
      simp

/-- Each cut names its original blue label. Each join records its red
contact, in the chosen input orientation. The first piece can be moved
to any location by a permutation. A joining step can use either
orientation of the specified contact. -/
inductive Motion (blue : List Cut) : Paths → List Nat → List Cut → Paths → Prop where
  | shuffle {ds ts : Paths} (p : List.Perm ds ts) : Motion blue ds [] [] ts
  | reflect {ds : Paths} {p : List Int} : Motion blue (p::ds) [] [] (flip p::ds)
  | split {ds : Paths} {u w : List Int} {a b : Int} {i : Nat} (index : i ∈ ids blue)
      (cut : (a,b) = atCut blue i ∨ (a,b) = turn (atCut blue i)) :
      Motion blue ((u ++ a::b::w)::ds) [i] [] ((u ++ [a])::(b::w)::ds)
  | join {ds : Paths} {u w : List Int} {a b : Int} {e : Cut} (bond : e = (a,b) ∨ e = turn (a,b)) :
      Motion blue ((u ++ [a])::(b::w)::ds) [] [e] ((u ++ a::b::w)::ds)
  | seq {ds ts vs : Paths} {is js : List Nat} {es fs : List Cut} (p : Motion blue ds is es ts) (q : Motion blue ts js fs vs) :
      Motion blue ds (js ++ is) (fs ++ es) vs
  | record {ds ts : Paths} {is js : List Nat} {es fs : List Cut} (p : Motion blue ds is es ts)
      (perm : List.Perm is js) (assoc : List.Perm es fs) : Motion blue ds js fs ts

variable {is js : List Nat} {es fs : List Cut} {e : Cut}

theorem Motion.valid (m : Motion blue ds is es ts) (v : Valid ds.flatten) :
    Valid ts.flatten := by
  induction m with
  | shuffle p =>
    exact ⟨(p.flatten.map _).nodup v.1,fun h => v.2 (p.flatten.mem_iff.mpr h)⟩
  | reflect =>
    rw [List.flatten_cons] at v ⊢
    exact valid_flip v
  | split | join => simpa [List.append_assoc] using v
  | seq _ _ h g => exact g (h v)
  | record _ _ _ h => exact h v

private theorem present_iff :
    present ds e ↔ e ∈ ds.flatMap directed ∨ turn e ∈ ds.flatMap directed := by
  obtain ⟨x,y⟩ := e
  refine ⟨present_direct,?_⟩
  rintro (m|m)
  · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_append_left _ h⟩
  · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp m
    have r := Fragments.rev_mem (a := -y) (b := -x) h
    rw [Int.neg_neg,Int.neg_neg] at r
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_append_right _ r⟩

private theorem bridge (u w : List Int) (a b : Int) :
    directed (u ++ a::b::w) =
      directed (u ++ [a]) ++ (a,b)::directed (b::w) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    cases u with
    | nil => rfl
    | cons y ys =>
      simp only [List.cons_append,directed] at ih ⊢
      rw [ih]

private theorem broken (u w : List Int) (a b : Int) :
    present ((u ++ a::b::w)::ds) e ↔
      present ((u ++ [a])::(b::w)::ds) e ∨ e = (a,b) ∨ e = turn (a,b) := by
  have inv : turn e = (a,b) ↔ e = turn (a,b) :=
    ⟨fun h => by simpa using congrArg turn h,fun h => by simp [h]⟩
  simp only [present_iff,List.flatMap_cons,bridge,List.mem_append,List.mem_cons,inv]
  grind

/-- A blue split is safe for a bond if neither orientation names it. -/
def Protected (blue : List Cut) (is : List Nat) (e : Cut) :=
  ∀ i ∈ is, i ∈ ids blue → e ≠ atCut blue i ∧ e ≠ turn (atCut blue i)

/-- The only physical bonds that can disappear during a motion are
the ones explicitly named by a split. This also protects earlier joins. -/
theorem Motion.keeps (m : Motion blue ds is es ts) (safe : Protected blue is e)
    (existsBefore : present ds e ∨ e ∈ es) : present ts e := by
  induction m with
  | shuffle p =>
    exact (p.flatMap_right bonds).mem_iff.mp (existsBefore.resolve_right (by simp))
  | reflect =>
    simp [present,bonds,flip_flip] at existsBefore ⊢
    grind
  | @split ds u w x y i index cut =>
    have initial := existsBefore.resolve_right (by simp)
    rcases (broken u w x y).mp initial with h|h|h
    · exact h
    · have safe' := safe i (by simp) index
      grind
    · have safe' := safe i (by simp) index
      rcases cut with f|f <;> rw [f] at h
      · exact False.elim (safe'.2 h)
      · rw [turn_twice] at h
        exact False.elim (safe'.1 h)
  | join bond =>
    apply (broken _ _ _ _).mpr
    rcases existsBefore with m|m
    · exact .inl m
    · rw [List.mem_singleton] at m
      exact .inr (m.symm ▸ bond)
  | seq _ _ h g =>
    apply g (fun i a => safe i (List.mem_append_left _ a))
    rw [List.mem_append] at existsBefore
    rcases existsBefore with init|f|q
    · exact .inl (h (fun i a => safe i (List.mem_append_right _ a)) (.inl init))
    · exact .inr f
    · exact .inl (h (fun i a => safe i (List.mem_append_right _ a)) (.inr q))
  | record _ perm assoc h =>
    exact h (fun i a => safe i (perm.mem_iff.mp a))
      (existsBefore.imp_right assoc.mem_iff.mpr)

private theorem red_protected (h : e ∈ directed xs) (is : List Nat) :
    Protected (residual ys xs) is e := by
  intro i _ hi
  have m := List.mem_filter.mp (edge_mem hi)
  have no : atCut (residual ys xs) i ∉ bonds xs := by simpa using m.2
  have red : e ∈ bonds xs := List.mem_append_left _ h
  constructor
  · intro eq
    exact no (eq ▸ red)
  · intro eq
    have r : turn e ∈ bonds xs := Fragments.swap red
    rw [eq,turn_twice] at r
    exact no r

private theorem blue_protected (u : Valid ys) (x : List Int)
    (hi : i ∈ ids (residual ys x)) (unused : i ∉ is) :
    Protected (residual ys x) is (atCut (residual ys x) i) := by
  intro j hj valid
  have no : atCut (residual ys x) i = atCut (residual ys x) j ∨
      atCut (residual ys x) i = turn (atCut (residual ys x) j) → False :=
    fun m => unused ((eq_id (List.nodup_append.mp (unique_ports u x)).2.1 hi valid m).symm ▸ hj)
  exact ⟨fun h => no (.inl h),fun h => no (.inr h)⟩

/-- A physical execution starts with any splitting of exterior blue cuts
and then performs the actions of each phase. Motion permits reordering
the splits and joins inside a phase. -/
inductive Execution (xs ys : List Int) : List Phase → Paths → Prop where
  | start {ds : Paths} {is : List Nat} (ext : ∀ i ∈ is, i ∉ initial xs ys)
      (setup : Motion (residual ys xs) [ys] is [] ds) : Execution xs ys [] ds
  | step {ds ts : Paths} {past : List Phase} {p : Phase}
      (prev : Execution xs ys past ds)
      (phase : Motion (residual ys xs) ds p.used
        (p.pairs.map (contact (residual ys xs))) ts) : Execution xs ys (p::past) ts

theorem Execution.account (run : Execution xs ys past ds) :
    ∃ is, (∀ i ∈ retained xs ys past, i ∉ is) ∧
      Motion (residual ys xs) [ys] is (installed xs ys past) ds := by
  induction run with
  | start ext setup =>
    exact ⟨_,fun i h m => ext i m (List.mem_filter.mp h).1,setup⟩
  | @step ds ts past p _ phase ih =>
    obtain ⟨is,avoid,m⟩ := ih
    refine ⟨p.used ++ is,?_,?_⟩
    · intro i h
      simp only [retained,live,spent,List.flatMap_cons,List.mem_filter,
        decide_eq_true_eq,List.mem_append,not_or] at h
      have old : i ∈ retained xs ys past :=
        List.mem_filter.mpr ⟨h.1,decide_eq_true h.2.2⟩
      exact fun q => (List.mem_append.mp q).elim h.2.1 (avoid i old)
    · simpa only [installed,chosen,List.flatMap_cons,List.map_append] using m.seq phase

theorem Execution.covers (u : Valid ys) {disp : List Phase → Display} {N h : Nat}
    (t : Trace disp (requests xs ys) N h past) (run : Execution xs ys past ds) :
    Covers xs ys past ds := by
  obtain ⟨is,avoid,m⟩ := run.account
  refine ⟨m.valid (by simpa using u),?_,?_,?_⟩
  · intro e red shared
    exact m.keeps (red_protected red _) (.inl (by simpa [present] using shared))
  · intro e h
    have red := (List.mem_filter.mp ((installed_spec u t).2.1 h)).1
    exact m.keeps (red_protected red _) (.inr h)
  · intro i hi
    have k : i ∈ ids (residual ys xs) :=
      (List.mem_filter.mp (List.mem_filter.mp hi).1).1
    have cut : atCut (residual ys xs) i ∈ directed ys := (List.mem_filter.mp (edge_mem k)).1
    exact m.keeps (blue_protected u xs k (avoid i hi))
      (.inl (by simpa [present] using (show atCut (residual ys xs) i ∈ bonds ys from
        List.mem_append_left _ cut)))

theorem Execution.coherent (u : Valid ys) {disp : List Phase → Display} {N h : Nat}
    (t : Trace disp (requests xs ys) N h past) (run : Execution xs ys past ds)
    (ps : List Piece) :
    Dependencies.Coherent xs ys past (display (residual ys xs) ds) ps :=
  Orientation.coherent (run.covers u t) (fun _ _ => rfl) ps

theorem initial_coherent (u : Valid ys) (xs : List Int) (ps : List Piece) :
    Dependencies.Coherent xs ys [] (reference (outside xs) (residual ys xs)) ps := by
  have run : Execution xs ys [] [ys] := .start (by simp) (.shuffle (.refl _))
  have cov : Covers xs ys [] [ys] := run.covers u
    (disp := fun _ => reference (outside xs) (residual ys xs)) (N := 0) (h := 0) .nil
  apply coherent cov _ ps
  intro i hi
  have k : i ∈ ids (residual ys xs) :=
    (List.mem_filter.mp (List.mem_filter.mp hi).1).1
  have m : atCut (residual ys xs) i ∈ directed ys := (List.mem_filter.mp (edge_mem k)).1
  have f : (atCut (residual ys xs) i).1 ∈ ys := (letters m).1
  simp [reference,display,front,f]

private theorem adjacent (m : (a,b) ∈ directed xs) : ∃ u w, xs = u ++ a::b::w := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      rcases List.mem_cons.mp m with e|h
      · exact ⟨[],ys,by simp at e; simp [e]⟩
      · obtain ⟨u,w,f⟩ := ih h
        exact ⟨x::u,w,by rw [f]; rfl⟩

private theorem to_front {p : List Int} {r : Paths} (m : p ∈ r) :
    ∃ ys, r.Perm (p::ys) := by
  obtain ⟨l,w,rfl⟩ := List.mem_iff_append.mp m
  exact ⟨_,List.perm_middle⟩

/-- Expose a specified blue cut, whichever way its path is displayed. -/
theorem one_split (hi : i ∈ ids blue) (m : present ds (atCut blue i)) :
    ∃ ts, Motion blue ds [i] [] ts ∧ ds.flatten.Perm ts.flatten ∧
      ts.length = ds.length+1 ∧
      ∀ p ∈ ts, ∃ q ∈ ds, ∃ l r, q = l ++ p ++ r := by
  suffices ∀ f ∈ ds.flatMap directed, f = atCut blue i ∨ f = turn (atCut blue i) →
      ∃ ts, Motion blue ds [i] [] ts ∧ ds.flatten.Perm ts.flatten ∧
        ts.length = ds.length+1 ∧
        ∀ p ∈ ts, ∃ q ∈ ds, ∃ l r, q = l ++ p ++ r by
    rcases present_iff.mp m with h|h
    · exact this _ h (.inl rfl)
    · exact this _ h (.inr rfl)
  rintro ⟨x,y⟩ hit same
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨u,w,rfl⟩ := adjacent h
  obtain ⟨rs,perm⟩ := to_front hp
  refine ⟨(u ++ [x])::(y::w)::rs,?_,?_,?_,?_⟩
  · exact (Motion.shuffle perm).seq (.split hi same)
  · simpa using perm.flatten
  · have := perm.length_eq
    simp at this ⊢
    omega
  · intro p m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,hp,[],y::w,by simp⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,hp,u ++ [x],[],by simp⟩
    exact ⟨_,perm.mem_iff.mpr (.tail _ m),[],[],by simp⟩

/-- All the specified cuts can be split. The result is a partition into
literal subwords, before the free choices of turns, order and joins. -/
theorem split_many (u : Valid ys) (x : List Int)
    (nd : is.Nodup) (valid : is ⊆ ids (residual ys x))
    (seen : ∀ i ∈ is, present ds (atCut (residual ys x) i)) :
    ∃ ts, Motion (residual ys x) ds is [] ts ∧ ds.flatten.Perm ts.flatten ∧
      ts.length = ds.length + is.length ∧
      ∀ p ∈ ts, ∃ q ∈ ds, ∃ l r, q = l ++ p ++ r := by
  induction is with
  | nil => exact ⟨ds,.shuffle (.refl _),.refl _,rfl,
      fun p mp => ⟨p,mp,[],[],by simp⟩⟩
  | cons i is ih =>
    rw [List.nodup_cons] at nd
    obtain ⟨ms,cut,ord,cnt,sub⟩ := ih nd.2 (fun _ m => valid (.tail _ m))
      (fun j m => seen j (.tail _ m))
    have index := valid (List.mem_cons_self ..)
    have edge := cut.keeps (blue_protected u x index nd.1) (.inl (seen i (.head _)))
    obtain ⟨ts,step,ord',cnt',sub'⟩ := one_split index edge
    refine ⟨ts,cut.seq step,ord.trans ord',by simp [cnt,cnt',Nat.add_assoc],?_⟩
    intro p hp
    obtain ⟨q,hq,l,r,eq⟩ := sub' p hp
    obtain ⟨v,hv,a,b,e⟩ := sub q hq
    exact ⟨_,hv,a ++ l,r ++ b,by simp [e,eq]⟩

/-- The actual initial splitting, with its exact piece count. -/
theorem setup (u : Valid ys) (xs : List Int) :
    ∃ ds, Execution xs ys [] ds ∧ ds.length = initialSplits xs ys + 1 ∧
      initialSplits xs ys ≤ 2 := by
  let blue := residual ys xs
  let cuts := (ids blue).filter (splitAtEnd (outside xs) blue)
  have sub : cuts ⊆ ids blue := List.filter_sublist.subset
  have nd : cuts.Nodup := List.filter_sublist.nodup List.nodup_range
  have seen (i) (m : i ∈ cuts) : present [ys] (atCut blue i) := by
    have d : atCut blue i ∈ directed ys := (List.mem_filter.mp (edge_mem (sub m))).1
    simp [present,bonds,d]
  obtain ⟨ds,act,_,n,_⟩ := split_many u xs nd sub seen
  have ext : ∀ i ∈ cuts, i ∉ initial xs ys := by
    intro i hi h
    have e := (List.mem_filter.mp hi).2
    have f := (List.mem_filter.mp h).2
    rw [e] at f
    contradiction
  refine ⟨_,.start ext act,?_,two_splits xs (List.nodup_append.mp (unique_ports u xs)).2.1⟩
  rw [n,Nat.add_comm,initialSplits,splits,← List.countP_eq_length_filter]
  rfl

theorem Motion.count (m : Motion blue ds is es ts) :
    ts.length + es.length = ds.length + is.length := by
  induction m with
  | shuffle p => simp [p.length_eq]
  | reflect => rfl
  | split => rfl
  | join => rfl
  | seq _ _ h g => simp only [List.length_append]; omega
  | record _ a b h => rwa [← a.length_eq,← b.length_eq]

/-- Every selected phase can expose its two cuts per pair on the
current signed target, without disturbing another selected cut. -/
theorem Execution.open_phase (u : Valid ys) {disp : List Phase → Display}
    {N h : Nat} {p : Phase}
    (t : Trace disp (requests xs ys) N h past)
    (sel : Selected (disp past) (remaining (requests xs ys) past) p)
    (run : Execution xs ys past ds) :
    ∃ ts, Motion (residual ys xs) ds p.used [] ts ∧ ds.flatten.Perm ts.flatten ∧
      ts.length = ds.length + 2 * p.pairs.length ∧
      ∀ a ∈ ts, ∃ b ∈ ds, ∃ l r, b = l ++ a ++ r := by
  have sub : p.used ⊆ retained xs ys past := by
    intro i hi
    obtain ⟨e,he,m⟩ := List.mem_flatMap.mp hi
    obtain ⟨orig,ok⟩ := List.mem_filter.mp (sel.sub.mem he)
    have fresh := of_decide_eq_true ok
    have valid := on_live xs ys e orig
    rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_filter.mpr ⟨valid.1,decide_eq_true fresh.1⟩
    rw [List.mem_singleton.mp m]
    exact List.mem_filter.mpr ⟨valid.2,decide_eq_true fresh.2⟩
  have incl : p.used ⊆ ids (residual ys xs) :=
    fun _ m => (List.mem_filter.mp (List.mem_filter.mp (sub m)).1).1
  rw [← p.used_length]
  exact split_many u xs sel.disjoint incl (fun _ m => (run.covers u t).live _ (sub m))

/-- The reference read from a family of target paths, starting with the
fixed exterior-split coordinates of the initial target. -/
def history (xs ys : List Int) (paths : List Phase → Paths) :=
  evolve xs ys (fun past => display (residual ys xs) (paths past))

theorem history_order (u : Valid ys) (xs : List Int) (paths : List Phase → Paths) :
    ∀ past, Positioned (history xs ys paths past) :=
  evolve_order xs ys (fun _ _ => ordered (List.nodup_append.mp (unique_ports u xs)).2.1 _)

theorem history_coherent (u : Valid ys) {paths : List Phase → Paths} {N h : Nat}
    (t : Trace (history xs ys paths) (requests xs ys) N h past)
    (moves : past ≠ [] → Execution xs ys past (paths past))
    (ps : List Piece) :
    Dependencies.Coherent xs ys past (history xs ys paths past) ps := by
  cases past with
  | nil => exact initial_coherent u xs ps
  | cons p past => exact (moves (by simp)).coherent u t ps

/-- All component estimates are available for the same pool. Only
reachable nonempty histories require a physical execution witness. -/
theorem prepare (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (paths : List Phase → Paths) {h : Nat} (hp : 0 < h)
    (moves : ∀ past, Trace (history xs ys paths) (requests xs ys) (size xs ys) h past →
      past ≠ [] → Execution xs ys past (paths past)) :
    ∃ past bad ps p, Physical.Prepared xs ys (history xs ys paths) h past bad ps p ∧
      Dependencies.Coherent xs ys past (history xs ys paths past) ps ∧
      ∀ copies i, i ∈ p.trials copies → ∀ j, ∃ vs : List Nat,
        vs.length ≤ (h+2)^(h*h+h*h) * h ∧
        ∀ k, Trimming.Connected (p.graph (p.kept copies i)) j k → k ∈ vs := by
  obtain ⟨past,bad,ps,p,ok⟩ := Physical.prepare v u ne labels hp (history_order u xs paths)
  have c := history_coherent u ok.trace (moves _ ok.trace) ps
  exact ⟨_,_,_,_,ok,c,ok.components c⟩

end BurntLimit.Orientation
