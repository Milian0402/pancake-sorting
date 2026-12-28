import Incidences

/-!
Dependencies indexed by the terminal red position of each row. This
index belongs to the physical vertex set even when a row has only one
visit. Removing selected arrows can split rows. Following a new terminal
in the old selection recovers the old row index.
-/

namespace BurntLimit.Dependencies

open Phases Incidences Trimming
open scoped Classical

structure Board where
  d : Display
  vs : List Site

variable {b : Board} {keep small : List Nat} {h i j x y z w n m : Nat}

def At (b : Board) (x : Nat) (s : Slot) :=
  ∃ site, b.vs[x]? = some site ∧ s ∈ site

/-- An arrow goes from the red cut carrying its blue tail to the red
cut carrying its blue head. -/
def Edge (b : Board) (keep : List Nat) (x i y : Nat) :=
  i ∈ keep ∧ At b x (tailSlot b.d i) ∧ At b y (headSlot b.d i)

def Next (b : Board) (keep : List Nat) (x y : Nat) :=
  ∃ i, Edge b keep x i y

structure Sound (b : Board) (keep : List Nat) (h : Nat) : Prop where
  nd : b.vs.flatten.Nodup
  pair : ∀ site ∈ b.vs, site.length ≤ 2
  normal : ∀ site ∈ b.vs, ∀ s ∈ site, s.1 ∈ keep → Incidences.normal b.d site
  bounded : ∀ i j m, Chain b.d b.vs keep i j m → m + 1 ≤ h

theorem sound_input {xs ys : List Int} {disp : List Phase → Display}
    {past : List Phase} {bad : Nat → Bool} {blocks : List Piece}
    (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad blocks keep)
    (ord : Positioned (disp past)) :
    Sound ⟨disp past, sites xs ys past⟩ keep h := by
  constructor
  · have all := live_slots v u labels ok.trace
    rw [← sites_order] at all
    apply all.symm.nodup
    have nd := retained_nodup xs ys past
    clear all
    generalize retained xs ys past = is at nd ⊢
    induction is with
    | nil => exact .nil
    | cons i is ih =>
      rw [List.nodup_cons] at nd
      change ((i,false) :: (i,true) :: names is).Nodup
      simp [mem_names,nd.1,ih nd.2]
  · intro site ms
    have len := slots_per_site (xs := xs) (ys := ys) (past := past)
      (List.mem_map_of_mem (f := List.map Prod.fst) ms)
    simpa using len
  · intro site ms s hs kept
    rcases site_dichotomy v u ord ok.prepared ms with real | lost
    · exact real
    · have h₀ := lost.2 s hs
      rw [ok.unblocked _ kept] at h₀
      contradiction
  · intro i j m walk
    exact (chain_length v u ok ord walk).1

theorem Sound.sub (ok : Sound b keep h) (le : small ⊆ keep) : Sound b small h := by
  refine ⟨ok.nd,ok.pair,fun site ms s hs hi => ok.normal site ms s hs (le hi),?_⟩
  intro i j m walk
  apply ok.bounded i j m
  induction walk with
  | one found => exact .one (le found)
  | step found adj _ ih => exact .step (le found) adj ih

private theorem slot_once {vs : List Site} {s : Slot}
    (nd : vs.flatten.Nodup) {p q : Site} (a : vs[x]? = some p) (b : vs[y]? = some q)
    (mp : s ∈ p) (mq : s ∈ q) : x = y := by
  induction vs generalizing x y with
  | nil => simp at a
  | cons r rs ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    cases x <;> cases y
    · rfl
    · simp at a
      subst p
      exact False.elim (nd.2.2 _ mp _ (List.mem_flatten.mpr
        ⟨q,List.mem_of_getElem? (by simpa using b),mq⟩) rfl)
    · simp at b
      subst q
      exact False.elim (nd.2.2 _ mq _ (List.mem_flatten.mpr
        ⟨p,List.mem_of_getElem? (by simpa using a),mp⟩) rfl)
    · exact congrArg Nat.succ (ih nd.2.1 a b)

private theorem unique_site {s : Slot} (ok : Sound b keep h)
    (a : At b x s) (c : At b y s) : x = y := by
  obtain ⟨p,hp,mp⟩ := a
  obtain ⟨q,hq,mq⟩ := c
  exact slot_once ok.nd hp hq mp mq

private theorem two {p : Site} {s t : Slot} (few : p.length ≤ 2)
    (ms : s ∈ p) (mt : t ∈ p) (ne : s ≠ t) : p = [s,t] ∨ p = [t,s] := by
  match p with
  | [] => contradiction
  | [x] => simp_all
  | [x,y] =>
    simp at ms mt
    grind
  | _::_::_::_ => simp at few

private theorem diff (d : Display) (i j : Nat) : headSlot d i ≠ tailSlot d j := by
  simp [headSlot,tailSlot]
  intro eq
  subst j
  simp

private theorem same_role (ok : Sound b keep h) {s t : Slot}
    (a : At b x s) (c : At b x t) (m : s.1 ∈ keep)
    (eq : onRight b.d s false = onRight b.d t false) : s = t := by
  obtain ⟨p,hp,mp⟩ := a
  obtain ⟨q,hq,mq⟩ := c
  have pq := Option.some.inj (hp.symm.trans hq)
  subst q
  have mem := List.mem_of_getElem? hp
  have opposites {a b' : Slot} (h : joint b.d a b') :
      onRight b.d a false ≠ onRight b.d b' false := by
    conv => lhs; rw [h.1]
    conv => rhs; rw [h.2.1]
    simp [headSlot,tailSlot,onRight]
  by_cases ne : s = t
  · exact ne
  have normal := ok.normal p mem s mp m
  rcases two (ok.pair p mem) mp mq ne with e | e
  · rcases normal _ _ e with l | r
    · exact False.elim (opposites l eq)
    · exact False.elim (opposites r eq.symm)
  · rcases normal _ _ e with l | r
    · exact False.elim (opposites l eq.symm)
    · exact False.elim (opposites r eq)

theorem forward (ok : Sound b keep h) (a : Edge b keep x i y)
    (c : Edge b keep x j z) : i = j ∧ y = z := by
  have eq := same_role ok a.2.1 c.2.1 a.1 (by simp [onRight,tailSlot])
  have ij : i = j := congrArg Prod.fst eq
  subst j
  exact ⟨rfl,unique_site ok a.2.2 c.2.2⟩

theorem backward (ok : Sound b keep h) (a : Edge b keep x i z)
    (c : Edge b keep y j z) : i = j ∧ x = y := by
  have eq := same_role ok a.2.2 c.2.2 a.1 (by simp [onRight,headSlot])
  have ij : i = j := congrArg Prod.fst eq
  subst j
  exact ⟨rfl,unique_site ok a.2.1 c.2.1⟩

inductive Route (b : Board) (keep : List Nat) : Nat → Nat → Nat → Prop
  | done {x : Nat} : Route b keep x x 0
  | step {x i y z m : Nat} (edge : Edge b keep x i y) (rest : Route b keep y z m) :
      Route b keep x z (m+1)

private theorem Route.chain (ok : Sound b keep h)
    (p : Route b keep y z m) (a : Edge b keep x i y) :
    ∃ j, Chain b.d b.vs keep i j (m+1) := by
  induction p generalizing x i with
  | done => exact ⟨_,.one a.1⟩
  | @step y j w z n e _ ih =>
    obtain ⟨k,c⟩ := ih e
    obtain ⟨r,hr,mr⟩ := a.2.2
    obtain ⟨q,hq,mq⟩ := e.2.1
    have rq := Option.some.inj (hr.symm.trans hq)
    subst q
    have mem := List.mem_of_getElem? hr
    refine ⟨k,.step a.1 ?_ c⟩
    rcases two (ok.pair _ mem) mr mq (diff _ _ _) with rfl | rfl
    · exact .inl mem
    · exact .inr mem

theorem Route.short (hp : 0 < h) (ok : Sound b keep h)
    (p : Route b keep x z m) : m < h := by
  cases p with
  | done => exact hp
  | step e p =>
    obtain ⟨_,c⟩ := p.chain ok e
    exact ok.bounded _ _ _ c

def Terminal (b : Board) (keep : List Nat) (x : Nat) := ¬ ∃ y, Next b keep x y

private theorem Route.append_one (p : Route b keep x y m)
    (e : Edge b keep y i z) : Route b keep x z (m+1) := by
  induction p with
  | done => exact .step e .done
  | step a _ ih => exact .step a (ih e)

private theorem Route.reverse_unique (ok : Sound b keep h)
    (p : Route b keep x z m) (q : Route b keep y z m) : x = y := by
  induction p generalizing y with
  | done => cases q; rfl
  | step e _ ih =>
    cases q with
    | step e' q =>
      have eq := ih q
      subst_vars
      exact (backward ok e e').2

private theorem Route.unique (ok : Sound b keep h) (p : Route b keep x y m)
    (t : Terminal b keep y) (q : Route b keep x z n) (u : Terminal b keep z) : y = z := by
  induction p generalizing n with
  | done =>
    cases q with
    | done => rfl
    | step e _ => exact False.elim (t ⟨_,_,e⟩)
  | step a _ ih =>
    cases q with
    | done => exact False.elim (u ⟨_,_,a⟩)
    | step e q =>
      have eq := (forward ok a e).2
      subst_vars
      exact ih t q

def Stops (b : Board) (keep : List Nat) (x y : Nat) :=
  Terminal b keep y ∧ ∃ m, Route b keep x y m

noncomputable def last (b : Board) (keep : List Nat) (x : Nat) :=
  if e : ∃ y, Stops b keep x y then e.choose else x

private theorem stop_exists (hp : 0 < h) (ok : Sound b keep h)
    (fuel : Nat) (route : Route b keep x y m) (room : h ≤ fuel + m) :
    ∃ z, Stops b keep x z := by
  induction fuel generalizing y m with
  | zero =>
    have := route.short hp ok
    omega
  | succ k ih =>
    by_cases t : Terminal b keep y
    · exact ⟨y,t,_,route⟩
    obtain ⟨z,i,e⟩ := Classical.byContradiction (show (¬ ∃ z, Next b keep y z) → False from t)
    exact ih (route.append_one e) (by omega)

theorem stops (hp : 0 < h) (ok : Sound b keep h) (x : Nat) :
    Stops b keep x (last b keep x) := by
  have e := stop_exists hp ok h (Route.done (x := x)) (by simp)
  rw [last,dif_pos e]
  exact e.choose_spec

theorem last_eq (hp : 0 < h) (ok : Sound b keep h)
    (t : Terminal b keep x) : last b keep x = x := by
  obtain ⟨u,n,p⟩ := stops hp ok x
  exact p.unique ok u .done t

theorem last_sub (hp : 0 < h) (ok : Sound b keep h) (le : small ⊆ keep)
    (x : Nat) : last b keep (last b small x) = last b keep x := by
  obtain ⟨_,m,p⟩ := stops hp (ok.sub le) x
  have project {y z n} (q : Route b small y z n) : last b keep z = last b keep y := by
    induction q with
    | done => rfl
    | @step i a j _ _ e _ ih =>
      rw [ih]
      obtain ⟨t,_,p⟩ := stops hp ok j
      obtain ⟨u,_,r⟩ := stops hp ok i
      exact Route.unique ok (.step (i := a) ⟨le e.1,e.2⟩ p) t r u
  exact project p

noncomputable def depth (b : Board) (keep : List Nat) (z m : Nat) :=
  if e : ∃ x, Route b keep x z m then e.choose else z

/-- Each depth contributes at most one possible surviving terminal of a
fragment. Duplicates at unused depths do not affect the covering bound. -/
noncomputable def fiber (b : Board) (keep : List Nat) (h z : Nat) :=
  (List.range h).map (depth b keep z)

theorem in_fiber (hp : 0 < h) (ok : Sound b keep h) (x : Nat) :
    x ∈ fiber b keep h (last b keep x) := by
  obtain ⟨_,m,p⟩ := stops hp ok x
  have e : ∃ y, Route b keep y (last b keep x) m := ⟨_,p⟩
  apply List.mem_map.mpr
  exact ⟨m,List.mem_range.mpr (p.short hp ok),by
    rw [depth,dif_pos e]
    exact Route.reverse_unique ok e.choose_spec p⟩

def Fit : List Piece → Nat → Nat → Prop
  | [], _, _ => False
  | p :: ps, x, n => if x < p.length then x+n ≤ p.length else Fit ps (x-p.length) n

variable {ps : List Piece}

theorem three (l : Fit ps x 2) (r : Fit ps (x+1) 2) : Fit ps x 3 := by
  induction ps generalizing x with
  | nil => contradiction
  | cons p ps ih =>
    rw [Fit] at l r ⊢
    split at l
    · rw [if_pos (by omega)] at r ⊢
      omega
    · rw [if_neg (by omega)] at r ⊢
      exact ih l (by rw [show x - p.length + 1 = x + 1 - p.length by omega];exact r)

private theorem extract {seg : List Site} (fit : Fit ps x seg.length)
    (part : seg <+: ps.flatten.drop x) :
    ∃ p ∈ ps, ∃ l r, p = l ++ seg ++ r := by
  induction ps generalizing x with
  | nil => contradiction
  | cons p ps ih =>
    rw [Fit] at fit
    rw [List.flatten_cons] at part
    split at fit
    · rw [List.drop_append_of_le_length (by omega),List.prefix_iff_eq_take,
        List.take_append_of_le_length (by rw [List.length_drop]; omega)] at part
      refine ⟨p,.head _,p.take x,(p.drop x).drop seg.length,?_⟩
      conv => rhs; rw [List.append_assoc]; arg 2; lhs; rw [part]
      rw [List.take_append_drop,List.take_append_drop]
    · rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append] at part
      obtain ⟨q,m,w⟩ := ih fit part
      exact ⟨q,.tail _ m,w⟩

private theorem dropped {xs : List Site} {p : Site} (eq : xs[x]? = some p) :
    xs.drop x = p :: xs.drop (x+1) := by
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp eq
  rw [List.drop_eq_getElem_cons lt,e]

def Has (b : Board) (x : Nat) := ∃ i, At b x (tailSlot b.d i)
def Head (b : Board) (x : Nat) := ∃ i, At b x (headSlot b.d i)
def Late (b : Board) (x : Nat) := ¬Has b x ∨ Head b x

theorem tail_inj {s : Slot} {d : Display} (t : tail d s = some i) :
    s = tailSlot d i := by
  obtain ⟨u,b⟩ := s
  cases b <;> cases h : d.reversed u <;> simp [tail,onRight,h] at t <;>
    subst i <;> simp [tailSlot,h]

theorem single (ok : Sound b keep h) (m : i ∈ keep) {p : Site}
    (loc : b.vs[x]? = some p) (e : tailSlot b.d i ∈ p) :
    p.filterMap (tail b.d) = [i] := by
  have t : tail b.d (tailSlot b.d i) = some i := by simp [tail,tailSlot,onRight]
  have only (s : Slot) (hs : s ∈ p) (ne : s ≠ tailSlot b.d i) : tail b.d s = none := by
    cases eq : tail b.d s with
    | none => rfl
    | some j =>
      have q := tail_inj eq
      subst s
      exact False.elim (ne (same_role ok (x := x) (s := tailSlot b.d i)
        (t := tailSlot b.d j) ⟨_,loc,e⟩ ⟨_,loc,hs⟩ m (by simp [onRight,tailSlot])).symm)
  have size := ok.pair _ (List.mem_of_getElem? loc)
  have nd : p.Nodup := by
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp (List.mem_of_getElem? loc)
    have z := ok.nd
    rw [eq,List.flatten_append,List.flatten_cons] at z
    exact (List.nodup_append.mp (List.nodup_append.mp z).2.1).1
  match p with
  | [] => contradiction
  | [s] =>
    rw [List.mem_singleton.mp e] at t
    simp [t]
  | [s,w] =>
    simp at nd e
    rcases e with eq | eq
    · subst s
      rw [List.filterMap_cons,t,List.filterMap_cons,only w (.tail _ (.head _)) (Ne.symm nd)]
      rfl
    · subst w
      rw [List.filterMap_cons,only s (.head _) nd,List.filterMap_cons,t]
      rfl
  | _::_::_::_ => simp at size

def Separated (b : Board) (ps : List Piece) (keep : List Nat) :=
  b.vs = ps.flatten ∧
  ∀ i j u w, u ++ i::j::w ∈ pieces b.d ps → i ∈ keep → j ∈ keep → False

theorem spaced {a c : Site} (sep : Separated b ps keep)
    (l : i ∈ keep) (r : j ∈ keep)
    (ta : a.filterMap (tail b.d) = [i]) (tc : c.filterMap (tail b.d) = [j])
    (mid : Piece) (none : mid.flatten.filterMap (tail b.d) = [])
    (fit : Fit ps x (a::mid ++ [c]).length) (part : (a::mid ++ [c]) <+: b.vs.drop x) :
    False := by
  rw [sep.1] at part
  obtain ⟨p,hp,u,w,rfl⟩ := extract fit part
  refine sep.2 i j (u.flatten.filterMap (tail b.d)) (w.flatten.filterMap (tail b.d))
    (List.mem_map.mpr ⟨_,hp,?_⟩) l r
  simp [List.filterMap_append,ta,tc,none]

theorem adjacent (ok : Sound b keep h) (sep : Separated b ps keep)
    (l : i ∈ keep) (r : j ∈ keep)
    (a : At b x (tailSlot b.d i)) (c : At b (x+1) (tailSlot b.d j))
    (fit : Fit ps x 2) : False := by
  obtain ⟨p,f,m⟩ := a
  obtain ⟨q,g,n⟩ := c
  apply spaced sep l r (single ok l f m) (single ok r g n) [] rfl (x := x) fit
  rw [dropped f,dropped g]
  exact ⟨_,rfl⟩

theorem gap (ok : Sound b keep h) (sep : Separated b ps keep)
    (l : i ∈ keep) (r : j ∈ keep)
    (a : At b x (tailSlot b.d i)) (c : At b (x+2) (tailSlot b.d j))
    (fit : Fit ps x 3) (empty : ¬ Has b (x+1)) : False := by
  obtain ⟨p,f,m⟩ := a
  obtain ⟨q,g,n⟩ := c
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp g
  have lt' : x+1 < b.vs.length := by omega
  have eq := List.getElem?_eq_getElem lt'
  have no : [b.vs[x+1]].flatten.filterMap (tail b.d) = [] := by
    rw [List.flatten_singleton,List.filterMap_eq_nil_iff]
    intro s hs
    cases t : tail b.d s with
    | none => rfl
    | some k =>
      rw [tail_inj t] at hs
      exact False.elim (empty ⟨k,_,eq,hs⟩)
  apply spaced sep l r (single ok l f m) (single ok r g n) _ no (x := x) fit
  rw [dropped f,dropped eq,dropped g]
  exact ⟨_,rfl⟩

/-- The arrow at x points across an unbroken red interval towards y. -/
def Faces (ps : List Piece) (right : Nat → Bool) (x y : Nat) :=
  (right x = true ∧ y = x+1 ∧ Fit ps x 2) ∨
  (right x = false ∧ x = y+1 ∧ Fit ps y 2)

def neighbor (right : Nat → Bool) (x : Nat) := if right x then x+1 else x-1

/-- Local direction condition at a cut carrying both a head and a tail. -/
def Aligned (b : Board) (ps : List Piece) (right : Nat → Bool) :=
  ∀ x y, Faces ps right x y → Has b x → Has b y → Head b y → right x = right y

variable {right : Nat → Bool}

structure Blocks (b : Board) (ps : List Piece) (right : Nat → Bool)
    (keep : List Nat) (y x i : Nat) : Prop where
  inside : y < b.vs.length
  face : Faces ps right x y
  late : Late b y
  picked : i ∈ keep
  loc : At b x (tailSlot b.d i)

theorem Blocks.terminal (ok : Sound b keep h) (sep : Separated b ps keep)
    (p : Blocks b ps right keep y x i) : Terminal b keep y := by
  rintro ⟨z,j,m,a,_⟩
  rcases p.face with ⟨_,e,f⟩ | ⟨_,e,f⟩
  · rw [e] at a
    exact adjacent ok sep p.picked m p.loc a f
  · exact adjacent ok sep m p.picked a (e ▸ p.loc) f

private theorem clash (ok : Sound b keep h) (sep : Separated b ps keep)
    (dir : Aligned b ps right) (p : Blocks b ps right keep y x i)
    (q : Blocks b ps right keep y z j)
    (l : right x = true ∧ y = x+1 ∧ Fit ps x 2)
    (r : right z = false ∧ z = y+1 ∧ Fit ps y 2) : False := by
  by_cases has : Has b y
  · have head := p.late.resolve_left (fun no => no has)
    have a := dir x y p.face ⟨i,p.loc⟩ has head
    have c := dir z y q.face ⟨j,q.loc⟩ has head
    rw [l.1] at a
    rw [r.1,← a] at c
    contradiction
  · obtain ⟨_,rfl,u⟩ := l
    obtain ⟨_,rfl,v⟩ := r
    exact gap ok sep p.picked q.picked p.loc q.loc (three u v) has

/-- Two candidate senders at one terminal cut coincide. This covers
the empty, single-head and head-plus-tail cases. -/
theorem functional (ok : Sound b keep h) (sep : Separated b ps keep)
    (dir : Aligned b ps right) (p : Blocks b ps right keep y x i)
    (q : Blocks b ps right keep y z j) : x = z ∧ i = j := by
  have eq : x = z := by
    rcases p.face with a | a <;> rcases q.face with c | c
    · exact Nat.succ.inj (a.2.1.symm.trans c.2.1)
    · exact False.elim (clash ok sep dir p q a c)
    · exact False.elim (clash ok sep dir q p c a)
    · exact a.2.1.trans c.2.1.symm
  subst z
  exact ⟨rfl,congrArg Prod.fst (same_role ok p.loc q.loc p.picked
    (by simp [onRight,tailSlot]))⟩

def Gives (b : Board) (ps : List Piece) (right : Nat → Bool)
    (keep : List Nat) (y : Nat) (a : Arc) :=
  ∃ x, Blocks b ps right keep y x a.sender ∧ a.dst = last b keep x

noncomputable def graph (b : Board) (ps : List Piece) (right : Nat → Bool)
    (keep : List Nat) : Graph := fun y =>
  if e : ∃ a, Gives b ps right keep y a then some e.choose else none

variable {a : Arc}

theorem edge (m : graph b ps right keep y = some a) :
    Gives b ps right keep y a := by
  unfold graph at m
  split at m
  · rename_i e
    exact Option.some.inj m ▸ e.choose_spec
  · contradiction

theorem complete (ok : Sound b keep h) (sep : Separated b ps keep)
    (dir : Aligned b ps right) (p : Blocks b ps right keep y x i) :
    ∃ a, graph b ps right keep y = some a ∧ a.dst = last b keep x ∧ a.sender = i := by
  have e : ∃ a, Gives b ps right keep y a := ⟨⟨last b keep x,i⟩,x,p,rfl⟩
  rw [graph,dif_pos e]
  obtain ⟨z,q,f⟩ := e.choose_spec
  obtain ⟨rfl,s⟩ := functional ok sep dir p q
  exact ⟨_,rfl,f,s.symm⟩

variable {N : Nat}

theorem inside (size : b.vs.length ≤ N)
    (m : graph b ps right keep y = some a) : y ∈ List.range N := by
  obtain ⟨_,p,_⟩ := edge m
  exact List.mem_range.mpr (Nat.lt_of_lt_of_le p.inside size)

/-- A sender can be blocked on just one side. Hence one candidate
predecessor per depth suffices, even if a row visits h cuts. -/
theorem preds (hp : 0 < h) (ok : Sound b keep h)
    (m : graph b ps right keep y = some a) :
    y ∈ (fiber b keep h a.dst).map (neighbor right) := by
  obtain ⟨x,p,e⟩ := edge m
  rw [e]
  refine List.mem_map.mpr ⟨x,in_fiber hp ok x,?_⟩
  rcases p.face with ⟨r,z,_⟩ | ⟨r,z,_⟩
  · simp [neighbor,r,z]
  · simp [neighbor,z] at r ⊢
    simp [r]

/-- Every new arc projects to the old arc with the identical sender.
A row may break into several new rows. No stability of row indices
is assumed. -/
theorem refines (hp : 0 < h) (ok : Sound b keep h) (sep : Separated b ps keep)
    (dir : Aligned b ps right) (size : b.vs.length ≤ N) (le : small ⊆ keep) :
    Refines (List.range N) small (graph b ps right keep)
      (graph b ps right small) (last b keep) := by
  intro y a m
  obtain ⟨x,p,eq⟩ := edge m
  have old : Blocks b ps right keep y x a.sender :=
    ⟨p.inside,p.face,p.late,le p.picked,p.loc⟩
  rw [last_eq hp ok (old.terminal ok sep),eq,last_sub hp ok le]
  obtain ⟨v,hv,d,s⟩ := complete ok sep dir old
  exact ⟨inside size hv,v,hv,d,by rw [s]; exact p.picked⟩

theorem components (hp : 0 < h) (ok : Sound b keep h) (sep : Separated b ps keep)
    (dir : Aligned b ps right) (size : b.vs.length ≤ N)
    (nd : keep.Nodup) (mark : Mark) (i : Nat) :
    let g := graph b ps right keep
    let small := prune h (List.range N) g mark (List.range N) keep
    ∃ vs : List Nat, vs.length ≤ (h+2)^(h*h+h*h) * h ∧
      ∀ j, Connected (graph b ps right small) i j → j ∈ vs := by
  intro g small
  have le : small ⊆ keep := (prune_sublist _ _ _ _ _ _).subset
  obtain ⟨vs,n,hv⟩ := Trimming.fragment_bound (g := g) (ids := List.range N) (c := mark) hp
    (fun _ _ => inside size) (fun y => (fiber b keep h y).map (neighbor right))
    (by intro; simp [fiber]) (fun _ _ => preds hp ok) nd (refines hp ok sep dir size le)
    (fiber b keep h) (by intro; simp [fiber]) i
  exact ⟨vs,n,fun j connected => hv j (in_fiber hp ok j) connected⟩

variable {xs ys : List Int} {d : Display} {past : List Phase}
    {disp : List Phase → Display} {bad : Nat → Bool}

def input (xs ys : List Int) (past : List Phase) (d : Display) : Board :=
  ⟨d,sites xs ys past⟩

/-- Look up a live reference slot at the left or right physical port. -/
def side (xs ys : List Int) (past : List Phase) (x : Nat) (r : Bool) : Option Slot :=
  (active xs ys past)[x]?.bind (fun e =>
    lookup (residual ys xs) (retained xs ys past) (if r then e.2 else -e.1))

def direction (xs ys : List Int) (past : List Phase) (d : Display) (x : Nat) :=
  match side xs ys past x true with
  | none => false
  | some s => onRight d s false

/-- The remaining reference-path condition. The two live ends of one
physical block, whenever both are present, have opposite orientations
on the displayed reference path. -/
def Coherent (xs ys : List Int) (past : List Phase) (d : Display) (ps : List Piece) :=
  ∀ x a c, Fit ps x 2 → side xs ys past x true = some a →
    side xs ys past (x+1) false = some c → onRight d a false ≠ onRight d c false

theorem side_of_slot {s : Slot} (a : At (input xs ys past d) x s) :
    side xs ys past x true = some s ∨ side xs ys past x false = some s := by
  obtain ⟨site,e,m⟩ := a
  change (sites xs ys past)[x]? = some site at e
  rw [sites,List.getElem?_map] at e
  obtain ⟨cut,z,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨p,hp,f⟩ := List.mem_filterMap.mp m
  simp [ports] at hp
  rcases hp with rfl|rfl <;> simp [side,z,f]

private theorem left_slot (a : Has (input xs ys past d) x)
    (l : direction xs ys past d x = false) :
    ∃ c, side xs ys past x false = some c ∧ onRight d c false = true := by
  obtain ⟨i,p⟩ := a
  have t : onRight d (tailSlot (input xs ys past d).d i) false = true := by
    simp [input,tailSlot,onRight]
  rcases side_of_slot p with r | r
  · simp [direction,r,t] at l
  exact ⟨_,r,t⟩

private theorem right_slot (r : direction xs ys past d x = true) :
    ∃ a, side xs ys past x true = some a ∧ onRight d a false = true := by
  unfold direction at r
  split at r
  · contradiction
  · rename_i s eq
    exact ⟨s,eq,r⟩

theorem aligned (c : Coherent xs ys past d ps) :
    Aligned (input xs ys past d) ps (direction xs ys past d) := by
  intro x y f hx hy _
  rcases f with ⟨a,rfl,t⟩ | ⟨a,rfl,t⟩
  · rw [a]
    cases z : direction xs ys past d (x+1)
    · obtain ⟨s,hs,p⟩ := right_slot a
      obtain ⟨u,hu,q⟩ := left_slot hy z
      exact False.elim (c _ _ _ t hs hu (p.trans q.symm))
    · rfl
  · rw [a]
    cases z : direction xs ys past d y
    · rfl
    · obtain ⟨s,hs,p⟩ := right_slot z
      obtain ⟨u,hu,q⟩ := left_slot hx a
      exact False.elim (c _ _ _ t hs hu (p.trans q.symm))

noncomputable def physical (xs ys : List Int) (past : List Phase)
    (d : Display) (ps : List Piece) :=
  graph (input xs ys past d) ps (direction xs ys past d)

theorem physical_components (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (ord : Positioned (disp past)) (hp : 0 < h)
    (c : Coherent xs ys past (disp past) ps)
    (nd : keep.Nodup) (mark : Mark) (i : Nat) :
    let g := physical xs ys past (disp past) ps
    let ids := List.range (Incidences.size xs ys)
    let small := prune h ids (g keep) mark ids keep
    ∃ vs : List Nat, vs.length ≤ (h+2)^(h*h+h*h) * h ∧
      ∀ j, Connected (g small) i j → j ∈ vs := by
  have size : (sites xs ys past).length ≤ Incidences.size xs ys := by
    have cnt := active_count v u ok.trace
    rw [physical_size v u labels] at cnt
    rw [sites,List.length_map,Incidences.size]
    omega
  exact components hp (sound_input v u labels ok ord)
    ⟨ok.partition.symm,ok.spacing⟩ (aligned c) size nd mark i

/-- Every arrow in a subselection has both its physical origin and its
physical destination on the active red board. -/
theorem arrow (v : Valid xs) (u : Valid ys)
    (same : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    {labels : List Nat} (pick : labels ∈ picks bad (pieces (disp past) ps))
    (trim : keep.Sublist labels) (m : i ∈ keep) :
    ∃ x y, Edge (input xs ys past (disp past)) keep x i y := by
  have ord : (pieces (disp past) ps).flatten.Perm (retained xs ys past) := by
    rw [flatten_pieces,ok.partition]
    exact physical_tails v u same ok.trace
  have t := ord.mem_iff.mp (((picks_sublist pick).trans List.filter_sublist).mem (trim.mem m))
  have both (s : Slot) (eq : s.1 = i) : ∃ x, At (input xs ys past (disp past)) x s := by
    have ms : s ∈ names (retained xs ys past) := mem_names.mpr (eq.symm ▸ t)
    have all := live_slots v u same ok.trace
    rw [← sites_order] at all
    obtain ⟨site,loc,atSite⟩ := List.mem_flatten.mp (all.mem_iff.mpr ms)
    obtain ⟨x,lt,hx⟩ := List.getElem_of_mem loc
    exact ⟨x,site,(List.getElem?_eq_getElem lt).trans (congrArg some hx),atSite⟩
  obtain ⟨x,a⟩ := both (tailSlot (disp past) i) rfl
  obtain ⟨y,c⟩ := both (headSlot (disp past) i) rfl
  exact ⟨x,y,m,a,c⟩

/-- Exact specification on signed input. Every blocking relation induces
an arc, even for a loop, and the graph contains only these arcs. -/
theorem physical_iff (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys disp h past bad ps keep)
    (ord : Positioned (disp past)) (c : Coherent xs ys past (disp past) ps) :
    physical xs ys past (disp past) ps keep y = some a ↔
    Gives (input xs ys past (disp past)) ps (direction xs ys past (disp past)) keep y a := by
  refine ⟨edge,?_⟩
  obtain ⟨dst,sender⟩ := a
  rintro ⟨x,p,eq⟩
  obtain ⟨⟨t,i⟩,m,f,s⟩ := complete (sound_input v u labels ok ord)
    ⟨ok.partition.symm,ok.spacing⟩ (aligned c) p
  have e : t = dst := f.trans eq.symm
  have q : i = sender := s
  subst t i
  exact m

end BurntLimit.Dependencies
