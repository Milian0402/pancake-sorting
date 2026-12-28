import Orientation

/-!
Physical reference paths for complete target phases. First expose
the selected blue cuts. A fragment carrying two requested ends
then faces from an earlier right slot to a later left slot. For
outward contacts, joining fragments preserves strict increase.
For like-side contacts, no fragment carries two requested ends.
This construction concerns the resulting paths, independently of
the flip schedule that implements the visits.
-/

namespace BurntLimit.Reassembly

open Phases Incidences Orientation

variable {xs ys : List Int} {ds ts : Paths} {a b : Int} {i j : Nat}
    {s t : Slot} {blue : List Cut} {e : Cut} {past : List Phase}

theorem separate (v : Valid xs) (m : a ∈ xs) : -a ∉ xs := by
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
      rcases List.mem_cons.mp m with e|h
      · simp at e
        simp [e]
      · exact ⟨.tail _ (ih h).1,.tail _ (ih h).2⟩

theorem nd (v : Valid xs) : xs.Nodup :=
  (List.pairwise_map.mp v.1).imp (fun h e => h (congrArg Int.natAbs e))

theorem strict (d : xs.Nodup) :
    xs.Pairwise (fun a b => xs.idxOf a < xs.idxOf b) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.nodup_cons] at d
    rw [List.pairwise_cons]
    have no (z : Int) (m : z ∈ xs) : (x == z) = false :=
      beq_eq_false_iff_ne.mpr (fun e => d.1 (e.symm ▸ m))
    refine ⟨fun z m => by simp [List.idxOf_cons,no z m],?_⟩
    exact (ih d.2).imp_of_mem (by
      intro a b ma mb h
      simpa only [List.idxOf_cons,no a ma,no b mb,Bool.cond_false,Nat.succ_lt_succ_iff] using h)

private theorem firsts (xs : List Int) : ((directed xs).map Prod.fst).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases xs with
    | nil => exact .cons _ .slnil
    | cons y ys => exact .cons_cons _ ih

theorem all_firsts (ds : Paths) :
    ((ds.flatMap directed).map Prod.fst).Sublist ds.flatten := by
  induction ds with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_append,List.flatten_cons]
    exact (firsts x).append ih

private theorem lt_item {R : Int → Int → Prop} (d : xs.Pairwise R)
    (m : (a,b) ∈ directed xs) : R a b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      rw [List.pairwise_cons] at d
      rcases List.mem_cons.mp m with eq|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact d.1 _ (.head _)
      · exact ih d.2 h

private theorem same_path (v : Valid ds.flatten) {p q : List Int}
    (m : p ∈ ds) (n : q ∈ ds) (l : a ∈ p) (r : a ∈ q) : p = q := by
  induction ds with
  | nil => contradiction
  | cons x xs ih =>
    have d := nd v
    rw [List.flatten_cons,List.nodup_append] at d
    rcases List.mem_cons.mp m with rfl|hm <;> rcases List.mem_cons.mp n with rfl|hn
    · rfl
    · exact False.elim (d.2.2 a l a (List.mem_flatten.mpr ⟨_,hn,r⟩) rfl)
    · exact False.elim (d.2.2 a r a (List.mem_flatten.mpr ⟨_,hm,l⟩) rfl)
    · simp only [Valid,List.flatten_cons,List.map_append,List.mem_append,not_or] at v
      exact ih ⟨(List.nodup_append.mp v.1).2.1,v.2.2⟩ hm hn

theorem on_path (v : Valid ds.flatten) {p : List Int}
    (m : p ∈ ds) (h : e ∈ bonds p) :
    ds.findIdx (fun q => decide (e ∈ bonds q)) = ds.idxOf p := by
  have two {x : List Int} (f : e ∈ bonds x) : e.1 ∈ x ∨ -e.1 ∈ x := by
    rcases List.mem_append.mp f with f|f
    · exact .inl (letters f).1
    · have h := (letters f).1
      simp only [flip,List.mem_map] at h
      obtain ⟨a,t,eq⟩ := h
      right
      rw [← eq,Int.neg_neg]
      exact List.mem_reverse.mp t
  have only (q : List Int) (n : q ∈ ds) : e ∈ bonds q ↔ q = p := by
    refine ⟨fun g => ?_, fun eq => eq.symm ▸ h⟩
    rcases two g with l|l <;> rcases two h with r|r
    · exact same_path v n m l r
    · exact False.elim (separate v (List.mem_flatten.mpr ⟨_,n,l⟩)
        (List.mem_flatten.mpr ⟨_,m,r⟩))
    · exact False.elim (separate v (List.mem_flatten.mpr ⟨_,m,r⟩)
        (List.mem_flatten.mpr ⟨_,n,l⟩))
    · exact same_path v n m l r
  clear v m h
  induction ds with
  | nil => rfl
  | cons q qs ih =>
    rw [List.findIdx_cons,List.idxOf_cons,ih (fun z hz => only z (.tail _ hz))]
    by_cases same : q = p
    · rw [decide_eq_true ((only q (.head _)).mpr same),beq_iff_eq.mpr same]
    · rw [decide_eq_false (mt (only q (.head _)).mp same),beq_eq_false_iff_ne.mpr same]

def Live (blue : List Cut) (ds : Paths) (s : Slot) :=
  s.1 ∈ ids blue ∧ present ds (atCut blue s.1)

/-- The displayed position is that of an actual edge in the stated
piece. Either signed end determines the containing piece uniquely. -/
private theorem locate (v : Valid ds.flatten) (l : Live blue ds s)
    (pm : xs ∈ ds) (item : a ∈ xs)
    (side : endpoint blue s = a ∨ endpoint blue s = -a) :
    let d := display blue ds
    let r := onRight d s false
    d.piece s.1 = ds.idxOf xs ∧
    ∃ z ∈ directed xs, (ds.flatMap directed)[d.pos s.1]? = some z ∧
      (if r then z.2 else z.1) = a ∧ r = front ds (endpoint blue s) := by
  intro d r
  let e := atCut blue s.1
  let z := oriented ds e
  have role : r = front ds (endpoint blue s) := slot_sign v l.2
  have actual : (if r then z.2 else -z.1) = endpoint blue s := by
    unfold r d z e
    obtain ⟨i,b⟩ := s
    cases b <;> cases f : front ds (atCut blue i).1 <;>
      simp [onRight,display,oriented,turn,endpoint,f]
  have mem := List.mem_flatten.mpr ⟨xs,pm,item⟩
  have atItem : (if r then z.2 else z.1) = a := by
    rcases side with h|h
    · have eq : r = true := by simp [role,h,front,mem]
      simpa [eq,h] using actual
    · have eq : r = false := by simp [role,h,front,separate v mem]
      simpa [eq,h] using actual
  have shown : z ∈ ds.flatMap directed := read_cut v l.2
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp shown
  have zmem : a ∈ p := by
    rw [← atItem]
    split
    · exact (letters h).2
    · exact (letters h).1
  have same := same_path v hp pm zmem item
  subst p
  have old : e ∈ bonds xs := by
    have haveBond : z ∈ bonds xs := List.mem_append_left _ h
    unfold z oriented at haveBond
    split at haveBond
    · exact haveBond
    · have h' : turn (turn e) ∈ bonds xs := Fragments.swap haveBond
      rwa [turn_twice] at h'
  refine ⟨on_path v pm old,z,h,?_,atItem,role⟩
  change (ds.flatMap directed)[(Orientation.rank blue ds s.1).getD _]? = some z
  rw [Orientation.rank,if_pos l.1]
  cases q : (ds.flatMap directed).idxOf? (oriented ds (atCut blue s.1)) with
  | none => exact False.elim (List.idxOf?_eq_none_iff.mp q shown)
  | some i =>
    obtain ⟨lt,f,_⟩ := List.idxOf?_eq_some_iff.mp q
    exact List.getElem?_eq_some_iff.mpr ⟨lt,f⟩

private theorem slot_lt (v : Valid ds.flatten)
    {e f : Cut} (me : e ∈ directed xs) (pm : xs ∈ ds)
    (ie : (ds.flatMap directed)[i]? = some e)
    (jf : (ds.flatMap directed)[j]? = some f)
    (step : ds.flatten.idxOf e.2 ≤ ds.flatten.idxOf f.1) : i < j := by
  let R (x y : Int) := ds.flatten.idxOf x < ds.flatten.idxOf y
  have pair : ds.flatten.Pairwise R := strict (nd v)
  have l : R e.1 e.2 := lt_item ((List.pairwise_flatten.mp pair).1 xs pm) me
  have r := List.pairwise_map.mp (pair.sublist (all_firsts ds))
  obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp ie
  obtain ⟨hj,fj⟩ := List.getElem?_eq_some_iff.mp jf
  by_cases lt : i < j
  · exact lt
  by_cases same : i = j
  · subst j
    rw [ei] at fj
    subst f
    exact False.elim (Nat.not_lt.mpr step l)
  have w := List.pairwise_iff_getElem.mp r j i hj hi (by omega)
  rw [ei,fj] at w
  exact False.elim (Nat.not_lt.mpr step (Nat.lt_trans w l))

private theorem last_ge {z : Int} {r : List Int}
    (pair : (z::r).Pairwise (fun a b => ds.flatten.idxOf a < ds.flatten.idxOf b)) :
    ds.flatten.idxOf z ≤ ds.flatten.idxOf ((z::r).getLastD 0) := by
  cases r with
  | nil => exact Nat.le_refl _
  | cons x r =>
    apply Nat.le_of_lt
    apply (List.pairwise_cons.mp pair).1
    exact List.getLast_mem (l := x::r) (by simp)

variable {d : Display} {w : Setting} {r : Request} {k : Kind}

def right (d : Display) (w : Setting) (s : Slot) := onRight d s (w (d.piece s.1))

def Earlier (d : Display) (w : Setting) (s t : Slot) :=
  d.piece s.1 < d.piece t.1 ∨ (d.piece s.1 = d.piece t.1 ∧
    if w (d.piece s.1) then d.pos t.1 < d.pos s.1 else d.pos s.1 < d.pos t.1)

theorem Earlier.trans {z : Slot} (l : Earlier d w s t) (u : Earlier d w t z) :
    Earlier d w s z := by
  rcases l with h|⟨h,f⟩ <;> rcases u with g|⟨g,b⟩
  · exact .inl (Nat.lt_trans h g)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · right
    refine ⟨h.trans g,?_⟩
    rw [h] at f ⊢
    cases e : w (d.piece t.1) <;> simp [e] at f b ⊢ <;> omega

theorem Earlier.anti (l : Earlier d w s t) (u : Earlier d w t s) : False := by
  rcases l.trans u with h|⟨_,h⟩
  · omega
  · split at h <;> omega

/-- Two requested slots on one fragment face each other in the old
phase order. -/
def Facing (d : Display) (w : Setting) (s t : Slot) :=
  right d w s = true ∧ right d w t = false ∧ Earlier d w s t

def Link (d : Display) (w : Setting) (s t : Slot) :=
  Facing d w s t ∨ Facing d w t s

theorem Link.swap (h : Link d w s t) : Link d w t s := h.symm

theorem coexposed (v : Valid ds.flatten)
    (l : Live blue ds s) (u : Live blue ds t)
    {p : List Int} (chunk : ∃ q ∈ ds, ∃ l r, q = l ++ p ++ r)
    (a : endpoint blue s ∈ outside p) (b : endpoint blue t ∈ outside p)
    (diff : endpoint blue s ≠ endpoint blue t) (w : Setting) :
    Link (display blue ds) w s t := by
  obtain ⟨q,hq,i,j,f⟩ := chunk
  cases p with
  | nil => contradiction
  | cons x p =>
    let y := (x::p).getLastD 0
    have inq (z : Int) (m : z ∈ x::p) : z ∈ q := by
      rw [f]
      exact List.mem_append_left _ (List.mem_append_right _ m)
    have xm := inq x (.head _)
    have ym := inq y (List.getLast_mem (l := x::p) (by simp))
    have step {s t : Slot} (ms : Live blue ds s) (mt : Live blue ds t)
        (left : endpoint blue s = x) (rhs : endpoint blue t = -y) :
        Link (display blue ds) w s t := by
      let d := display blue ds
      obtain ⟨hs,e,me,ie,fe,rs⟩ := locate v ms hq xm (.inl left)
      obtain ⟨ht,g,_,jg,fg,rt⟩ := locate v mt hq ym (.inr rhs)
      have tru : onRight d s false = true := by
        rw [rs,left]
        exact decide_eq_true (List.mem_flatten.mpr ⟨_,hq,xm⟩)
      have fls : onRight d t false = false := by
        rw [rt,rhs]
        exact decide_eq_false (separate v (List.mem_flatten.mpr ⟨_,hq,ym⟩))
      have lt : d.pos s.1 < d.pos t.1 := by
        apply slot_lt v me hq ie jg
        rw [if_pos tru] at fe
        rw [if_neg (by simp; exact fls)] at fg
        rw [fe,fg]
        have pair := (List.pairwise_flatten.mp (strict (nd v))).1 q hq
        rw [f] at pair
        exact last_ge ((List.pairwise_append.mp (List.pairwise_append.mp pair).1).2.1)
      change d.piece s.1 = _ at hs
      change d.piece t.1 = _ at ht
      change Link d w _ _
      cases orient : w (ds.idxOf q)
      · exact .inl ⟨by simpa [right,hs,orient] using tru,by simpa [right,ht,orient] using fls,
          .inr ⟨hs.trans ht.symm,by simpa [hs,orient]⟩⟩
      · right
        simp [onRight] at tru fls
        exact ⟨by simp [right,ht,orient,onRight,fls],by simp [right,hs,orient,onRight,tru],
          .inr ⟨ht.trans hs.symm,by simpa [ht,orient]⟩⟩
    change endpoint blue s ∈ [x,-y] at a
    change endpoint blue t ∈ [x,-y] at b
    simp at a b
    rcases a with h|h <;> rcases b with e|e
    · exact False.elim (diff (h.trans e.symm))
    · exact step l u h e
    · exact (step u l e h).swap
    · exact False.elim (diff (h.trans e.symm))

/-- The selected contact, in either traversal direction. -/
def Allowed (d : Display) (w : Setting) (k : Kind) (s t : Slot) : Prop :=
  match k with
  | .inward => False
  | .left => right d w s = false ∧ right d w t = false
  | .right => right d w s = true ∧ right d w t = true
  | .outward =>
    (right d w s = false ∧ right d w t = true ∧ Earlier d w s t) ∨
    (right d w t = false ∧ right d w s = true ∧ Earlier d w t s)

theorem classify (ord : Positioned d) (good : k ≠ .inward) (kindEq : kind d w r = k) :
    Allowed d w k r.a r.b := by
  let i := d.piece r.a.1
  let j := d.piece r.b.1
  let ahead := if i = j then decide (d.pos r.a.1 < d.pos r.b.1) ^^ w i else decide (i < j)
  have f : ahead = true → Earlier d w r.a r.b := by
    intro m
    by_cases h : i = j
    · have diff := ord _ _ r.distinct h
      right
      refine ⟨h,?_⟩
      change if w i then _ else _
      rw [h]
      cases t : w j <;> simp [ahead,h,t] at m ⊢ <;> omega
    · exact .inl (by simpa [ahead,h] using m)
  have g : ahead = false → Earlier d w r.b r.a := by
    intro m
    by_cases h : i = j
    · have diff := ord _ _ r.distinct h
      right
      refine ⟨h.symm,?_⟩
      change if w j then _ else _
      cases t : w j <;> simp [ahead,h,t] at m ⊢ <;> omega
    · left
      change j < i
      simp [ahead,h] at m
      omega
  change (if ahead then pairKind (right d w r.a) (right d w r.b)
    else pairKind (right d w r.b) (right d w r.a)) = k at kindEq
  subst k
  cases h : ahead <;> cases a : right d w r.a <;> cases b : right d w r.b <;>
    simp [pairKind,Allowed,h,a,b] at good ⊢ <;> first | exact f h | exact g h

theorem clash (ok : Allowed d w k s t) (edge : Link d w s t) : False := by
  have anti := Earlier.anti (d := d) (w := w) (s := s) (t := t)
  cases k <;> unfold Allowed at ok <;> unfold Link Facing at edge <;> grind

theorem bypass {u v : Slot} (ok : Allowed d w .outward s t)
    (left : Link d w u s) (right : Link d w t v) : Link d w u v := by
  rcases ok with f|g
  · have l : Facing d w u s := left.resolve_right (fun m => by have := m.1; grind)
    have r : Facing d w t v := right.resolve_right (fun m => by have := m.2.1; grind)
    exact .inl ⟨l.1,r.2.1,l.2.2.trans (f.2.2.trans r.2.2)⟩
  · have l : Facing d w s u := left.resolve_left (fun m => by have := m.2.1; grind)
    have r : Facing d w v t := right.resolve_left (fun m => by have := m.1; grind)
    exact .inr ⟨r.1,l.2.1,r.2.2.trans (g.2.2.trans l.2.2)⟩

/-- Two distinct pieces with specified outside ends may be oriented
and joined. Describe the new outer ends in the old coordinates. -/
private theorem ends (u w : List Int) (a b : Int) :
    ∃ x y, outside (u ++ [a]) = [x,-a] ∧ outside (b::w) = [b,y] ∧
      outside (u ++ a::b::w) = [x,y] := by
  rcases List.eq_nil_or_concat (b::w) with bad|⟨z,t,h⟩
  · contradiction
  rw [List.concat_eq_append] at h
  have eq : outside (b::w) = [b,-t] := by
    rw [outside,h,List.getLastD_concat]
  have e : outside (u ++ a::b::w) = [(u ++ [a]).headD 0,-t] := by
    cases u with
    | nil =>
      change [a,-(a::b::w).getLastD 0] = [a,-t]
      rw [h,← List.cons_append,List.getLastD_concat]
    | cons x u =>
      change [x,-(x::(u ++ a::b::w)).getLastD 0] = [x,-t]
      rw [h,show a::(z ++ [t]) = (a::z) ++ [t] from rfl,← List.append_assoc,← List.cons_append,List.getLastD_concat]
  refine ⟨_,_,?_,eq,e⟩
  cases u with
  | nil => rfl
  | cons x u =>
    change [x,-((x::u) ++ [a]).getLastD 0] = [x,-a]
    rw [List.getLastD_concat]

private theorem exposed_ends (a : Int) (p : List Int) :
    a ∈ outside p ↔ (∃ w, p = a :: w) ∨ ∃ u, p = u ++ [-a] := by
  constructor
  · intro h
    cases p with
    | nil => contradiction
    | cons x xs =>
      rcases List.mem_cons.mp h with eq|m
      · exact .inl ⟨_,by rw [eq]⟩
      right
      have f := List.mem_singleton.mp m
      rcases List.eq_nil_or_concat (x::xs) with bad|⟨u,b,e⟩
      · contradiction
      rw [List.concat_eq_append] at e
      rw [e,List.getLastD_concat] at f
      exact ⟨u,by rw [e,f,Int.neg_neg]⟩
  · rintro (⟨w,rfl⟩|⟨u,rfl⟩)
    · exact .head _
    cases u with
    | nil => simp [outside]
    | cons x xs =>
      change a ∈ [x,-((x::xs) ++ [-a]).getLastD 0]
      rw [List.getLastD_concat,Int.neg_neg]
      simp

private theorem flip_side (x : Int) (p : List Int) :
    x ∈ outside p → x ∈ outside (flip p) := by
  rw [exposed_ends,exposed_ends]
  rintro (⟨u,rfl⟩|⟨u,rfl⟩)
  · exact .inr ⟨flip u,by simp [flip]⟩
  · exact .inl ⟨flip u,by simp [flip]⟩

private theorem turn_side (x : Int) (p : List Int) :
    x ∈ outside (flip p) ↔ x ∈ outside p :=
  ⟨fun h => by simpa [flip_flip] using flip_side _ _ h,flip_side x p⟩

private theorem end_right (blue : List Cut) (ds : Paths)
    (h : a ∈ outside xs) :
    ∃ u, Motion blue (xs::ds) [] [] ((u ++ [-a])::ds) ∧
      ∀ z, z ∈ outside (u ++ [-a]) ↔ z ∈ outside xs := by
  rcases (exposed_ends _ _).mp h with ⟨w,rfl⟩|⟨u,rfl⟩
  · have eq : flip (a::w) = flip w ++ [-a] := by simp [flip]
    exact ⟨flip w,by rw [← eq]; exact .reflect,fun z => by rw [← eq]; exact turn_side _ _⟩
  · exact ⟨_,.shuffle (.refl _),fun _ => .rfl⟩

private theorem end_left (blue : List Cut) (ds : Paths)
    (h : b ∈ outside ys) :
    ∃ w, Motion blue (ys::ds) [] [] ((b::w)::ds) ∧
      ∀ z, z ∈ outside (b::w) ↔ z ∈ outside ys := by
  rcases (exposed_ends _ _).mp h with ⟨w,rfl⟩|⟨u,rfl⟩
  · exact ⟨_,.shuffle (.refl _),fun _ => .rfl⟩
  · have eq : flip (u ++ [-b]) = b::flip u := by simp [flip]
    exact ⟨flip u,by rw [← eq]; exact .reflect,fun z => by rw [← eq]; exact turn_side _ _⟩

private theorem glue (blue : List Cut) (ds : Paths) (h : a ∈ outside xs) (g : b ∈ outside ys) :
    ∃ p x y, Motion blue (xs::ys::ds) [] [(-a,b)] (p::ds) ∧
      (∀ z, z ∈ outside xs ↔ z = x ∨ z = a) ∧
      (∀ z, z ∈ outside ys ↔ z = b ∨ z = y) ∧
      outside p = [x,y] := by
  obtain ⟨u,first,hx⟩ := end_right blue (ys::ds) h
  obtain ⟨w,second,hy⟩ := end_left blue ((u ++ [-a])::ds) g
  obtain ⟨x,y,l,r,m⟩ := ends u w (-a) b
  rw [Int.neg_neg] at l
  refine ⟨_,x,y,?_,fun z => by rw [← hx,l]; simp,fun z => by rw [← hy,r]; simp,m⟩
  exact (((first.seq (.shuffle (.swap _ _ _))).seq second).seq
    (.shuffle (.swap _ _ _))).seq (.join (.inl rfl))

private theorem pick {p : List Int} (m : p ∈ ds) : ∃ rest, ds.Perm (p::rest) := by
  obtain ⟨l,w,rfl⟩ := List.mem_iff_append.mp m
  exact ⟨_,List.perm_middle⟩

private theorem expose (m : Motion blue ds is es ts) (zero : es = [])
    (hit : a ∈ ds.flatMap outside ∨ ∃ i ∈ is, a ∈ ports (atCut blue i)) :
    a ∈ ts.flatMap outside := by
  induction m with
  | shuffle p =>
    exact (p.flatMap_right outside).mem_iff.mp (hit.resolve_right (by simp))
  | reflect =>
    rw [List.flatMap_cons,List.mem_append,turn_side]
    simpa using hit
  | @split ds u w x y i index cut =>
    obtain ⟨c,d,l,r,f⟩ := ends u w x y
    have eq : a ∈ ports (atCut blue i) ↔ a = -x ∨ a = y := by
      rcases cut with h|h
      · rw [← h]
        simp [ports]
      · have rev : atCut blue i = turn (x,y) := by simpa using (congrArg turn h).symm
        simp [rev,turn,ports,or_comm]
    simp [f,l,r,eq] at hit ⊢
    grind
  | join => contradiction
  | seq p q left right =>
    obtain ⟨l,r⟩ := List.append_eq_nil_iff.mp zero
    apply right l
    rcases hit with seen|⟨i,m,e⟩
    · exact .inl (left r (.inl seen))
    rcases List.mem_append.mp m with h|h
    · exact .inr ⟨i,h,e⟩
    · exact .inl (left r (.inr ⟨i,h,e⟩))
  | record p perm assoc ih =>
    have empty := assoc.length_eq
    rw [zero,List.length_nil] at empty
    apply ih (List.length_eq_zero_iff.mp empty)
    exact hit.imp_right (fun ⟨i,m,e⟩ => ⟨i,perm.mem_iff.mpr m,e⟩)

variable {rs : List Request}

structure Waiting (blue : List Cut) (ds : Paths) (d : Display) (w : Setting) (k : Kind)
    (rs : List Request) : Prop where
  allowed : ∀ r ∈ rs, Allowed d w k r.a r.b
  unique : ((rs.flatMap slots).map (endpoint blue)).Nodup
  ready : ∀ s ∈ rs.flatMap slots, endpoint blue s ∈ ds.flatMap outside
  linked : ∀ p ∈ ds, ∀ s ∈ rs.flatMap slots, ∀ t ∈ rs.flatMap slots,
    endpoint blue s ∈ outside p → endpoint blue t ∈ outside p →
    endpoint blue s ≠ endpoint blue t → k = .outward ∧ Link d w s t

theorem Waiting.next (h : Waiting blue ds d w k (r::rs)) :
    ∃ qs, Motion blue ds [] [contact blue r] qs ∧ Waiting blue qs d w k rs := by
  let a := endpoint blue r.a
  let b := endpoint blue r.b
  let queue := rs.flatMap slots
  have ok := h.allowed r (.head _)
  have both := h.unique
  change (a::b::queue.map (endpoint blue)).Nodup at both
  simp only [List.nodup_cons,List.mem_cons,not_or] at both
  have sm : r.a ∈ (r::rs).flatMap slots := .head _
  have tm : r.b ∈ (r::rs).flatMap slots := .tail _ (.head _)
  obtain ⟨p,hp,u⟩ := List.mem_flatMap.mp (h.ready _ sm)
  obtain ⟨q,hq,v⟩ := List.mem_flatMap.mp (h.ready _ tm)
  have neq : q ≠ p := by
    rintro rfl
    exact clash ok (h.linked _ hp _ sm _ tm u v both.1.1).2
  obtain ⟨ds',perm⟩ := pick hp
  obtain ⟨rest,pq⟩ := pick ((List.mem_cons.mp (perm.mem_iff.mp hq)).resolve_left neq)
  have order := perm.trans (pq.cons p)
  obtain ⟨z,x,y,act,left,right,out⟩ := glue blue rest u v
  refine ⟨z::rest,(Motion.shuffle order).seq act,?_,both.2.2,?_,?_⟩
  · exact fun f mf => h.allowed _ (.tail r mf)
  · intro s ms
    have old := (order.flatMap_right outside).mem_iff.mp (h.ready s (.tail _ (.tail _ ms)))
    have neA : endpoint blue s ≠ a := fun e => both.1.2 (List.mem_map.mpr ⟨_,ms,e⟩)
    have neB : endpoint blue s ≠ b := fun e => both.2.1 (List.mem_map.mpr ⟨_,ms,e⟩)
    change endpoint blue s ≠ endpoint blue r.a at neA
    change endpoint blue s ≠ endpoint blue r.b at neB
    simp only [List.flatMap_cons,List.mem_append,left,right,out,List.mem_cons,
      List.not_mem_nil] at old ⊢
    grind
  · intro f mf s ms t mt l r' diff
    have ms' : s ∈ (r::rs).flatMap slots := .tail _ (.tail _ ms)
    have mt' : t ∈ (r::rs).flatMap slots := .tail _ (.tail _ mt)
    rcases List.mem_cons.mp mf with eq|old
    · rw [eq,out] at l r'
      have xy {s t : Slot} (es : s ∈ (r::rs).flatMap slots)
          (et : t ∈ (r::rs).flatMap slots) (ex : endpoint blue s = x) (ey : endpoint blue t = y)
          (neA : endpoint blue s ≠ a) (neB : endpoint blue t ≠ b) :
          k = .outward ∧ Link d w s t := by
        obtain ⟨kk,hx⟩ := h.linked p hp _ es _ sm ((left _).mpr (.inl ex)) u neA
        have hy := (h.linked q hq _ tm _ et v ((right _).mpr (.inr ey)) neB.symm).2
        rw [kk] at ok
        exact ⟨kk,bypass ok hx hy⟩
      simp at l r'
      rcases l with l|l <;> rcases r' with t'|t'
      · exact False.elim (diff (l.trans t'.symm))
      · exact xy ms' mt' l t' (fun e => both.1.2 (List.mem_map.mpr ⟨_,ms,e⟩))
          (fun e => both.2.1 (List.mem_map.mpr ⟨_,mt,e⟩))
      · obtain ⟨kk,edge⟩ := xy mt' ms' t' l (fun e => both.1.2 (List.mem_map.mpr ⟨_,mt,e⟩))
          (fun e => both.2.1 (List.mem_map.mpr ⟨_,ms,e⟩))
        exact ⟨kk,edge.swap⟩
      · exact False.elim (diff (l.trans t'.symm))
    · exact h.linked f (order.mem_iff.mpr (.tail _ (.tail _ old))) s ms' t mt' l r' diff

theorem Waiting.finish (h : Waiting blue ds d w k rs) :
    ∃ qs, Motion blue ds [] (rs.map (contact blue)) qs := by
  induction rs generalizing ds with
  | nil => exact ⟨ds,.shuffle (.refl _)⟩
  | cons r rs ih =>
    obtain ⟨ms,first,next⟩ := h.next
    obtain ⟨qs,tail⟩ := ih next
    exact ⟨qs,(first.seq tail).record (.refl _) List.perm_append_comm⟩

private theorem color (ok : ∀ r ∈ rs, Allowed d w k r.a r.b) (m : s ∈ rs.flatMap slots) :
    k ≠ .outward → right d w s = decide (k = .right) := by
  obtain ⟨r,mr,e⟩ := List.mem_flatMap.mp m
  have a := ok r mr
  simp [slots] at e
  intro ne
  cases k <;> simp [Allowed] at a ne ⊢ <;> grind

theorem exposed_slot (ys x : List Int)
    {is : List Nat} (op : Motion (residual ys x) ds is [] ts) (m : s.1 ∈ is) :
    endpoint (residual ys x) s ∈ ts.flatMap outside := by
  apply expose op rfl
  right
  refine ⟨s.1,m,?_⟩
  unfold endpoint
  split <;> simp [ports]

theorem bare (m : s ∈ rs.flatMap slots) : s.1 ∈ rs.flatMap cuts := by
  obtain ⟨r,mr,h⟩ := List.mem_flatMap.mp m
  refine List.mem_flatMap.mpr ⟨r,mr,?_⟩
  simp [slots] at h
  rcases h with rfl|rfl <;> simp [cuts]

theorem phase_live {p : Phase}
    (sel : Selected d (remaining (requests xs ys) past) p)
    (m : s ∈ p.pairs.flatMap slots) : s.1 ∈ retained xs ys past := by
  obtain ⟨r,mr,h⟩ := List.mem_flatMap.mp m
  obtain ⟨orig,ok⟩ := List.mem_filter.mp (sel.sub.mem mr)
  have fresh := of_decide_eq_true ok
  have valid := on_live xs ys r orig
  simp [slots] at h
  rcases h with rfl|rfl
  · exact List.mem_filter.mpr ⟨valid.1,decide_eq_true fresh.1⟩
  · exact List.mem_filter.mpr ⟨valid.2,decide_eq_true fresh.2⟩

variable {N h : Nat} {p : Phase} {disp : List Phase → Display}

/-- Install every pair from a phase selected on the current pieces,
without any feasibility hypothesis on the selected pairs. This is a
theorem about path construction, prior to scheduling the legal flips. -/
theorem phase (u : Valid ys)
    (trace : Trace disp (requests xs ys) N h past)
    (run : Execution xs ys past ds)
    (sel : Selected (display (residual ys xs) ds) (remaining (requests xs ys) past) p) :
    ∃ ts, Motion (residual ys xs) ds p.used (p.pairs.map (contact (residual ys xs))) ts := by
  let blue := residual ys xs
  let view := display blue ds
  have nd : (blue.flatMap ports).Nodup := (List.nodup_append.mp (unique_ports u xs)).2.1
  have cov := run.covers u trace
  have ok : ∀ r ∈ p.pairs, Allowed view p.turn p.style r.a r.b :=
    fun r m => classify (ordered nd ds) sel.good (sel.uniform r m)
  have live (s) (m : s ∈ p.pairs.flatMap slots) : Live blue ds s :=
    ⟨(List.mem_filter.mp (List.mem_filter.mp (phase_live sel m)).1).1,
      cov.live _ (phase_live sel m)⟩
  have once : ((p.pairs.flatMap slots).map (endpoint blue)).Nodup := by
    have d : ((p.pairs.flatMap slots).map Prod.fst).Nodup := by
      have eq : (p.pairs.flatMap slots).map Prod.fst = p.used := by
        simp [List.map_flatMap,slots,Phase.used]
        rfl
      rw [eq]
      exact sel.disjoint
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp d).imp_of_mem
    intro s t ms mt diff eq
    exact diff (congrArg Prod.fst (endpoint_inj nd (mem_names.mpr (live _ ms).1)
      (mem_names.mpr (live _ mt).1) eq))
  have openable : ∃ ts, Motion blue ds p.used [] ts ∧
      ∀ a ∈ ts, ∃ b ∈ ds, ∃ l r, b = l ++ a ++ r := by
    have sub : p.used ⊆ retained xs ys past := by
      intro i mi
      obtain ⟨r,mr,a⟩ := List.mem_flatMap.mp mi
      simp [cuts] at a
      rcases a with rfl|rfl
      · exact phase_live sel (s := r.a) (List.mem_flatMap.mpr ⟨r,mr,.head _⟩)
      · exact phase_live sel (s := r.b) (List.mem_flatMap.mpr ⟨r,mr,.tail _ (.head _)⟩)
    obtain ⟨ts,act,_,_,subwords⟩ := split_many u xs sel.disjoint
      (fun _ m => (List.mem_filter.mp (List.mem_filter.mp (sub m)).1).1)
      (fun _ m => cov.live _ (sub m))
    exact ⟨_,act,subwords⟩
  obtain ⟨ts,opened,subwords⟩ := openable
  have waiting : Waiting blue ts view p.turn p.style p.pairs := by
    refine ⟨ok,once,fun s m => exposed_slot ys xs opened (bare m),?_⟩
    intro q mq s ms t mt a b diff
    have link := coexposed cov.valid (live _ ms) (live _ mt) (subwords _ mq) a b diff p.turn
    refine ⟨?_,link⟩
    by_cases h : p.style = .outward
    · exact h
    have same := (color ok ms h).trans (color ok mt h).symm
    rcases link with l|l
    · exact False.elim (Bool.noConfusion (l.1.symm.trans (same.trans l.2.1)))
    · exact False.elim (Bool.noConfusion (l.1.symm.trans (same.symm.trans l.2.1)))
  obtain ⟨qs,made⟩ := waiting.finish
  refine ⟨qs,?_⟩
  simpa using opened.seq made

open scoped Classical

/-- Choose a physical reference at every node of the phase tree. The
fallback occurs only off the admissible traces. -/
noncomputable def target (xs ys : List Int) : List Phase → Paths
  | [] =>
      if h : ∃ ds, Execution xs ys [] ds ∧ ds.length = initialSplits xs ys + 1 ∧
          initialSplits xs ys ≤ 2 then h.choose else []
  | p :: past =>
      if m : ∃ ts, Motion (residual ys xs) (target xs ys past) p.used
          (p.pairs.map (contact (residual ys xs))) ts then m.choose else []

noncomputable def readout (xs ys : List Int) (past : List Phase) :=
  display (residual ys xs) (target xs ys past)

theorem positioned (u : Valid ys) (xs : List Int) :
    ∀ past, Positioned (readout xs ys past) :=
  fun _ => ordered (List.nodup_append.mp (unique_ports u xs)).2.1 _

theorem realized (u : Valid ys) (t : Trace (readout xs ys) (requests xs ys) N h past) :
    Execution xs ys past (target xs ys past) ∧
    (target xs ys past).length = initialSplits xs ys + 1 + countPairs past := by
  induction t with
  | nil =>
    have init := setup u xs
    rw [target,dif_pos init]
    exact ⟨init.choose_spec.1,init.choose_spec.2.1⟩
  | @next past p t _ sel ih =>
    have motion := phase u t ih.1 sel
    rw [target,dif_pos motion]
    refine ⟨.step ih.1 motion.choose_spec,?_⟩
    have length := motion.choose_spec.count
    rw [List.length_map,Phase.used_length,ih.2] at length
    simp only [countPairs,List.map_cons,List.sum_cons] at length ⊢
    omega

theorem coherent (u : Valid ys) (t : Trace (readout xs ys) (requests xs ys) N h past)
    (ps : List Piece) : Dependencies.Coherent xs ys past (readout xs ys past) ps :=
  (realized u t).1.coherent u t ps

/-- No display, orientation or execution hypotheses. The pool uses
actual signed target pieces at every phase, with the physical component
bound for all of its trials. -/
theorem prepare (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 0 < h) :
    ∃ past bad ps p, Physical.Prepared xs ys (readout xs ys) h past bad ps p ∧
      Execution xs ys past (target xs ys past) ∧
      (target xs ys past).length = initialSplits xs ys + 1 + countPairs past ∧
      Dependencies.Coherent xs ys past (readout xs ys past) ps ∧
      ∀ copies i, i ∈ p.trials copies → ∀ j, ∃ vs : List Nat,
        vs.length ≤ (h+2)^(h*h+h*h) * h ∧
        ∀ k, Trimming.Connected (p.graph (p.kept copies i)) j k → k ∈ vs := by
  obtain ⟨past,bad,ps,p,ok⟩ := Physical.prepare v u ne labels hp (positioned u xs)
  have ex := realized u ok.trace
  have c := coherent u ok.trace ps
  exact ⟨_,_,_,_,ok,ex.1,ex.2,c,ok.components c⟩

end BurntLimit.Reassembly
