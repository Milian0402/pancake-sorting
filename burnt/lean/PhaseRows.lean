import Reassembly

/-!
Prescribed pair traversals on a changing target. Track every subword
of a signed path after any earlier contacts from the batch. The only
new links possible in a left (respectively right) phase connect two
old right (respectively left) slots. These links preserve a single
choice of traversal made at the start of the phase.
-/

namespace BurntLimit.PhaseRows

open Phases Incidences Orientation Reassembly
open Centers.Projection

variable {xs ys : List Int} {ds ts vs : Paths} {a b : Int} {i j : Nat}
    {s t : Slot} {blue : List Cut} {e : Cut} {past : List Phase}
    {d : Display} {w : Setting} {r : Request} {k : Kind}

def Span (p : List Int) (a b : Int) :=
  ∃ l q, p = l ++ a::q ∧ b ∈ a::q

private theorem span_append : Span (xs ++ ys) a b ↔
    Span xs a b ∨ Span ys a b ∨ a ∈ xs ∧ b ∈ ys := by
  constructor
  · rintro ⟨l,q,eq,m⟩
    rcases List.append_eq_append_iff.mp eq with ⟨u,h,f⟩|⟨u,h,f⟩
    · right
      left
      exact ⟨_,_,f,m⟩
    cases u with
    | nil =>
      right
      left
      exact ⟨[],_,f.symm,m⟩
    | cons x u =>
      rw [List.cons_append] at f
      obtain ⟨e,z⟩ := List.cons.inj f
      subst x q
      have n : b ∈ (a::u) ++ ys := m
      rcases List.mem_append.mp n with p|p
      · exact .inl ⟨_,_,h,p⟩
      · exact .inr (.inr ⟨h.symm ▸ List.mem_append_right l (.head _),p⟩)
  · rintro (⟨l,q,rfl,h⟩|⟨l,q,rfl,h⟩|⟨m,n⟩)
    · exact ⟨l,q ++ ys,by simp,List.mem_append_left ys h⟩
    · exact ⟨xs ++ l,q,by simp,h⟩
    · obtain ⟨l,q,rfl⟩ := List.mem_iff_append.mp m
      exact ⟨l,q ++ ys,by simp,.tail _ (List.mem_append_right q n)⟩

private theorem Span.flip_span (h : Span xs a b) : Span (flip xs) (-b) (-a) := by
  obtain ⟨l,q,rfl,m⟩ := h
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨flip q,flip l,by simp [flip],.head _⟩
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp m
  exact ⟨flip v,flip u ++ (-a)::flip l,by simp [flip],.tail _
    (List.mem_append_right _ (.head _))⟩

private theorem Span.chunk (h : Span xs a b) :
    ∃ p l r, xs = l ++ p ++ r ∧ a ∈ outside p ∧ -b ∈ outside p := by
  obtain ⟨l,q,rfl,m⟩ := h
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨[_],l,q,by simp,.head _,.tail _ (.head _)⟩
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp m
  refine ⟨(a::u) ++ [b],l,v,by simp,.head _,?_⟩
  change -b ∈ [a,-((a::u) ++ [b]).getLastD 0]
  rw [List.getLastD_concat]
  exact .tail _ (.head _)

/-- Slot-to-slot relations are symmetric because a path can be turned. -/
def Transit (d : Display) (w : Setting) (k : Kind) (s t : Slot) :=
  Reassembly.Link d w s t ∨
    (k = .left ∧ right d w s = true ∧ right d w t = true) ∨
    (k = .right ∧ right d w s = false ∧ right d w t = false)

theorem Transit.symm (h : Transit d w k s t) : Transit d w k t s := by
  rcases h with l|l|l
  · exact .inl l.swap
  · exact .inr (.inl ⟨l.1,l.2.2,l.2.1⟩)
  · exact .inr (.inr ⟨l.1,l.2.2,l.2.1⟩)

theorem Transit.splice {u v : Slot} (a : Transit d w k u s)
    (b : Transit d w k t v) (joined : Allowed d w k s t) : Transit d w k u v := by
  cases k with
  | inward => contradiction
  | outward =>
    have l : Reassembly.Link d w u s := a.resolve_right (by simp)
    have r : Reassembly.Link d w t v := b.resolve_right (by simp)
    exact .inl (bypass joined l r)
  | left => unfold Transit Reassembly.Link Facing at *; unfold Allowed at joined; grind
  | right => unfold Transit Reassembly.Link Facing at *; unfold Allowed at joined; grind

private theorem swap_contact (ok : Allowed d w k s t) : Allowed d w k t s := by
  cases k <;> simp only [Allowed] at * <;> grind

/-- Keep the phase-start meanings of all live slots. An endpoint in the
left slot of a subword is its signed first item, one at the right is
the negative of its last item. -/
def Stable (blue : List Cut) (ds : Paths) (w : Setting) (k : Kind) (ts : Paths) :=
  ∀ p ∈ ts, ∀ s t, Live blue ds s → Live blue ds t →
    Span p (endpoint blue s) (-(endpoint blue t)) → Transit (display blue ds) w k s t

theorem initial (blue : List Cut) (v : Valid ds.flatten) (w : Setting) (k : Kind) :
    Stable blue ds w k ds := by
  intro p hp s t l r sp
  obtain ⟨q,u,y,sub,first,last⟩ := sp.chunk
  rw [Int.neg_neg] at last
  have diff : endpoint blue s ≠ endpoint blue t := by
    obtain ⟨a,b,e,h⟩ := sp
    have once (z) (m : z ∈ endpoint blue s :: b) : z ∈ ds.flatten :=
      List.mem_flatten.mpr ⟨p,hp,e.symm ▸ List.mem_append_right _ m⟩
    intro eq
    apply separate v (once _ (.head _))
    rw [eq]
    exact once _ h
  exact .inl (coexposed v l r ⟨_,hp,_,_,sub⟩ first last diff w)

structure Contact (blue : List Cut) (ds : Paths) (w : Setting) (k : Kind)
    (e : Cut) : Prop where
  admits : ∃ s t, Live blue ds s ∧ Live blue ds t ∧ Allowed (display blue ds) w k s t ∧
    e = (-endpoint blue s,endpoint blue t)

theorem Contact.swap (h : Contact blue ds w k e) :
    Contact blue ds w k (Orientation.turn e) := by
  obtain ⟨s,t,ms,mt,a,rfl⟩ := h.admits
  exact ⟨t,s,mt,ms,swap_contact a,by simp [Orientation.turn]⟩

private theorem Stable.attach {u z : List Int}
    (init : Stable blue ds w k ((u ++ [a])::(b::z)::ts))
    (ok : Contact blue ds w k (a,b)) :
    Stable blue ds w k ((u ++ a::b::z)::ts) := by
  intro p hp s t l r span
  rcases List.mem_cons.mp hp with rfl|m
  · have step : Span ((u ++ [a]) ++ b::z) (endpoint blue s) (-endpoint blue t) := by
      simpa using span
    rcases span_append.mp step with f|f|⟨f,g⟩
    · exact init _ (.head _) _ _ l r f
    · exact init _ (.tail _ (.head _)) _ _ l r f
    obtain ⟨x,y,hx,hy,bond,e⟩ := ok.admits
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    apply Transit.splice (s := x) (t := y) _ _ bond
    · apply init _ (.head _) _ _ l hx
      rcases List.mem_append.mp f with m|m
      · exact span_append.mpr (.inr (.inr ⟨m,.head _⟩))
      · rw [List.mem_singleton.mp m]
        exact ⟨u,[],rfl,.head _⟩
    · exact init _ (.tail _ (.head _)) _ _ hy r ⟨[],z,rfl,g⟩
  · exact init _ (.tail _ (.tail _ m)) _ _ l r span

/-- The order-independent one-turn invariant holds for an arbitrary
sequence of real splits, path permutations, path reversals and joins. -/
theorem Stable.after {is : List Nat} {es : List Cut}
    (init : Stable blue ds w k ts) (moves : Motion blue ts is es vs)
    (same : ∀ e ∈ es, Contact blue ds w k e) :
    Stable blue ds w k vs := by
  induction moves with
  | shuffle p => exact fun _ m => init _ (p.mem_iff.mpr m)
  | @reflect ts p =>
    intro q h s t l r span
    rcases List.mem_cons.mp h with rfl|m
    · have h' := span.flip_span
      rw [flip_flip,Int.neg_neg] at h'
      exact (init _ (.head _) _ _ r l h').symm
    · exact init q (.tail _ m) _ _ l r span
  | @split ts u z a b i _ _ =>
    intro q h s t l r span
    rcases List.mem_cons.mp h with rfl|m
    · apply init _ (.head _) _ _ l r
      simpa using ((span_append (ys := b::z)).mpr (.inl span))
    rcases List.mem_cons.mp m with rfl|m
    · apply init _ (.head _) _ _ l r
      simpa using ((span_append (xs := u ++ [a])).mpr (.inr (.inl span)))
    · exact init _ (.tail _ m) _ _ l r span
  | join e =>
    apply init.attach
    have h := same _ (.head _)
    rcases e with rfl|rfl
    · exact h
    · simpa using h.swap
  | seq _ _ h g =>
    exact g (h init (fun _ m => same _ (List.mem_append_right _ m)))
      (fun _ m => same _ (List.mem_append_left _ m))
  | record _ _ perm ih => exact ih init (fun _ m => same _ (perm.mem_iff.mp m))

/-- Orient a request once. In left phases visit the later cut first,
in right phases visit the earlier cut first. Outward phases permit either. -/
structure Preferred (d : Display) (w : Setting) (k : Kind) (s t : Slot) : Prop where
  allowed : Allowed d w k s t
  left : k = .left → Earlier d w t s
  right : k = .right → Earlier d w s t

private theorem compare (ord : Positioned d) (w : Setting) (ne : s.1 ≠ t.1) :
    Earlier d w s t ∨ Earlier d w t s := by
  by_cases eq : d.piece s.1 = d.piece t.1
  · have h := ord _ _ ne eq
    unfold Earlier
    rw [eq]
    cases z : w (d.piece t.1) <;> simp <;> omega
  · by_cases less : d.piece s.1 < d.piece t.1
    · exact .inl (.inl less)
    · exact .inr (.inl (by omega))

theorem preferred (ord : Positioned d) (ok : Allowed d w k s t) (ne : s.1 ≠ t.1) :
    Preferred d w k s t ∨ Preferred d w k t s := by
  have swap := swap_contact ok
  cases k with
  | inward => contradiction
  | left =>
    rcases compare ord w ne with h|h
    · exact .inr ⟨swap,fun _ => h,by simp⟩
    · exact .inl ⟨ok,fun _ => h,by simp⟩
  | right =>
    rcases compare ord w ne with h|h
    · exact .inl ⟨ok,by simp,fun _ => h⟩
    · exact .inr ⟨swap,by simp,fun _ => h⟩
  | outward => exact .inl ⟨ok,by simp,by simp⟩

private theorem Earlier.other {s' : Slot} (e : Earlier d w s t) (same : s'.1 = s.1) :
    Earlier d w s' t := by simpa [Earlier,same] using e

private theorem Earlier.other' {t' : Slot} (e : Earlier d w s t) (same : t'.1 = t.1) :
    Earlier d w s t' := by simpa [Earlier,same] using e

/-- In a prescribed traversal, a projected link always uses the
output of the second visit, even after earlier requests have joined
several of the original pieces. -/
theorem Preferred.output {s' t' : Slot} (pref : Preferred d w k s t)
    (same : s'.1 = s.1) (link : Transit d w k s' t') : t' ≠ t := by
  rintro rfl
  have ok := pref.allowed
  cases k with
  | inward => contradiction
  | left =>
    have inc := Earlier.other' (pref.left rfl) same
    have anti := Reassembly.Earlier.anti inc
    unfold Transit Reassembly.Link Facing at link
    simp only [Allowed] at ok
    grind
  | right =>
    have inc := Earlier.other (pref.right rfl) same
    have anti := Reassembly.Earlier.anti inc
    unfold Transit Reassembly.Link Facing at link
    simp only [Allowed] at ok
    grind
  | outward =>
    have edge : Reassembly.Link d w s' t' := link.resolve_right (by simp)
    rcases ok with f|f
    · have anti := Reassembly.Earlier.anti (Earlier.other f.2.2 same)
      unfold Reassembly.Link Facing at edge
      grind
    · have anti := Reassembly.Earlier.anti (Earlier.other' f.2.2 same)
      unfold Reassembly.Link Facing at edge
      grind

/-- Positive visit names have the original left slot as output.
Changing the sign exchanges the two slots. -/
def name (s : Slot) : Int :=
  if s.2 then -Int.ofNat (s.1+1) else Int.ofNat (s.1+1)

def out (blue : List Cut) : Int → Int
  | .ofNat 0 => 0
  | .ofNat (i+1) => (atCut blue i).1
  | .negSucc i => -(atCut blue i).2

def visits (s t : Slot) := [name s,-name t]

theorem output (blue : List Cut) (s : Slot) : out blue (name s) = -endpoint blue s := by
  obtain ⟨i,b⟩ := s
  cases b
  · change (atCut blue i).1 = - -(atCut blue i).1
    rw [Int.neg_neg]
  · rfl

private theorem other_name {u : Slot} (eq : u.1 = s.1) (diff : u ≠ s) :
    name u = -name s := by
  obtain ⟨i,b⟩ := s
  obtain ⟨j,c⟩ := u
  change j = i at eq
  subst j
  cases b <;> cases c <;> simp_all [name]

/-- At the left mark its linked slot is on the physical right.
At the right mark the linked slot is on the physical left. -/
def linked (s t : Slot) := [-name s,name t]

theorem Preferred.plays {s' t' : Slot} (pref : Preferred d w k s t)
    (first : s'.1 = s.1) (second : t'.1 = t.1) (link : Transit d w k s' t') :
    Plays (visits s t) (linked s' t') ∨
    Plays (visits s t) (Centers.Projection.turn (linked s' t')) := by
  have eq := other_name second (pref.output first link)
  by_cases same : s' = s
  · right
    simp only [linked,eq,same,Centers.Projection.turn_cons,
      Centers.Projection.turn_nil,Int.neg_neg,List.nil_append,List.cons_append]
    apply Plays.next [name t] []
    simpa using Centers.Projection.ready [-name t]
  · left
    rw [linked,other_name first same,Int.neg_neg,eq]
    exact Centers.Projection.ready _

open Batching Batching.Token

private theorem join_safe {f : Int → Int} {p q : Tape} (hp : Safe f p) (hq : Safe f q) :
    Safe f (p ++ q) := by
  intro l i r eq
  rcases List.append_eq_append_iff.mp eq with ⟨z,_,e⟩|⟨z,_,e⟩
  · exact hq z i r e
  cases z with
  | nil => exact hq [] i r e.symm
  | cons j z =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    rename_i h
    have hh := hp l i z h
    simp [List.head?_append,hh]

private theorem safe_items {f : Int → Int} {q : Tape} (h : Safe f q) (p : Word) :
    Safe f (p.map item ++ q) := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    rintro (_|⟨x,l⟩) i r e
    · simp at e
    · exact ih _ _ _ (List.cons.inj e).2

private theorem safe_nil (f : Int → Int) : Safe f [] := by
  rintro (_|⟨x,l⟩) _ _ e <;> contradiction

private theorem safe_mark {f : Int → Int} {q : Tape} (h : Safe f q)
    (x : Int) (head : q.head? = some (item (-f (-x)))) : Safe f (mark x :: q) := by
  rintro (_|⟨a,l⟩) i r e
  · simp at e
    rw [← e.1,← e.2]
    exact head
  · exact h _ _ _ (List.cons.inj e).2

private theorem safe_gap (f : Int → Int) (x : Int) : Safe f [gap x] := by
  rintro (_|⟨a,l⟩) i r e
  · simp at e
  · exact safe_nil f l i r (List.cons.inj e).2

private theorem flank_display {bs : List Band} {f : Int → Int}
    (ok : ∀ b ∈ bs, Flanked f b.tokens) : Flanked f (Batching.display bs) := by
  induction bs with
  | nil => exact ⟨safe_gap _ _,safe_gap _ _⟩
  | cons b bs ih =>
    have l := ok b (.head _)
    have r := ih (fun z hz => ok z (.tail _ hz))
    rw [Batching.display]
    refine ⟨join_safe (safe_gap _ _) (join_safe l.1 r.1),?_⟩
    rw [over_cons,over_append]
    exact join_safe (join_safe r.2 l.2) (safe_gap _ _)

private def items (x : Word) := x.map item

@[simp] private theorem over_items (p : Word) : over (items p) = items (flip p) := by
  simp [items,over,flip,List.map_reverse,Function.comp_def,invert]

@[simp] private theorem gaps_items (p : Word) : gaps (items p) = [] := by
  induction p <;> simp_all [gaps,items]

@[simp] private theorem marks_items (p : Word) : marks (items p) = [] := by
  induction p <;> simp_all [marks,items]

@[simp] private theorem read_items (p : Word) (f : Int → Word) : Batching.read f (items p) = p := by
  induction p <;> simp_all [Batching.read,items]

private theorem flanked_turn {f : Int → Int} {p : Tape} (h : Flanked f p) :
    Flanked f (over p) := ⟨h.2,by rw [over_over];exact h.1⟩

private def ribbon (p : Word) (x : Int) (q : Tape) := items p ++ mark x :: q

private theorem forward_mark (f : Int → Int) (p : Word) (x : Int) (q : Tape)
    (head : q.head? = some (item (-f (-x)))) (safe : Safe f q) :
    Safe f (ribbon p x q) := safe_items (safe_mark safe x head) _

private theorem plain (f : Int → Int) (p : Word) : Safe f (items p) := by
  simpa only [items,List.append_nil] using safe_items (safe_nil f) p

private theorem reversed_mark (p q : Word) (x : Int) :
    over (ribbon p x (items q)) = ribbon (flip q) (-x) (items (flip p)) := by
  simp [ribbon,invert]

private theorem two_marks (p q r : Word) (x y : Int) :
    over (ribbon p x (ribbon q y (items r))) =
      ribbon (flip r) (-y) (ribbon (flip q) (-x) (items (flip p))) := by
  simp [ribbon,invert]

/-- A row has a genuine display on a subset of the current signed
pieces. The rest of the pieces are available as gap contents. -/
def Playable (blue : List Cut) (ts : Paths) (row : Word) :=
  ∃ (bs : List Band) (rest : Paths),
    (ts.map blockKey).Perm ((bs.map Band.word ++ rest).map blockKey) ∧
    Flanked (out blue) (Batching.display bs) ∧
    Plays row (marks (Batching.display bs))

theorem Playable.run {row : Word} (h : Playable blue ts row) :
    ∃ (bs : List Band) (rest : Paths) (q : Tape),
      (ts.map blockKey).Perm ((bs.map Band.word ++ rest).map blockKey) ∧
      Run (out blue) row (Batching.display bs) q := by
  obtain ⟨bs,rest,p,safe,ok⟩ := h
  obtain ⟨q,r⟩ := Batching.run safe ok
  exact ⟨bs,rest,q,p,r⟩

def opposite (s : Slot) : Slot := (s.1,!s.2)

@[simp] theorem name_opp (s : Slot) : name (opposite s) = - name s := by
  obtain ⟨i,b⟩ := s
  cases b <;> simp [opposite,name]

@[simp] theorem opp_opp (s : Slot) : opposite (opposite s) = s := by simp [opposite]

@[simp] private theorem gap_mark (z : Int) (p : Tape) : gaps (mark z :: p) = gaps p := rfl
@[simp] private theorem marks_mark (z : Int) (p : Tape) : marks (mark z :: p) = z :: marks p := rfl
@[simp] private theorem marks_gap (z : Int) (p : Tape) : marks (gap z :: p) = marks p := rfl
@[simp] private theorem marks_nil : marks [] = [] := rfl

private theorem turn_gaps (q : Tape) (h : gaps q = []) : gaps (over q) = [] := by
  rw [gaps_over,h]
  rfl

private theorem read_flip (q : Tape) :
    Batching.read (fun _ => []) (over q) = flip (Batching.read (fun _ => []) q) :=
  read_over (fun _ => rfl) q

private theorem ready_band {q : Tape} {row : Word}
    (m : xs ∈ ts) (no : gaps q = []) (safe : Flanked (out blue) q)
    (visible : Batching.read (fun _ => []) q = xs)
    (play : Plays row (marks q) ∨ Plays row (Centers.Projection.turn (marks q))) :
    Playable blue ts row := by
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp m
  have move : ts.Perm (xs :: (l ++ r)) := by rw [eq]; exact List.perm_middle
  suffices ∀ tape, gaps tape = [] → Flanked (out blue) tape →
      blockKey (Batching.read (fun _ => []) tape) = blockKey xs →
      Plays row (marks tape) → Playable blue ts row by
    rcases play with p|p
    · exact this q no safe (by rw [visible]) p
    · exact this (over q) (turn_gaps q no) (flanked_turn safe)
        (by rw [read_flip,visible,blockKey_flip]) (by rw [marks_over];exact p)
  intro tape clean flank key played
  let band : Band := ⟨tape,clean⟩
  refine ⟨[band],l++r,?_,flank_display (by simp [band,flank]),?_⟩
  · change (ts.map blockKey).Perm (blockKey (Batching.read (fun _ => []) tape) :: _)
    rw [key]
    exact move.map _
  · simpa [Batching.display,band] using played

/-- Slot s is the left slot of a cut in this displayed path. -/
def Marked (blue : List Cut) (xs : Word) (s : Slot) :=
  ∃ l r, xs = l ++ (-endpoint blue s) :: endpoint blue (opposite s) :: r

private theorem Marked.flip_mark (h : Marked blue xs s) :
    Marked blue (flip xs) (opposite s) := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨flip r,flip l,by simp [flip]⟩

private theorem mark_band (h : Marked blue xs s) :
    ∃ b : Band, b.word = xs ∧ marks b.tokens = [name s] ∧ Flanked (out blue) b.tokens := by
  obtain ⟨l,r,rfl⟩ := h
  let p := l ++ [-endpoint blue s]
  let q := endpoint blue (opposite s) :: r
  let t := ribbon p (name s) (items q)
  have no : gaps t = [] := by simp [t,ribbon]
  refine ⟨⟨t,no⟩,?_,?_,?_,?_⟩
  · change Batching.read _ t = _
    simp [t,ribbon,p,q]
  · change marks t = _
    simp [t,ribbon]
  · apply forward_mark _ _ _ _ _ (plain _ _)
    change some (item (endpoint blue (opposite s))) = _
    rw [← name_opp,output,Int.neg_neg]
  · change Safe _ (over t)
    rw [show t = _ from rfl,reversed_mark]
    apply forward_mark _ _ _ _ _ (plain _ _)
    simp [p,flip,items,output]

private theorem solo (h : Marked blue xs t) (eq : t.1 = s.1) :
    ∃ b : Band, blockKey b.word = blockKey xs ∧
      marks b.tokens = [name s] ∧ Flanked (out blue) b.tokens := by
  by_cases same : t = s
  · subst t
    obtain ⟨b,e,a⟩ := mark_band h
    exact ⟨b,by rw [e],a⟩
  · have m := h.flip_mark
    have same' : opposite t = s := by
      obtain ⟨i,b⟩ := s
      obtain ⟨j,c⟩ := t
      cases b <;> cases c <;> simp_all [opposite]
    rw [same'] at m
    obtain ⟨b,e,a⟩ := mark_band m
    exact ⟨b,by rw [e,blockKey_flip],a⟩

private theorem separate_bands {u v : Slot}
    (l : xs ∈ ts) (r : ys ∈ ts) (ne : xs ≠ ys)
    (first : Marked blue xs u) (second : Marked blue ys v)
    (f : u.1 = s.1) (g : v.1 = t.1) :
    Playable blue ts (visits s t) := by
  obtain ⟨p,hp,mp,safe⟩ := solo first f
  obtain ⟨q,hq,mq,safe'⟩ := solo (s := opposite t) second g
  obtain ⟨a,b,e⟩ := List.mem_iff_append.mp l
  have move : ts.Perm (xs :: (a ++ b)) := by rw [e];exact List.perm_middle
  obtain ⟨i,j,z⟩ := List.mem_iff_append.mp ((List.mem_cons.mp (move.mem_iff.mp r)).resolve_left ne.symm)
  rw [z] at move
  have perm := move.trans ((List.perm_middle (a := ys) (l₁ := i) (l₂ := j)).cons xs)
  refine ⟨[p,q],i++j,?_,flank_display (by simp; exact ⟨safe,safe'⟩),?_⟩
  · simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,hp,hq]
    exact perm.map _
  · simp [Batching.display,mp,mq,visits]
    exact Centers.Projection.ready _

/-- Two marks on a single physical band, with a nonempty interval
between them that can be as short as one item. -/
def Together (blue : List Cut) (xs : Word) (s t : Slot) :=
  ∃ l q r m, xs = l ++ q ++ r ∧
    (flip l).head? = some (endpoint blue (opposite s)) ∧
    q.head? = some (endpoint blue s) ∧ q = m ++ [-endpoint blue t] ∧
    r.head? = some (endpoint blue (opposite t))

private theorem both_marks {u v : Slot}
    (first : Marked blue xs u) (second : Marked blue xs v)
    (diff : endpoint blue u ≠ endpoint blue v) :
    Together blue xs (opposite u) v ∨ Together blue xs (opposite v) u := by
  obtain ⟨l,r,h⟩ := first
  obtain ⟨p,q,g⟩ := second
  have before {u v : Slot} {l r p q : List Int}
      (h : xs = l ++ (-endpoint blue u) :: endpoint blue (opposite u) :: r)
      (g : xs = p ++ (-endpoint blue v) :: endpoint blue (opposite v) :: q)
      (ne : endpoint blue u ≠ endpoint blue v)
      (z : ∃ w, p = l ++ w ∧
        (-endpoint blue u) :: endpoint blue (opposite u) :: r =
        w ++ (-endpoint blue v) :: endpoint blue (opposite v) :: q) :
      Together blue xs (opposite u) v := by
    obtain ⟨w,rfl,eq⟩ := z
    cases w with
    | nil =>
      have e := (List.cons.inj eq).1
      exact False.elim (ne (Int.neg_inj.mp e))
    | cons x w =>
      obtain ⟨e,b⟩ := List.cons.inj eq
      subst x
      refine ⟨l ++ [-endpoint blue u],w ++ [-endpoint blue v],
        endpoint blue (opposite v) :: q,w,by simp [g],by simp [flip],?_,rfl,rfl⟩
      cases w with
      | nil =>
        have k := (List.cons.inj b).1
        exact congrArg some k.symm
      | cons x w => exact congrArg some (List.cons.inj b).1.symm
  rcases List.append_eq_append_iff.mp (h.symm.trans g) with z|z
  · exact .inl (before h g diff z)
  · exact .inr (before g h diff.symm z)

private theorem Together.band (h : Together blue xs s t) :
    ∃ q : Tape, gaps q = [] ∧ Flanked (out blue) q ∧
      Batching.read (fun _ => []) q = xs ∧ marks q = linked s t ∧
      Span xs (endpoint blue s) (-endpoint blue t) := by
  obtain ⟨l,q,r,m,rfl,a,b,c,d⟩ := h
  let z := ribbon l (-name s) (ribbon q (name t) (items r))
  have p : (flip q).head? = some (endpoint blue t) := by simp [c,flip]
  refine ⟨z,by simp [z,ribbon],⟨?_,?_⟩,by simp [z,ribbon],by simp [z,ribbon,linked],?_⟩
  · apply forward_mark
    · obtain ⟨w,f⟩ := List.head?_eq_some_iff.mp b
      simp [ribbon,f,items,output]
    apply forward_mark _ _ _ _ _ (plain _ _)
    obtain ⟨w,f⟩ := List.head?_eq_some_iff.mp d
    rw [← name_opp,output,Int.neg_neg,f]
    rfl
  · unfold z
    rw [two_marks]
    apply forward_mark
    · obtain ⟨w,f⟩ := List.head?_eq_some_iff.mp p
      simp [ribbon,f,items,output]
    apply forward_mark _ _ _ _ _ (plain _ _)
    obtain ⟨w,f⟩ := List.head?_eq_some_iff.mp a
    rw [Int.neg_neg,← name_opp,output,Int.neg_neg,f]
    rfl
  · apply span_append.mpr
    left
    apply span_append.mpr
    right
    left
    obtain ⟨w,f⟩ := List.head?_eq_some_iff.mp b
    exact ⟨[],w,f,by rw [← f,c];simp⟩

private theorem show_pair (m : xs ∈ ts) (band : Together blue xs s t)
    (stable : Stable blue ds w k ts) (l : Live blue ds s) (r : Live blue ds t)
    {row : Word} (play : Transit (Orientation.display blue ds) w k s t →
      Plays row (linked s t) ∨ Plays row (Centers.Projection.turn (linked s t))) :
    Playable blue ts row := by
  obtain ⟨q,g,h,eq,mk,span⟩ := band.band
  exact ready_band m g h eq (by rw [mk]; exact play (stable _ m _ _ l r span))

private theorem sees {x y : Int} (m : (x,y) ∈ directed xs) :
    ∃ u v, xs = u ++ x::y::v := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => contradiction
    | cons b xs =>
      rcases List.mem_cons.mp m with e|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨[],xs,rfl⟩
      obtain ⟨u,v,f⟩ := ih h
      exact ⟨a::u,v,by rw [f]; rfl⟩

private theorem current (m : present ts (atCut blue i)) :
    ∃ p ∈ ts, ∃ s : Slot, s.1 = i ∧ Marked blue p s := by
  obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp m
  rcases List.mem_append.mp e with l|r
  · obtain ⟨a,b,t⟩ := sees (x := (atCut blue i).1) (y := (atCut blue i).2) l
    exact ⟨_,hp,(i,false),rfl,a,b,by simpa [endpoint,opposite] using t⟩
  · have f := Fragments.rev_mem (a := (atCut blue i).1) (b := (atCut blue i).2) r
    rw [flip_flip] at f
    obtain ⟨a,b,t⟩ := sees f
    exact ⟨_,hp,(i,true),rfl,a,b,rfl.trans t⟩

private theorem same_live {u : Slot} (l : Live blue ds s) (eq : u.1 = s.1) :
    Live blue ds u := by unfold Live; rw [eq]; exact l

/-- Play the fixed visits on one or two entire current pieces. The
direction is independent of which earlier requests have been installed. -/
theorem playable (stable : Stable blue ds w k ts)
    (unique : (blue.flatMap ports).Nodup)
    (l : Live blue ds s) (r : Live blue ds t) (diff : s.1 ≠ t.1)
    (left : present ts (atCut blue s.1)) (right : present ts (atCut blue t.1))
    (pref : Preferred (Orientation.display blue ds) w k s t) :
    Playable blue ts (visits s t) := by
  obtain ⟨x,hx,u,hu,old⟩ := current left
  obtain ⟨y,hy,v,hv,new⟩ := current right
  by_cases same : x = y
  · subst y
    have ne : endpoint blue u ≠ endpoint blue v := by
      intro eq
      have uv := endpoint_inj unique (mem_names.mpr (same_live l hu).1)
        (mem_names.mpr (same_live r hv).1) eq
      exact diff (hu.symm.trans ((congrArg Prod.fst uv).trans hv))
    rcases both_marks old new ne with h|h
    · exact show_pair hx h stable (same_live l hu) (same_live r hv)
        (fun link => pref.plays hu hv link)
    · apply show_pair hx h stable (same_live r hv) (same_live l hu)
      intro link
      have p := pref.plays (t' := opposite v) hu hv link.symm
      simpa [linked] using p.symm
  · exact separate_bands hx hy same old new hu hv

theorem Transit.incompatible (a : Transit d w k s t) (b : Allowed d w k s t) : False := by
  rcases a with h|⟨rfl,_,_⟩|⟨rfl,_,_⟩
  · exact clash b h
  · simp only [Allowed] at b; grind
  · simp only [Allowed] at b; grind

private theorem Stable.ends (st : Stable blue ds w k ts)
    (pm : xs ∈ ts) (a : endpoint blue s ∈ outside xs) (b : endpoint blue t ∈ outside xs)
    (diff : endpoint blue s ≠ endpoint blue t) (l : Live blue ds s) (r : Live blue ds t) :
    Transit (Orientation.display blue ds) w k s t := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    let z := (x::xs).getLastD 0
    have meet {s t : Slot} (l : Live blue ds s) (r : Live blue ds t)
        (e : endpoint blue s = x) (g : endpoint blue t = -z) :
        Transit (Orientation.display blue ds) w k s t := by
      apply st _ pm _ _ l r
      rw [e,g,Int.neg_neg]
      exact ⟨[],xs,rfl,List.getLast_mem (l := x::xs) (by simp)⟩
    change endpoint blue s ∈ [x,-z] at a
    change endpoint blue t ∈ [x,-z] at b
    simp at a b
    rcases a with h|h <;> rcases b with e|e
    · exact False.elim (diff (h.trans e.symm))
    · exact meet l r h e
    · exact (meet r l e h).symm
    · exact False.elim (diff (h.trans e.symm))

private theorem Stable.cut_pair (u : Valid ys)
    (st : Stable (residual ys xs) ds w k ts)
    (ok : Allowed (Orientation.display (residual ys xs) ds) w k r.a r.b)
    (l : Live (residual ys xs) ds r.a) (f : Live (residual ys xs) ds r.b)
    (left : present ts (atCut (residual ys xs) r.a.1))
    (right : present ts (atCut (residual ys xs) r.b.1)) :
    ∃ qs, Motion (residual ys xs) ts (cuts r) [contact (residual ys xs) r] qs := by
  let blue := residual ys xs
  have nd : (blue.flatMap ports).Nodup := (List.nodup_append.mp (unique_ports u xs)).2.1
  have ne : endpoint blue r.a ≠ endpoint blue r.b := by
    intro eq
    exact r.distinct (congrArg Prod.fst
      (endpoint_inj nd (mem_names.mpr l.1) (mem_names.mpr f.1) eq))
  have distinct : (cuts r).Nodup := by simp [cuts,r.distinct]
  obtain ⟨mid,op,_,_,_⟩ := split_many u xs distinct
    (by intro i m; simp [cuts] at m; rcases m with rfl|rfl; exact l.1; exact f.1)
    (ds := ts) (by intro i m; simp [cuts] at m; rcases m with rfl|rfl; exact left; exact right)
  have fine := st.after op (by simp)
  have apart : Waiting blue mid (Orientation.display blue ds) w k [r] := by
    refine ⟨by simpa using ok,?_,fun _ m => exposed_slot ys xs op ?_,?_⟩
    · simpa [slots] using ne
    · simp [slots] at m
      rcases m with rfl|rfl <;> simp [cuts]
    · intro p hp a ha b hb sa sb diff
      simp [slots] at ha hb
      exfalso
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact diff rfl
      · exact (fine.ends hp sa sb ne l f).incompatible ok
      · exact (fine.ends hp sb sa ne l f).incompatible ok
      · exact diff rfl
  obtain ⟨qs,made,_⟩ := apart.next
  exact ⟨qs,op.seq made⟩

private theorem untouched {is : List Nat} {es : List Cut}
    (nd : (blue.flatMap ports).Nodup) (m : Motion blue ts is es vs)
    (l : Live blue ds s) (seen : present ts (atCut blue s.1)) (safe : s.1 ∉ is) :
    present vs (atCut blue s.1) := by
  apply m.keeps _ (.inl seen)
  intro j hj valid
  constructor
  · intro eq
    have e : s.1 = j := congrArg Prod.fst (endpoint_inj nd (s := (s.1,true)) (t := (j,true))
      (mem_names.mpr l.1) (mem_names.mpr valid) (by simp [endpoint,eq]))
    exact safe (e.symm ▸ hj)
  · intro eq
    have e : s.1 = j := congrArg Prod.fst (endpoint_inj nd (s := (s.1,true)) (t := (j,false))
      (mem_names.mpr l.1) (mem_names.mpr valid) (by simp [endpoint,eq,Orientation.turn]))
    exact safe (e.symm ▸ hj)

open scoped Classical

/-- This choice uses only the phase-start display and the proposed
contact. It does not depend on execution order or intermediate paths. -/
noncomputable def plan (d : Display) (p : Phase) (r : Request) :=
  if Preferred d p.turn p.style r.a r.b then visits r.a r.b else visits r.b r.a

/-- A witness for each stage includes a literal marked-band display
and a motion consuming exactly the two stated cuts and making exactly
the stated contact in the path model. -/
inductive Schedule (blue : List Cut) (row : Request → Word) :
    Paths → List Request → Paths → Prop where
  | done {ts : Paths} : Schedule blue row ts [] ts
  | step {ts ms vs : Paths} {r : Request} {rs : List Request}
      (ready : Playable blue ts (row r))
      (move : Motion blue ts (cuts r) [contact blue r] ms)
      (rest : Schedule blue row ms rs vs) : Schedule blue row ts (r::rs) vs

variable {p : Phase} {rs : List Request}

theorem Schedule.motion {row : Request → Word}
    (h : Schedule blue row ts rs vs) :
    Motion blue ts (rs.flatMap cuts) (rs.map (contact blue)) vs := by
  induction h with
  | done => exact .shuffle (.refl _)
  | step _ m _ ih => exact (m.seq ih).record List.perm_append_comm List.perm_append_comm

private theorem schedule (u : Valid ys)
    (stable : Stable (residual ys xs) ds p.turn p.style ts)
    (fresh : (rs.flatMap cuts).Nodup)
    (allowed : ∀ r ∈ rs,
      Allowed (Orientation.display (residual ys xs) ds) p.turn p.style r.a r.b)
    (remain : ∀ s ∈ rs.flatMap slots, Live (residual ys xs) ds s ∧
      present ts (atCut (residual ys xs) s.1)) :
    ∃ vs, Schedule (residual ys xs) (plan (Orientation.display (residual ys xs) ds) p)
      ts rs vs := by
  induction rs generalizing ts with
  | nil => exact ⟨ts,.done⟩
  | cons r rs ih =>
    let blue := residual ys xs
    let d := Orientation.display blue ds
    have nd : (blue.flatMap ports).Nodup := (List.nodup_append.mp (unique_ports u xs)).2.1
    have ok := allowed r (.head _)
    obtain ⟨a,l⟩ := remain r.a (.head _)
    obtain ⟨b,t⟩ := remain r.b (.tail _ (.head _))
    have action : Playable blue ts (plan d p r) := by
      rw [plan]
      split
      · rename_i pref
        exact playable stable nd a b r.distinct l t pref
      · rename_i no
        have pref := (preferred (ordered nd ds) ok r.distinct).resolve_left no
        exact playable stable nd b a r.distinct.symm t l pref
    obtain ⟨ms,move⟩ := stable.cut_pair u ok a b l t
    rw [List.flatMap_cons,List.nodup_append] at fresh
    have st := stable.after move (fun e he =>
      ⟨r.a,r.b,a,b,ok,List.mem_singleton.mp he⟩)
    have rest (s) (m : s ∈ rs.flatMap slots) :
        Live blue ds s ∧ present ms (atCut blue s.1) := by
      obtain ⟨live,seen⟩ := remain s (.tail _ (.tail _ m))
      exact ⟨live,untouched nd move live seen (fun h => fresh.2.2 _ h _ (bare m) rfl)⟩
    obtain ⟨vs,seq⟩ := ih st fresh.2.1 (fun _ m => allowed _ (.tail _ m)) rest
    exact ⟨_,.step action move seq⟩

/-- The order-independent assertion of the target phase lemma. For
each permutation of its requests, the originally fixed visits can be
played on actual bands, including after any earlier contacts. -/
theorem any_order {N h : Nat} {disp : List Phase → Display}
    (u : Valid ys) (trace : Trace disp (requests xs ys) N h past)
    (run : Execution xs ys past ds)
    (sel : Selected (Orientation.display (residual ys xs) ds)
      (remaining (requests xs ys) past) p)
    (order : rs.Perm p.pairs) :
    ∃ vs, Schedule (residual ys xs)
      (plan (Orientation.display (residual ys xs) ds) p) ds rs vs ∧
      Execution xs ys (p::past) vs := by
  have cov := run.covers u trace
  have nd := (List.nodup_append.mp (unique_ports u xs)).2.1
  have fresh := (order.symm.flatMap_right cuts).nodup sel.disjoint
  obtain ⟨vs,seq⟩ := schedule (p := p) (xs := xs) u (initial _ cov.valid _ _) fresh
    (fun r m => classify (ordered nd ds) sel.good (sel.uniform r (order.mem_iff.mp m)))
    (by
      intro s m
      have l := phase_live sel ((order.flatMap_right slots).mem_iff.mp m)
      have yes := cov.live _ l
      exact ⟨⟨(List.mem_filter.mp (List.mem_filter.mp l).1).1,yes⟩,yes⟩)
  exact ⟨_,seq,.step run (seq.motion.record (order.flatMap_right _) (order.map _))⟩

theorem admissible_order {N h : Nat}
    (u : Valid ys) (trace : Trace (readout xs ys) (requests xs ys) N h past)
    (sel : Selected (readout xs ys past) (remaining (requests xs ys) past) p)
    (order : rs.Perm p.pairs) :
    ∃ vs, Schedule (residual ys xs) (plan (readout xs ys past) p)
      (target xs ys past) rs vs ∧ Execution xs ys (p::past) vs :=
  any_order u trace (realized u trace).1 sel order

def both (e : Cut) := bond e.1 e.2

private theorem rev (e : Cut) : (both (Orientation.turn e)).Perm (both e) := by
  simpa [both,bond,Orientation.turn] using
    (List.Perm.swap (-e.2,-e.1) (e.1,e.2) []).symm

private theorem both_word (blue : List Cut) (s : Slot) :
    (bond (out blue (name s)) (-out blue (-name s))).Perm (both (atCut blue s.1)) := by
  obtain ⟨i,b⟩ := s
  cases b with
  | false =>
    change (bond (atCut blue i).1 (- -(atCut blue i).2)).Perm _
    rw [Int.neg_neg]
    exact .refl _
  | true => exact rev (atCut blue i)

private theorem pair_open (blue : List Cut) (s t : Slot) :
    (openings (out blue) (visits s t)).Perm
      (both (atCut blue s.1) ++ both (atCut blue t.1)) := by
  unfold openings visits
  rw [← name_opp t,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact (both_word blue s).append (both_word blue (opposite t))

theorem plan_open (blue : List Cut) (d : Display) (p : Phase) (r : Request) :
    (openings (out blue) (plan d p r)).Perm
      ((cuts r).flatMap (fun i => both (atCut blue i))) := by
  rw [plan,cuts,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  split
  · exact pair_open blue _ _
  · exact (pair_open blue _ _).trans List.perm_append_comm

theorem plan_make (blue : List Cut) (d : Display) (p : Phase) (r : Request) :
    (internal (out blue) (plan d p r)).Perm (both (contact blue r)) := by
  rw [plan]
  split
  · simp [visits,internal,joins,output,both,contact]
  · have eq : (-endpoint blue r.b,endpoint blue r.a) = Orientation.turn (contact blue r) :=
      by simp [contact,Orientation.turn]
    simp only [visits,internal,joins,Int.neg_neg,output,List.append_nil]
    change (both (-endpoint blue r.b,endpoint blue r.a)).Perm _
    rw [eq]
    exact rev _

theorem plan_length (d : Display) (p : Phase) (r : Request) :
    (plan d p r).length = 2 := by rw [plan]; split <;> rfl

private theorem separate_cut (a b : Word) (x y : Int) :
    directed (a ++ x :: y :: b) = directed (a ++ [x]) ++ (x,y) :: directed (y :: b) := by
  induction a with
  | nil => rfl
  | cons z a ih =>
    cases a with
    | nil => rfl
    | cons j a =>
      simp only [List.cons_append,directed] at ih ⊢
      rw [ih]

private theorem boundary_count (a b : Word) (x y : Int) (z : Cut) :
    (bonds (a ++ x::y::b)).count z =
    (bonds (a ++ [x])).count z + (bonds (y::b)).count z + (both (x,y)).count z := by
  have eq : flip (a ++ x::y::b) = flip b ++ (-y)::(-x)::flip a := by simp [flip]
  have first : flip (a ++ [x]) = (-x)::flip a := by simp [flip]
  have last : flip (y::b) = flip b ++ [-y] := by simp [flip]
  unfold bonds
  rw [eq,first,last,separate_cut,separate_cut]
  simp only [both,bond,List.count_append,List.count_cons,List.count_nil]
  omega

/-- The order-independent motion records both directed forms of every
contact, including multiplicity. -/
theorem conservation {is : List Nat} {es : List Cut}
    (m : Motion blue ds is es vs) :
    (vs.flatMap bonds ++ is.flatMap (fun i => both (atCut blue i))).Perm
      (ds.flatMap bonds ++ es.flatMap both) := by
  induction m with
  | shuffle p => simpa using p.symm.flatMap_right bonds
  | reflect =>
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,bonds,flip_flip]
    exact List.perm_append_comm.append_right _
  | @split ts u z a b i _ edge =>
    apply List.perm_iff_count.mpr
    intro x
    have q : (both (a,b)).Perm (both (atCut blue i)) := by
      rcases edge with eq|eq <;> rw [eq]
      exact rev _
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,
      boundary_count,List.perm_iff_count.mp q]
    omega
  | @join ts u z a b e edge =>
    apply List.perm_iff_count.mpr
    intro x
    have q : (both e).Perm (both (a,b)) := by
      rcases edge with eq|eq <;> rw [eq]
      exact rev _
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,
      boundary_count,List.perm_iff_count.mp q]
    omega
  | seq _ _ h g =>
    apply List.perm_iff_count.mpr
    intro x
    have a := List.perm_iff_count.mp h x
    have b := List.perm_iff_count.mp g x
    simp only [List.flatMap_append,List.count_append] at a b ⊢
    omega
  | record _ a b h =>
    exact ((a.symm.flatMap_right _).append_left _).trans
      (h.trans ((b.flatMap_right _).append_left _))

end BurntLimit.PhaseRows
