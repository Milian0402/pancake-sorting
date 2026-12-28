import rate.BlockPlay

/-!
Two cuts in one piece can be marked even if their inner flanks are the
same item. The middle word needs only its first and last item, and may
therefore be a singleton. The positions of both marks can be recovered
from the inventory of bonds.
-/
namespace BurntLimit.Rate.Mounting
open Centers.Projection Batching Batching.Token Splices Incidences BandCode

variable {out : Int → Int} {x y p q : Int} {w : Word} {ps : Chain}

/-- In the order of the signed display, cut p comes before cut q. -/
def PairOn (out : Int → Int) (w : Word) (p q : Int) : Prop :=
  ∃ l mid r : Word, w = l ++ mid ++ r ∧
    (flip l).head? = some (-out p) ∧ mid.head? = some (-out (-p)) ∧
    (flip mid).head? = some (-out q) ∧ r.head? = some (-out (-q))

theorem PairOn.reverse (ord : PairOn out w p q) : PairOn out (flip w) (-q) (-p) := by
  obtain ⟨l,mid,r,rfl,left,a,b,right⟩ := ord
  exact ⟨flip r,flip mid,flip l,by simp [flip_append,List.append_assoc],
    by simpa [flip_flip] using right,by simpa using b,by simpa [flip_flip] using a,by simpa using left⟩

private def items (w : Word) := w.map item

@[simp] private theorem items_marks (w : Word) : marks (items w) = [] := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp] private theorem items_gaps (w : Word) : gaps (items w) = [] := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp] private theorem items_read (f : Int → Word) (w : Word) : read f (items w) = w := by
  induction w with
  | nil => rfl
  | cons i _ ih => exact congrArg (List.cons i) ih

@[simp] private theorem items_over (w : Word) : over (items w) = items (flip w) := by
  simp [items,over,flip,List.map_reverse,Function.comp_def,invert]

private theorem safe_cut {t : Tape} (s : Safe out t) (u : Word)
    (head : t.head? = some (item (-out (-p)))) :
    Safe out (items u ++ mark p :: t) := by
  induction u with
  | nil =>
    rintro (_|⟨a,l⟩) i r e
    · simp [items] at e
      rw [← e.1,← e.2]
      exact head
    · exact s _ _ _ (List.cons.inj e).2
  | cons a u ih =>
    rintro (_|⟨b,l⟩) i r e
    · simp [items] at e
    · exact ih _ _ _ (List.cons.inj e).2

private def pairTape (l mid r : Word) (p q : Int) :=
  items l ++ mark p :: (items mid ++ mark q :: items r)

private theorem script_safe {mid r : Word} (l : Word)
    (start : mid.head? = some (-out (-p))) (finish : r.head? = some (-out (-q))) :
    Safe out (pairTape l mid r p q) := by
  refine safe_cut (safe_cut (flanked_quiet (items_marks r)).1 mid ?_) l ?_
  · simpa [items] using congrArg (Option.map item) finish
  · obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp start
    rfl

theorem PairOn.band (ord : PairOn out w p q) :
    ∃ b : Band, b.word = w ∧ marks b.tokens = [p,q] ∧ Flanked out b.tokens := by
  obtain ⟨l,mid,r,rfl,left,a,b,right⟩ := ord
  let t := pairTape l mid r p q
  have inv : over t = pairTape (flip r) (flip mid) (flip l) (-q) (-p) := by
    simp [t,pairTape,invert]
  have no : gaps t = [] := by
    have skip (x : Int) (u) : gaps (mark x :: u) = gaps u := rfl
    simp [t,pairTape,skip]
  refine ⟨⟨t,no⟩,?_,?_,script_safe l a right,?_⟩
  · change read _ t = _
    simp [t,pairTape]
  · have see (x : Int) (u) : marks (mark x :: u) = x :: marks u := rfl
    change marks t = _
    simp [t,pairTape,see]
  · change Safe out (over t)
    rw [inv]
    exact script_safe _ (by simpa using b) (by simpa using left)

theorem PairOn.shows (ord : PairOn out w p q) (whole : blockKey w ∈ ps.map blockKey)
    (clean : x.natAbs ≠ y.natAbs) (play : Plays [x,y] [p,q]) :
    ∃ bs, Shows out [x,y] ps bs := by
  obtain ⟨b,eq,mk,safe⟩ := ord.band
  refine ⟨[b],⟨by simp,by simp [clean],?_,flanked_display.mpr ?_,?_⟩,
    Band.word,fun _ _ => ⟨[],[],by simp⟩,by simp,?_⟩
  · intro c mc
    rw [List.mem_singleton.mp mc,mk]
    simp
  · intro c mc
    rwa [List.mem_singleton.mp mc]
  · change Plays _ (marks (b.tokens ++ display []))
    rw [marks_append,mk]
    exact play
  · simpa [eq] using whole

theorem PairOn.fits (ord : PairOn out w p q) (whole : blockKey w ∈ ps.map blockKey)
    (clean : x.natAbs ≠ y.natAbs) (play : Fits [x,y] [p,q]) :
    ∃ bs, Shows out [x,y] ps bs := by
  obtain ⟨l,r,h⟩ := play
  have no {m : Word} (a : Plays [x,y] (l ++ m ++ r)) (two : m.length = 2) :
      l = [] ∧ r = [] := by
    have e := a.marks.length_eq
    simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at e
    exact ⟨List.eq_nil_of_length_eq_zero (by omega),List.eq_nil_of_length_eq_zero (by omega)⟩
  rcases h with direct|turned
  · obtain ⟨rfl,rfl⟩ := no direct rfl
    exact ord.shows whole clean direct
  · obtain ⟨rfl,rfl⟩ := no turned rfl
    exact ord.reverse.shows (by rw [blockKey_flip];exact whole) clean turned

private theorem at_cut (edge : (out p,-out (-p)) ∈ directed w) :
    ∃ l r, w = l ++ out p :: -out (-p) :: r := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    cases w with
    | nil => contradiction
    | cons j w =>
      rcases List.mem_cons.mp edge with h|m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨[],w,rfl⟩
      obtain ⟨l,r,eq⟩ := ih m
      exact ⟨i::l,r,by rw [eq];rfl⟩

theorem pair_order (first : (out p,-out (-p)) ∈ directed w)
    (second : (out q,-out (-q)) ∈ directed w) (ne : out p ≠ out q) :
    PairOn out w p q ∨ PairOn out w q p := by
  have before {p q : Int} {l r u v : Word}
      (second : w = u ++ out q :: -out (-q) :: v)
      (ne : out p ≠ out q)
      (sub : ∃ t, u = l ++ t ∧
        out p :: -out (-p) :: r = t ++ out q :: -out (-q) :: v) : PairOn out w p q := by
    obtain ⟨t,rfl,eq⟩ := sub
    cases t with
    | nil => exact False.elim (ne (List.cons.inj eq).1)
    | cons z t =>
      obtain ⟨e,rest⟩ := List.cons.inj eq
      subst z
      refine ⟨l ++ [out p],t ++ [out q],-out (-q) :: v,by simp [second],
        by simp [flip],?_,by simp [flip],rfl⟩
      cases t <;> exact congrArg some (List.cons.inj rest).1.symm
  obtain ⟨l,r,h⟩ := at_cut first
  obtain ⟨u,v,k⟩ := at_cut second
  rcases List.append_eq_append_iff.mp (h.symm.trans k) with sub|sub
  · exact .inl (before k ne sub)
  · exact .inr (before h ne.symm sub)

private theorem displayed_cut (hit : (out x,-out (-x)) ∈ bonds w) :
    ∃ p : Int, p.natAbs = x.natAbs ∧ (out p,-out (-p)) ∈ directed w := by
  rcases List.mem_append.mp hit with forward|back
  · exact ⟨x,rfl,forward⟩
  · exact ⟨-x,Int.natAbs_neg _,by simpa [flip_flip] using Fragments.rev_mem back⟩

private theorem slot {x p : Int} (same : p.natAbs = x.natAbs) (out : Int → Int) :
    -out p ∈ labelsOf (bond (out x) (-out (-x))) := by
  rcases Int.natAbs_eq_natAbs_iff.mp same with rfl|rfl <;> simp [labelsOf,bond]

/-- Orient the piece so the mark for x is first. Both marks may
independently carry a minus sign. -/
theorem pair_on_bonds (nd : (labelsOf (openings out [x,y])).Nodup)
    (first : (out x,-out (-x)) ∈ bonds w) (second : (out y,-out (-y)) ∈ bonds w) :
    ∃ p q : Int, p.natAbs = x.natAbs ∧ q.natAbs = y.natAbs ∧
      (PairOn out w p q ∨ PairOn out (flip w) p q) := by
  obtain ⟨p,hp,e⟩ := displayed_cut first
  obtain ⟨q,hq,f⟩ := displayed_cut second
  rw [openings,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    labelsOf,List.map_append] at nd
  have ne : out p ≠ out q := fun eq => (List.nodup_append.mp nd).2.2
    _ (slot hp out) _ (slot hq out) (congrArg Neg.neg eq)
  rcases pair_order e f ne with m|m
  · exact ⟨p,q,hp,hq,.inl m⟩
  · exact ⟨-p,-q,by simpa using hp,by simpa using hq,.inr m.reverse⟩

theorem shows_pair (whole : blockKey w ∈ ps.map blockKey)
    (nd : (labelsOf (openings out [x,y])).Nodup)
    (first : (out x,-out (-x)) ∈ bonds w) (second : (out y,-out (-y)) ∈ bonds w)
    (play : ∀ p q : Int, p.natAbs = x.natAbs → q.natAbs = y.natAbs →
      (PairOn out w p q ∨ PairOn out (flip w) p q) → Fits [x,y] [p,q]) :
    ∃ bs, Shows out [x,y] ps bs := by
  obtain ⟨p,q,hp,hq,ord⟩ := pair_on_bonds nd first second
  have clean : x.natAbs ≠ y.natAbs := by
    rw [openings,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      labelsOf,List.map_append] at nd
    exact fun eq => (List.nodup_append.mp nd).2.2 _ (slot (x := x) rfl out) _ (slot eq out) rfl
  have fits := play p q hp hq ord
  rcases ord with a|a
  · exact a.fits whole clean fits
  · exact a.fits (by rw [blockKey_flip];exact whole) clean fits

end BurntLimit.Rate.Mounting
