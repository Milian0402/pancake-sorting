import rate.BandGroups

/-!
Physical gaps insulate the flanks of each band. Arbitrary words can be
attached to either end of each band independently without changing the
playable visit order, the grouping code or the resulting gap action.
-/
namespace BurntLimit.Rate.BandCode
open Centers.Projection Batching Batching.Token

variable {row : Word} {bs cs : List Band} {out : Int → Int} {t u : Tape}

private theorem safe_append (a : Safe out t) (b : Safe out u) : Safe out (t ++ u) := by
  intro p x s eq
  rcases List.append_eq_append_iff.mp eq with ⟨z,rfl,rfl⟩ | ⟨z,rfl,e⟩
  · exact b z x s rfl
  · cases z with
    | nil => exact b [] x s e.symm
    | cons i z =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      simp [List.head?_append,a p x z rfl]

theorem flanked_append (a : Flanked out t) (b : Flanked out u) :
    Flanked out (t ++ u) := by
  exact ⟨safe_append a.1 b.1,by rw [over_append]; exact safe_append b.2 a.2⟩

private theorem quiet (e : marks t = []) : Safe out t := by
  intro p x s eq
  rw [eq,marks_append] at e
  change marks p ++ x :: marks s = [] at e
  simp at e

theorem flanked_quiet (e : marks t = []) : Flanked out t :=
  ⟨quiet e,quiet (by rw [marks_over,e]; rfl)⟩

private theorem safe_split {i : Int} (a : Safe out (t ++ gap i :: u)) :
    Safe out t ∧ Safe out u := by
  constructor
  · intro p x s eq
    subst t
    have e := a p x (s ++ gap i :: u) (by simp)
    cases s with
    | nil => simp at e
    | cons => exact e
  · intro p x s eq
    exact a (t ++ gap i :: p) x s (by simp [eq])

theorem flanked_gap {i : Int} :
    Flanked out (t ++ gap i :: u) ↔ Flanked out t ∧ Flanked out u := by
  constructor
  · rintro ⟨f,b⟩
    rw [show over (t ++ gap i :: u) = over u ++ gap (-i) :: over t by simp [invert]] at b
    obtain ⟨ft,fu⟩ := safe_split f
    obtain ⟨bu,bt⟩ := safe_split b
    exact ⟨⟨ft,bt⟩,⟨fu,bu⟩⟩
  · rintro ⟨f,b⟩
    exact flanked_append f (flanked_append (t := [gap i]) (flanked_quiet rfl) b)

private theorem flanked_start {i : Int} :
    Flanked out (gap i :: t) ↔ Flanked out t := by
  have none : Flanked out [] := flanked_quiet rfl
  exact (flanked_gap (t := [])).trans (and_iff_right none)

theorem flanked_display :
    Flanked out (display bs) ↔ ∀ b ∈ bs, Flanked out b.tokens := by
  induction bs with
  | nil => exact iff_of_true (flanked_quiet rfl) (by simp)
  | cons b bs ih =>
    obtain ⟨i,t,e⟩ : ∃ i t, display bs = gap i :: t := by
      cases bs <;> exact ⟨_,_,rfl⟩
    rw [display,flanked_start,e,flanked_gap,← flanked_start (i := i) (t := t),← e,ih]
    simp

private theorem marks_display (bs : List Band) :
    marks (display bs) = (bs.map (fun b => marks b.tokens)).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change marks (b.tokens ++ display bs) = _
    rw [marks_append,ih,List.map_cons,List.flatten_cons]

/-- Changing material within a band is allowed whenever both flanks of
each retained mark remain valid and the list of signed marks agrees. -/
theorem Working.replace (w : Working out row bs)
    (same : bs.map (fun b => marks b.tokens) = cs.map (fun b => marks b.tokens))
    (safe : ∀ c ∈ cs, Flanked out c.tokens) :
    Working out row cs ∧ pack row bs = pack row cs := by
  refine ⟨⟨w.live,w.clean,?_,flanked_display.mpr safe,?_⟩,?_⟩
  · intro c m
    have n : marks c.tokens ∈ bs.map (fun b => marks b.tokens) := by
      rw [same]
      exact List.mem_map.mpr ⟨_,m,rfl⟩
    obtain ⟨b,mb,e⟩ := List.mem_map.mp n
    exact e ▸ w.used b mb
  · have old := w.play
    rw [marks_display,same,← marks_display] at old
    exact old
  · simpa only [pack,List.flatMap_map,Function.comp_def] using
      congrArg (List.flatMap (entries row)) same

private theorem plain_marks (xs : Word) : marks (xs.map item) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem plain_gaps (xs : Word) : gaps (xs.map item) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem plain_read (fill : Int → Word) (xs : Word) : read fill (xs.map item) = xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons x) ih

def pad (b : Band) (l r : Word) : Band :=
  ⟨l.map item ++ b.tokens ++ r.map item,by simp [plain_gaps,b.closed]⟩

@[simp] theorem pad_word (b : Band) (l r : Word) :
    (pad b l r).word = l ++ b.word ++ r := by
  simp [pad,Band.word,plain_read]

@[simp] theorem pad_marks (b : Band) (l r : Word) :
    marks (pad b l r).tokens = marks b.tokens := by
  simp [pad,plain_marks]

theorem pad_flanked {b : Band} (f : Flanked out b.tokens) (l r : Word) :
    Flanked out (pad b l r).tokens :=
  flanked_append (flanked_append (flanked_quiet (plain_marks l)) f)
    (flanked_quiet (plain_marks r))

/-- Each occurrence gets its own choice of left and right padding. -/
inductive Extension : List Band → List Band → Prop
  | nil : Extension [] []
  | cons {b : Band} {bs cs : List Band} (l r : Word) (tail : Extension bs cs) :
      Extension (b :: bs) (pad b l r :: cs)

theorem Extension.of_map (bs : List Band) (l r : Band → Word) :
    Extension bs (bs.map (fun b => pad b (l b) (r b))) := by
  induction bs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons _ _ ih

theorem Extension.marks_eq (e : Extension bs cs) :
    bs.map (fun b => marks b.tokens) = cs.map (fun b => marks b.tokens) := by
  induction e with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.map_cons,pad_marks,ih]

theorem Extension.safe (e : Extension bs cs) (safe : ∀ b ∈ bs, Flanked out b.tokens) :
    ∀ c ∈ cs, Flanked out c.tokens := by
  induction e with
  | nil => exact safe
  | cons l r _ ih =>
    intro c m
    rcases List.mem_cons.mp m with rfl | m
    · exact pad_flanked (safe _ (.head _)) l r
    · exact ih (fun b mb => safe _ (.tail _ mb)) c m

theorem Working.extend (w : Working out row bs) (e : Extension bs cs) :
    Working out row cs ∧ pack row bs = pack row cs :=
  w.replace e.marks_eq (e.safe (flanked_display.mp w.safe))

theorem Working.extend_run (w : Working out row bs) (e : Extension bs cs)
    (a : Run out row (display bs) t) :
    ∃ u, Run out row (display cs) u ∧ gaps t = gaps u := by
  obtain ⟨v,same⟩ := w.extend e
  obtain ⟨u,b⟩ := run v.safe v.play
  exact ⟨u,b,(w.action v a b same).2⟩

end BurntLimit.Rate.BandCode
