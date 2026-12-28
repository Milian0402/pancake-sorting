import rate.LocalTests

/-!
At a double site the incoming cut lies strictly after another live
target cut on the same displayed path. Trace backwards across the
common and installed bonds. The first active input boundary must
therefore carry a live target cut on its facing side.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Batching Ledger Splices Phases Incidences Orientation Tally
open Dependencies Wiring
open scoped Classical

variable {xs ys p : Word} {h i j x y : Nat} {ps : List Piece} {keep : List Nat}
    {past : List Phase} {bad : Nat → Bool} {ds : Paths} {a b c : Int} {e f : Cut}

private inductive Behind (xs : Word) (ds : Paths) : Int → Prop
  | start {a b : Int} (edge : (a,b) ∈ ds.flatMap bonds) (fresh : (a,b) ∉ bonds xs) :
      Behind xs ds b
  | step {a b : Int} (edge : (a,b) ∈ ds.flatMap bonds) (prev : Behind xs ds a) :
      Behind xs ds b

private theorem next {es : Edges} (nd : (labelsOf es).Nodup)
    (l : (a,b) ∈ es) (r : (a,c) ∈ es) : b = c := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨avoid,d⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp l with h|m <;> rcases List.mem_cons.mp r with k|n
    · exact (Prod.mk.inj (h.trans k.symm)).2
    · subst e; exact (avoid (List.mem_map.mpr ⟨_,n,rfl⟩)).elim
    · subst e; exact (avoid (List.mem_map.mpr ⟨_,m,rfl⟩)).elim
    · exact ih d m n

private theorem turn_mem (m : (a,b) ∈ ds.flatMap bonds) : (-b,-a) ∈ ds.flatMap bonds := by
  obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨w,mw,Fragments.swap e⟩

private theorem Behind.back (valid : Valid ds.flatten) (want : (a,b) ∈ ds.flatMap bonds)
    (old : (a,b) ∈ bonds xs) (after : Behind xs ds b) : Behind xs ds a := by
  have nd := (List.nodup_append.mp ((boundary_perm ds).nodup (distinct_faces valid))).1
  cases after with
  | start edge fresh =>
    have eq := Int.neg_inj.mp (next nd (turn_mem want) (turn_mem edge))
    exact (fresh (eq ▸ old)).elim
  | step edge prev =>
    have eq := Int.neg_inj.mp (next nd (turn_mem want) (turn_mem edge))
    exact eq.symm ▸ prev

private theorem push (sub : directed (a::p) ⊆ ds.flatMap bonds)
    (had : Behind xs ds a) (mb : b ∈ a::p) : Behind xs ds b := by
  induction p generalizing a with
  | nil => rwa [List.mem_singleton.mp mb]
  | cons x p ih =>
    rcases List.mem_cons.mp mb with rfl|m
    · exact had
    exact ih (fun _ m => sub (.tail _ m)) (.step (sub (.head _)) had) m

private theorem ordered_run {rank : Int → Nat}
    (ordered : p.Pairwise (fun a b => rank a < rank b)) (sub : directed p ⊆ ds.flatMap bonds)
    (fromEdge : e ∈ directed p) (fresh : e ∉ bonds xs)
    (last : b ∈ p) (lt : rank e.1 < rank b) : Behind xs ds b := by
  induction p with
  | nil => contradiction
  | cons x p ih =>
    cases p with
    | nil => contradiction
    | cons y p =>
      have first : e.1 ∈ x::y::p := by
        have m : ((directed (x::y::p)).map Prod.fst).Sublist (x::y::p) := by
          simpa using Reassembly.all_firsts [x::y::p]
        exact m.mem (List.mem_map_of_mem fromEdge)
      have tail : b ∈ y::p := by
        rcases List.mem_cons.mp last with rfl|h
        · rcases List.mem_cons.mp first with eq|m
          · rw [eq] at lt
            exact (Nat.lt_irrefl _ lt).elim
          · exact (Nat.lt_asymm lt ((List.pairwise_cons.mp ordered).1 _ m)).elim
        · exact h
      have sub' : directed (y::p) ⊆ ds.flatMap bonds := fun _ m => sub (.tail _ m)
      rcases List.mem_cons.mp fromEdge with rfl|m
      · exact push sub' (.start (sub (.head _)) fresh) tail
      exact ih (List.pairwise_cons.mp ordered).2 sub' m tail

private theorem idx_inj {α : Type} [BEq α] [LawfulBEq α] {a b : α} {l : List α}
    (ma : a ∈ l) (mb : b ∈ l) (eq : l.idxOf a = l.idxOf b) : a = b := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    by_cases za : z = a <;> by_cases zb : z = b
    · exact za.symm.trans zb
    · simp [List.idxOf_cons,← za,beq_eq_false_iff_ne.mpr zb] at eq
    · simp [List.idxOf_cons,← zb,beq_eq_false_iff_ne.mpr za] at eq
    · simp only [List.idxOf_cons,beq_eq_false_iff_ne.mpr za,beq_eq_false_iff_ne.mpr zb,
        Bool.cond_false,Nat.succ.injEq] at eq
      exact ih ((List.mem_cons.mp ma).resolve_left (Ne.symm za))
        ((List.mem_cons.mp mb).resolve_left (Ne.symm zb)) eq

private theorem first_mem (m : e ∈ directed p) : e.1 ∈ p := by
  have sub : ((directed p).map Prod.fst).Sublist p := by
    simpa using Reassembly.all_firsts [p]
  exact sub.mem (List.mem_map_of_mem m)

theorem located (cover : Orientation.Covers xs ys past ds) (alive : i ∈ retained xs ys past) :
    let blue := residual ys xs
    let d := Orientation.display blue ds
    let e := oriented ds (atCut blue i)
    e ∉ bonds xs ∧ (ds.flatMap directed)[d.pos i]? = some e ∧
    ∃ p ∈ ds, e ∈ directed p ∧ d.piece i = ds.idxOf p := by
  intro blue d e
  have id : i ∈ ids blue := (List.mem_filter.mp (List.mem_filter.mp alive).1).1
  have has : atCut blue i ∈ blue := by
    have lt := List.mem_range.mp id
    rw [atCut,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
    exact List.getElem_mem lt
  have no : atCut blue i ∉ bonds xs := by simpa using (List.mem_filter.mp has).2
  have act : e ∈ ds.flatMap directed := read_cut cover.valid (cover.live _ alive)
  refine ⟨?_,?_,?_⟩
  · intro yes
    unfold e oriented at yes
    split at yes
    · exact no yes
    · have h : Orientation.turn (Orientation.turn (atCut blue i)) ∈ bonds xs := Fragments.swap yes
      exact no (by simpa using h)
  · change (ds.flatMap directed)[(Orientation.rank blue ds i).getD _]? = some e
    rw [Orientation.rank,if_pos id]
    cases q : (ds.flatMap directed).idxOf? (oriented ds (atCut blue i)) with
    | none => exact (List.idxOf?_eq_none_iff.mp q act).elim
    | some k =>
      obtain ⟨lt,eq,_⟩ := List.idxOf?_eq_some_iff.mp q
      exact List.getElem?_eq_some_iff.mpr ⟨lt,eq⟩
  obtain ⟨p,pm,edge⟩ := List.mem_flatMap.mp act
  refine ⟨p,pm,edge,Reassembly.on_path (e := atCut blue i) cover.valid pm ?_⟩
  have hit : e ∈ bonds p := List.mem_append_left _ edge
  unfold e oriented at hit
  split at hit
  · exact hit
  have t : Orientation.turn (Orientation.turn (atCut blue i)) ∈ bonds p := Fragments.swap hit
  simpa using t

private theorem behind_head (cover : Orientation.Covers xs ys past ds)
    (mi : i ∈ retained xs ys past) (mj : j ∈ retained xs ys past) :
    let blue := residual ys xs
    let d := Orientation.display blue ds
    d.piece i = d.piece j → d.pos j < d.pos i →
    Behind xs ds (-(endpoint blue (headSlot d i))) := by
  intro blue d same lt
  let e := oriented ds (atCut blue j)
  let f := oriented ds (atCut blue i)
  have rhs : -(endpoint blue (headSlot d i)) = f.1 := by
    cases z : front ds (atCut blue i).1 <;>
      simp [endpoint,headSlot,f,d,oriented,Orientation.turn,Orientation.display,z]
  rw [rhs]
  obtain ⟨fresh,fromEdge,p,pm,pe,pl⟩ := located cover mj
  obtain ⟨_,toEdge,q,qm,qf,ql⟩ := located cover mi
  have eq := idx_inj pm qm (pl.symm.trans (same.symm.trans ql))
  subst q
  have strict := Reassembly.strict (Reassembly.nd cover.valid)
  have ordered := List.pairwise_map.mp (strict.sublist (Reassembly.all_firsts ds))
  obtain ⟨u,eu⟩ := List.getElem?_eq_some_iff.mp fromEdge
  obtain ⟨v,fv⟩ := List.getElem?_eq_some_iff.mp toEdge
  have rel := List.pairwise_iff_getElem.mp ordered _ _ u v lt
  rw [eu,fv] at rel
  exact ordered_run (e := e) ((List.pairwise_flatten.mp strict).1 p pm)
    (fun _ m => List.mem_flatMap.mpr ⟨p,pm,List.mem_append_left _ m⟩)
    pe fresh (first_mem qf) rel

private def Linked (xs : Word) (ds : Paths) (a b : Int) :=
  (Behind xs ds b → Behind xs ds a) ∧ (Behind xs ds (-a) → Behind xs ds (-b))

private def Along (xs : Word) (ds : Paths) : Int → Edges → Prop
  | _, [] => True
  | a, e::es => Linked xs ds a e.1 ∧ Along xs ds e.2 es

private theorem along (keep : Cut → Bool) (x : Int) (tail : Word)
    (link : ∀ e ∈ directed (x::tail), keep e = false → Linked xs ds e.1 e.2) :
    Along xs ds x ((directed (x::tail)).filter keep) := by
  induction tail generalizing x with
  | nil => exact True.intro
  | cons y ys ih =>
    have t := ih y (fun e h => link e (.tail _ h))
    rw [directed,List.filter_cons]
    split
    · exact ⟨⟨id,id⟩,t⟩
    rename_i h
    have l := link (x,y) (.head _) (Bool.eq_false_iff.mpr h)
    generalize ((directed (y::ys)).filter keep) = es at t ⊢
    cases es with
    | nil => exact True.intro
    | cons e es => exact ⟨⟨fun z => l.1 (t.1.1 z),fun z => t.1.2 (l.2 z)⟩,t.2⟩

private theorem neighbors {es : Edges} (path : Along xs ds a es)
    (u : es[i]? = some e) (w : es[i+1]? = some f) : Linked xs ds e.2 f.1 := by
  induction es generalizing i a with
  | nil => simp at u
  | cons g es ih =>
    cases i with
    | zero =>
      have eq : g = e := Option.some.inj u
      subst g
      cases es with
      | nil => simp at w
      | cons q qs =>
        have eq : q = f := Option.some.inj w
        subst q
        exact path.2.1
    | succ i => exact ih path.2 u w

private theorem contracted (cover : Orientation.Covers xs ys past ds)
    (u : (active xs ys past)[i]? = some e)
    (w : (active xs ys past)[i+1]? = some f) : Linked xs ds e.2 f.1 := by
  simp only [active,residual,List.filter_filter] at u w
  cases xs with
  | nil => simp [directed] at u
  | cons x tail =>
    apply neighbors (along _ x tail _) u w
    intro g hg bad
    have old : g ∈ bonds (x::tail) := List.mem_append_left _ hg
    have hit : g ∈ ds.flatMap bonds := by
      by_cases c : g ∈ bonds ys
      · exact cover.common _ hg c
      have m : g ∈ installed (x::tail) ys past := by simpa [c] using bad
      exact cover.added _ m
    exact ⟨Behind.back cover.valid hit old,
      Behind.back cover.valid (turn_mem hit) (Fragments.swap old)⟩

private theorem lookup_at (vx : Valid xs) (vy : Valid ys)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)
    (port : a ∈ labelsOf (both (active xs ys past)))
    (after : Behind xs (Reassembly.target xs ys past) a) :
    ∃ s, lookup (residual ys xs) (retained xs ys past) a = some s := by
  obtain ⟨run,count⟩ := Reassembly.realized vy ok.trace
  have inv := Tally.after_phases vx vy ok.trace run count
  have dis := ((face_inventory xs).symm.nodup (distinct_faces vx))
  have red := (red_inventory vx vy ok).map (fun e => -e.1)
  rw [List.map_append] at red
  have apart := (List.nodup_append.mp (red.nodup (List.nodup_append.mp dis).2.1)).2.2
  obtain ⟨k,occ⟩ : ∃ k, (k,a) ∈ (Reassembly.target xs ys past).flatMap bonds := by
    cases after with
    | start edge _ => exact ⟨_,edge⟩
    | step edge _ => exact ⟨_,edge⟩
  rcases List.mem_append.mp (inv.subset (turn_mem occ)) with static|live
  · exact (apart _ (List.mem_map_of_mem static) _ port (Int.neg_neg _)).elim
  obtain ⟨edge,m,side⟩ := List.mem_flatMap.mp live
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
  have face : ∃ r, endpoint (residual ys xs) (j,r) = a := by
    rcases List.mem_cons.mp side with eq|other
    · exact ⟨false,by simp [endpoint,← (Prod.mk.inj eq).1]⟩
    have eq := List.mem_singleton.mp other
    have same := (Prod.mk.inj eq).1
    exact ⟨true,(Int.neg_inj.mp same).symm⟩
  obtain ⟨r,eq⟩ := face
  have inside : retained xs ys past ⊆ ids (residual ys xs) :=
    fun _ m => (List.mem_filter.mp (List.mem_filter.mp m).1).1
  refine ⟨(j,r),?_⟩
  rw [← eq]
  exact lookup_complete (List.nodup_append.mp (unique_ports vy xs)).2.1 inside mj

variable {d : Display} {s t : Slot} {r : Bool}

theorem sideAt :
    siteAt (input xs ys past d) x = (Dependencies.side xs ys past x false).toList ++
      (Dependencies.side xs ys past x true).toList := by
  simp only [siteAt,input,sites,List.getElem?_map,Dependencies.side]
  cases (active xs ys past)[x]? with
  | none => rfl
  | some e =>
    simp [site,ports,List.filterMap_cons]
    cases lookup (residual ys xs) (retained xs ys past) (-e.1) <;>
      cases lookup (residual ys xs) (retained xs ys past) e.2 <;> rfl

theorem role (h : joint d s t) :
    onRight d s false = false ∧ onRight d t false = true := by
  constructor
  · rw [h.1]; simp [headSlot,onRight]
  · rw [h.2.1]; simp [tailSlot,onRight]

theorem tail_direction (good : normal d (siteAt (input xs ys past d) x))
    (seen : Dependencies.side xs ys past x r = some s) (tail : onRight d s false = true) :
    Has (input xs ys past d) x ∧ direction xs ys past d x = r := by
  have eq : tailSlot d s.1 = s := by
    obtain ⟨i,a⟩ := s
    cases a <;> cases e : d.reversed i <;> simp [onRight,tailSlot,e] at tail ⊢
  constructor
  · refine ⟨s.1,at_iff.mpr ?_⟩
    change tailSlot d _ ∈ _
    rw [eq,sideAt]
    cases r <;> simp [seen]
  cases r
  · unfold direction
    cases other : Dependencies.side xs ys past x true with
    | none => rfl
    | some t =>
      have pair := good s t (by rw [sideAt,seen,other];rfl)
      cases pair with
      | inl l => exact Bool.noConfusion (tail.symm.trans (role l).1)
      | inr l => exact (role l).1
  · simp [direction,seen,tail]

theorem double_data (good : normal d (siteAt (input xs ys past d) x))
    (head : At (input xs ys past d) x (headSlot d i))
    (tail : At (input xs ys past d) x (tailSlot d j)) :
    Dependencies.side xs ys past x (!(direction xs ys past d x)) = some (headSlot d i) ∧
    Dependencies.side xs ys past x (direction xs ys past d x) = some (tailSlot d j) ∧
    d.piece i = d.piece j ∧ d.pos j < d.pos i := by
  have ne : headSlot d i ≠ tailSlot d j := by
    simp [headSlot,tailSlot]
    intro eq
    simp [eq]
  have no (h : joint d (tailSlot d j) (headSlot d i)) : False := by
    have := (role h).1
    simp [tailSlot,onRight] at this
  rcases side_of_slot head with a|a <;> rcases side_of_slot tail with b|b
  · exact (ne (Option.some.inj (a.symm.trans b))).elim
  · have pair := (good _ _ (by rw [sideAt,b,a]; rfl)).resolve_left no
    have dir : direction xs ys past d x = false := by simp [direction,a,onRight,headSlot]
    rw [dir]
    exact ⟨a,b,pair.2.2⟩
  · have pair := (good _ _ (by rw [sideAt,a,b]; rfl)).resolve_right no
    have dir : direction xs ys past d x = true := by simp [direction,b,onRight,tailSlot]
    rw [dir]
    exact ⟨a,b,pair.2.2⟩
  · exact (ne (Option.some.inj (a.symm.trans b))).elim

theorem side_live (m : Dependencies.side xs ys past x r = some s) :
    s.1 ∈ retained xs ys past := by
  obtain ⟨e,_,h⟩ := Option.bind_eq_some_iff.mp m
  exact (lookup_sound h).1

private theorem fit_bound (f : Fit ps x 2) : x+1 < ps.flatten.length := by
  induction ps generalizing x with
  | nil => contradiction
  | cons p ps ih =>
    rw [Fit] at f
    rw [List.flatten_cons,List.length_append]
    split at f
    · omega
    · have := ih f
      omega

/-- The active neighbor on the head side of a real double site carries
a tail facing back across the intervening contracted block. -/
theorem head_neighbor (vx : Valid xs) (vy : Valid ys)
    (_labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep) {x y : Nat} :
    let d := Reassembly.readout xs ys past
    let b := input xs ys past d
    let right := direction xs ys past d
    normal d (siteAt b x) → normal d (siteAt b y) → Has b x → Head b x →
    ((right x = true ∧ x = y+1 ∧ Fit ps y 2) ∨ (right x = false ∧ y = x+1 ∧ Fit ps x 2)) →
    Has b y ∧ right x = right y := by
  intro d b right nx ny has head near
  obtain ⟨i,hi⟩ := head
  obtain ⟨j,hj⟩ := has
  obtain ⟨left,tail,same,lt⟩ := double_data nx hi hj
  have cov := (Reassembly.realized vy ok.trace).1.covers vy ok.trace
  have path := behind_head (i := i) (j := j) cov (side_live left) (side_live tail) same lt
  have coherence := Reassembly.coherent vy ok.trace ps
  have get {k : Nat} (fit : Fit ps k 2) :
      ∃ e f, (active xs ys past)[k]? = some e ∧ (active xs ys past)[k+1]? = some f := by
    have cap := fit_bound fit
    rw [ok.partition,sites,List.length_map] at cap
    exact ⟨_,_,List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem cap⟩
  have yes {c : Bool} (ne : c ≠ false) : c = true := by cases c <;> first | rfl | exact (ne rfl).elim
  have headRole : onRight d (headSlot d i) false = false := by simp [onRight,headSlot]
  change Dependencies.side xs ys past x (!(right x)) = some (headSlot d i) at left
  rcases near with ⟨dir,rfl,fit⟩ | ⟨dir,rfl,fit⟩
  · obtain ⟨e,f,he,hf⟩ := get fit
    rw [dir,Bool.not_true] at left
    have seen := left
    simp only [Dependencies.side,hf,Option.bind_some,Bool.false_eq_true,if_false] at seen
    change Behind xs _ (-(endpoint _ (headSlot d i))) at path
    rw [(lookup_sound seen).2,Int.neg_neg] at path
    have port : e.2 ∈ labelsOf (both (active xs ys past)) :=
      List.mem_map.mpr ⟨(-e.2,-e.1),List.mem_flatMap.mpr
        ⟨_,List.mem_of_getElem? he,.tail _ (.head _)⟩,Int.neg_neg _⟩
    obtain ⟨s,ms⟩ := lookup_at vx vy ok port ((contracted cov he hf).1 path)
    have side : Dependencies.side xs ys past y true = some s := by simp [Dependencies.side,he,ms]
    have role : onRight d s false = true :=
      yes (fun eq => coherence _ _ _ fit side left (eq.trans headRole.symm))
    obtain ⟨has,back⟩ := tail_direction ny side role
    exact ⟨has,dir.trans back.symm⟩
  · obtain ⟨e,f,he,hf⟩ := get fit
    rw [dir,Bool.not_false] at left
    have seen := left
    simp only [Dependencies.side,he,Option.bind_some,if_true] at seen
    change Behind xs _ (-(endpoint _ (headSlot d i))) at path
    rw [(lookup_sound seen).2] at path
    have port : -f.1 ∈ labelsOf (both (active xs ys past)) :=
      List.mem_map.mpr ⟨f,List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? hf,.head _⟩,rfl⟩
    obtain ⟨s,ms⟩ := lookup_at vx vy ok port ((contracted cov he hf).2 path)
    have side : Dependencies.side xs ys past (x+1) false = some s := by
      simp [Dependencies.side,hf,ms]
    have role : onRight d s false = true :=
      yes (fun eq => coherence _ _ _ fit left side (headRole.trans eq.symm))
    obtain ⟨has,back⟩ := tail_direction ny side role
    exact ⟨has,dir.trans back.symm⟩

end BurntLimit.Rate.Input
