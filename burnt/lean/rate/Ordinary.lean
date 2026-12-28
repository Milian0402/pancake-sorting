import rate.DoubleSite

/-!
The endpoints facing each other across a contracted block occur in
physical path order. If a sender and a head meet there, the sender
has the smaller reference position. Selected paths decrease further,
so ordinary dependencies strictly decrease the terminal rank.
-/
namespace BurntLimit.Rate.Input
open Centers.Projection Ledger Phases Incidences Orientation
open Dependencies Wiring
open scoped Classical

variable {xs ys p : Word} {h i j x y z u n : Nat} {ps : List Piece} {keep : List Nat}
    {past : List Phase} {bad : Nat → Bool} {ds : Paths} {a b c : Int} {e f : Cut}

private theorem strict_order {rank : Int → Nat}
    (ordered : p.Pairwise (fun a b => rank a < rank b)) (hit : (a,b) ∈ directed p) :
    rank a < rank b := by
  induction p with
  | nil => contradiction
  | cons x p ih =>
    cases p with
    | nil => contradiction
    | cons y p =>
      rcases List.mem_cons.mp hit with eq|m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact (List.pairwise_cons.mp ordered).1 _ (.head _)
      · exact ih (List.pairwise_cons.mp ordered).2 m

private theorem bond_order (valid : Valid ds.flatten) (hit : (a,b) ∈ ds.flatMap bonds) :
    ds.flatten.idxOf a ≤ ds.flatten.idxOf b := by
  have observed : oriented ds (a,b) ∈ ds.flatMap directed := read_cut valid hit
  have strict := Reassembly.strict (Reassembly.nd valid)
  unfold oriented at observed
  split at observed
  · obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp observed
    exact Nat.le_of_lt (strict_order ((List.pairwise_flatten.mp strict).1 w mw) e)
  · obtain ⟨w,mw,e⟩ := List.mem_flatMap.mp observed
    have le : ds.flatten.idxOf (-b) < ds.flatten.idxOf (-a) :=
      strict_order ((List.pairwise_flatten.mp strict).1 w mw) e
    have no : b ∉ ds.flatten := by
      intro yes
      rw [List.idxOf_eq_length (Reassembly.separate valid yes)] at le
      exact Nat.not_lt_of_ge List.idxOf_le_length le
    rw [List.idxOf_eq_length no]
    exact List.idxOf_le_length

private inductive Ahead (xs : Word) (ds : Paths) : Int → Prop
  | start {a b : Int} (edge : (a,b) ∈ ds.flatMap bonds) (fresh : (a,b) ∉ bonds xs) :
      Ahead xs ds a
  | step {a b : Int} (edge : (a,b) ∈ ds.flatMap bonds) (rest : Ahead xs ds b) :
      Ahead xs ds a

private theorem Ahead.pass (valid : Valid ds.flatten) (hit : (a,b) ∈ ds.flatMap bonds)
    (old : (a,b) ∈ bonds xs) (after : Ahead xs ds a) : Ahead xs ds b := by
  have nd := (List.nodup_append.mp ((boundary_perm ds).nodup (distinct_faces valid))).1
  cases after with
  | start edge fresh =>
    have same := Tiles.Orbit.inject_names nd hit edge rfl
    exact (fresh (same ▸ old)).elim
  | step edge rest =>
    have same := Tiles.Orbit.inject_names nd hit edge rfl
    exact (Prod.mk.inj same).2.symm ▸ rest

private structure Ordered (xs : Word) (ds : Paths) (a b : Int) : Prop where
  forward : ds.flatten.idxOf a ≤ ds.flatten.idxOf b
  backward : ds.flatten.idxOf (-b) ≤ ds.flatten.idxOf (-a)
  right : Ahead xs ds a → Ahead xs ds b
  left : Ahead xs ds (-b) → Ahead xs ds (-a)

private def Span (xs : Word) (ds : Paths) : Int → Edges → Prop
  | _, [] => True
  | a, e::es => Ordered xs ds a e.1 ∧ Span xs ds e.2 es

private theorem path_order (keep : Cut → Bool) (x : Int) (tail : Word)
    (link : ∀ e ∈ directed (x::tail), keep e = false → Ordered xs ds e.1 e.2) :
    Span xs ds x ((directed (x::tail)).filter keep) := by
  induction tail generalizing x with
  | nil => exact True.intro
  | cons y ys ih =>
    have t := ih y (fun e h => link e (.tail _ h))
    rw [directed,List.filter_cons]
    split
    · exact ⟨⟨Nat.le_refl _,Nat.le_refl _,id,id⟩,t⟩
    rename_i h
    have l := link (x,y) (.head _) (Bool.eq_false_iff.mpr h)
    generalize ((directed (y::ys)).filter keep) = es at t ⊢
    cases es with
    | nil => exact True.intro
    | cons e es => exact ⟨⟨Nat.le_trans l.1 t.1.1,Nat.le_trans t.1.2 l.2,
        fun z => t.1.right (l.right z),fun z => l.left (t.1.left z)⟩,t.2⟩

private theorem next_order {es : Edges} (path : Span xs ds a es)
    (u : es[i]? = some e) (w : es[i+1]? = some f) : Ordered xs ds e.2 f.1 := by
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

private theorem contracted_order (cover : Orientation.Covers xs ys past ds)
    (u : (active xs ys past)[i]? = some e)
    (w : (active xs ys past)[i+1]? = some f) : Ordered xs ds e.2 f.1 := by
  simp only [active,residual,List.filter_filter] at u w
  cases xs with
  | nil => simp [directed] at u
  | cons x tail =>
    apply next_order (path_order _ x tail _) u w
    intro g hg bad
    have hit : g ∈ ds.flatMap bonds := by
      by_cases c : g ∈ bonds ys
      · exact cover.common _ hg c
      have m : g ∈ installed (x::tail) ys past := by simpa [c] using bad
      exact cover.added _ m
    obtain ⟨p,pm,edge⟩ := List.mem_flatMap.mp hit
    have rev : (-g.2,-g.1) ∈ ds.flatMap bonds :=
      List.mem_flatMap.mpr ⟨p,pm,Fragments.swap edge⟩
    have old : g ∈ bonds (x::tail) := List.mem_append_left _ hg
    exact ⟨bond_order cover.valid hit,bond_order cover.valid rev,
      Ahead.pass cover.valid hit old,Ahead.pass cover.valid rev (Fragments.swap old)⟩

private theorem earlier (cover : Orientation.Covers xs ys past ds)
    (mi : i ∈ retained xs ys past) (mj : j ∈ retained xs ys past) :
    let blue := residual ys xs
    let d := Orientation.display blue ds
    ds.flatten.idxOf (endpoint blue (tailSlot d i)) ≤
      ds.flatten.idxOf (-(endpoint blue (headSlot d j))) → d.pos i < d.pos j := by
  intro blue d le
  let e := oriented ds (atCut blue i)
  let f := oriented ds (atCut blue j)
  have tail : endpoint blue (tailSlot d i) = e.2 := by
    cases z : front ds (atCut blue i).1 <;>
      simp [endpoint,tailSlot,e,d,oriented,Orientation.turn,Orientation.display,z]
  have head : -(endpoint blue (headSlot d j)) = f.1 := by
    cases z : front ds (atCut blue j).1 <;>
      simp [endpoint,headSlot,f,d,oriented,Orientation.turn,Orientation.display,z]
  rw [tail,head] at le
  obtain ⟨_,pe,p,pm,edge,_⟩ := located cover mi
  obtain ⟨_,pf,_⟩ := located cover mj
  have strict := Reassembly.strict (Reassembly.nd cover.valid)
  have child : ds.flatten.idxOf e.1 < ds.flatten.idxOf e.2 :=
    strict_order ((List.pairwise_flatten.mp strict).1 p pm) edge
  have lt := Nat.lt_of_lt_of_le child le
  have ordered := List.pairwise_map.mp (strict.sublist (Reassembly.all_firsts ds))
  obtain ⟨u,eu⟩ := List.getElem?_eq_some_iff.mp pe
  obtain ⟨v,fv⟩ := List.getElem?_eq_some_iff.mp pf
  by_cases forward : d.pos i < d.pos j
  · exact forward
  by_cases eq : d.pos i = d.pos j
  · have same : e = f := Option.some.inj (pe.symm.trans (eq.symm ▸ pf))
    exact (Nat.lt_irrefl _ (same ▸ lt : ds.flatten.idxOf f.1 < ds.flatten.idxOf f.1)).elim
  have rel := List.pairwise_iff_getElem.mp ordered _ _ v u
    (show d.pos j < d.pos i by omega)
  rw [eu,fv] at rel
  exact (Nat.lt_asymm lt rel).elim

theorem ordinary (_vx : Valid xs) (vy : Valid ys)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)
    {x z i j : Nat} :
    let d := Reassembly.readout xs ys past
    let right := direction xs ys past d
    Faces ps right x z →
    Dependencies.side xs ys past x (right x) = some (tailSlot d i) →
    Dependencies.side xs ys past z (!(right x)) = some (headSlot d j) →
    d.pos i < d.pos j := by
  intro d right face send receive
  have cov := (Reassembly.realized vy ok.trace).1.covers vy ok.trace
  apply earlier (i := i) (j := j) cov (side_live send) (side_live receive)
  change _ ≤ (Reassembly.target xs ys past).flatten.idxOf
    (-(endpoint (residual ys xs) (headSlot d j)))
  unfold Dependencies.side at send receive
  obtain ⟨e,he,se⟩ := Option.bind_eq_some_iff.mp send
  obtain ⟨f,hf,rf⟩ := Option.bind_eq_some_iff.mp receive
  have se' := (lookup_sound se).2
  have rf' := (lookup_sound rf).2
  change (Reassembly.target xs ys past).flatten.idxOf
    (endpoint (residual ys xs) (tailSlot d i)) ≤ _
  rw [se',rf']
  rcases face with ⟨dir,rfl,_⟩ | ⟨dir,rfl,_⟩
  · simpa only [dir,Bool.not_true,if_true,Bool.false_eq_true,if_false,Int.neg_neg] using
      (contracted_order cov he hf).1
  · simpa only [dir,Bool.not_false,if_true,Bool.false_eq_true,if_false] using
      (contracted_order cov hf he).2

/-- A terminal with an incoming selected arrow uses its incoming label's
position. Reading this directly from the board avoids any view-dependent
choice of ranks. -/
noncomputable def rank (b : Board) (z : Nat) : Nat :=
  if has : ∃ j, At b z (headSlot b.d j) then b.d.pos has.choose else 0

variable {b : Board}

private theorem selected_normal {s : Slot} (sound : Sound b keep h)
    (sel : s.1 ∈ keep) (seen : At b x s) : normal b.d (siteAt b x) := by
  obtain ⟨p,hp,m⟩ := seen
  have hit := sound.normal _ (List.mem_of_getElem? hp) _ m sel
  simpa [siteAt,hp] using hit

private theorem pair_at {v w : Slot} (m : At b x v) (n : At b x w)
    (length : (siteAt b x).length ≤ 2) (ne : v ≠ w) :
    siteAt b x = [v,w] ∨ siteAt b x = [w,v] := by
  rw [at_iff] at m n
  generalize siteAt b x = vs at *
  match vs with
  | [] => contradiction
  | [_] => simp_all
  | [a,c] => simp at m n; grind
  | _::_::_::_ => simp at length

theorem rank_head (sound : Sound b keep h) (sel : j ∈ keep)
    (seen : At b z (headSlot b.d j)) : rank b z = b.d.pos j := by
  have has : ∃ k, At b z (headSlot b.d k) := ⟨j,seen⟩
  rw [rank,dif_pos has]
  by_cases eq : headSlot b.d has.choose = headSlot b.d j
  · rw [show has.choose = j from congrArg Prod.fst eq]
  have good := selected_normal sound sel seen
  have no {k m : Nat} (joint : Incidences.joint b.d (headSlot b.d k) (headSlot b.d m)) : False := by
    have := (role joint).2
    simp [headSlot,onRight] at this
  rcases pair_at has.choose_spec seen (site_small sound.pair _) eq with same|same <;>
    exact ((good _ _ same).elim no no).elim

private theorem step_decrease (sound : Sound b keep h)
    (one : Edge b keep x i y) (two : Edge b keep y j z) : b.d.pos j < b.d.pos i := by
  have good := selected_normal sound one.1 one.2.2
  have diff : headSlot b.d i ≠ tailSlot b.d j := by
    simp [headSlot,tailSlot]
    intro eq
    simp [eq]
  have no (joint : Incidences.joint b.d (tailSlot b.d j) (headSlot b.d i)) : False := by
    have := (role joint).1
    simp [tailSlot,onRight] at this
  rcases pair_at one.2.2 two.2.1 (site_small sound.pair _) diff with same|same
  · exact ((good _ _ same).resolve_right no).2.2.2
  · exact ((good _ _ same).resolve_left no).2.2.2

theorem rank_route (sound : Sound b keep h)
    (one : Edge b keep x i y) (rest : Route b keep y z n) :
    rank b z ≤ b.d.pos i := by
  induction rest generalizing x i with
  | done => exact Nat.le_of_eq (rank_head sound one.1 one.2.2)
  | step two _ ih =>
    exact Nat.le_trans (ih two) (Nat.le_of_lt (step_decrease sound one two))

theorem rank_last (hp : 0 < h) (sound : Sound b keep h) (one : Edge b keep x i y) :
    rank b (Dependencies.last b keep x) ≤ b.d.pos i := by
  obtain ⟨done,_,path⟩ := stops hp sound x
  generalize Dependencies.last b keep x = z at done path ⊢
  cases path with
  | done => exact (done ⟨_,_,one⟩).elim
  | step two tail =>
    rw [(forward sound one two).1]
    exact rank_route sound two tail

/-- The selected tail of a sender determines its physical facing side. -/
theorem sender_side {d : Display} (sound : Sound (input xs ys past d) keep h)
    (sel : i ∈ keep) (loc : At (input xs ys past d) x (tailSlot d i)) :
    Dependencies.side xs ys past x (direction xs ys past d x) = some (tailSlot d i) := by
  have good : normal d (siteAt (input xs ys past d) x) := selected_normal sound sel loc
  have t : onRight d (tailSlot d i) false = true := by simp [onRight,tailSlot]
  rcases side_of_slot loc with hit|hit <;>
    rw [(tail_direction good hit t).2] <;> exact hit

theorem sender_edge (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)
    {x i : Nat} :
    let d := Reassembly.readout xs ys past
    let b := input xs ys past d
    i ∈ keep → At b x (tailSlot d i) → ∃ y, Edge b keep x i y := by
  intro d b sel loc
  have sound := sound_input vx vy labels ok (Reassembly.positioned vy _ _)
  have live : i ∈ retained xs ys past := side_live (sender_side sound sel loc)
  have head : headSlot d i ∈ names (retained xs ys past) := mem_names.mpr live
  have all := live_slots vx vy labels ok.trace
  rw [← sites_order] at all
  obtain ⟨site,ms,m⟩ := List.mem_flatten.mp (all.mem_iff.mpr head)
  obtain ⟨y,_,eq⟩ := List.mem_iff_getElem.mp ms
  exact ⟨y,sel,loc,site,List.getElem?_eq_some_iff.mpr ⟨_,eq⟩,m⟩

theorem ordinary_rank (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 0 < h)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)
    {x z i j : Nat} :
    let d := Reassembly.readout xs ys past
    let b := input xs ys past d
    let right := direction xs ys past d
    Dependencies.Blocks b ps right keep z x i → j ∈ keep →
    Dependencies.side xs ys past z (!(right x)) = some (headSlot d j) →
    rank b (Dependencies.last b keep x) < rank b z := by
  intro d b right block sel receive
  have sound : Sound b keep h := sound_input vx vy labels ok (Reassembly.positioned vy _ _)
  have sender := sender_side sound block.picked block.loc
  have lt := ordinary vx vy ok block.face sender receive
  obtain ⟨y,path⟩ := sender_edge vx vy labels ok block.picked block.loc
  have loc : At b z (headSlot b.d j) := by
    change At (input xs ys past d) z (headSlot d j)
    rw [at_iff,sideAt]
    cases dir : right x <;> simp only [dir,Bool.not_false,Bool.not_true] at receive <;>
      simp [receive]
  rw [rank_head sound sel loc]
  exact Nat.lt_of_le_of_lt (rank_last hp sound path) lt

/-- If a dependency fails to lower rank, a nonsingleton terminal
cannot have a tail. Its selected head faces away from the sender. -/
theorem exceptional_terminal (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 0 < h)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)
    {x z i j : Nat} :
    let d := Reassembly.readout xs ys past
    let b := input xs ys past d
    let right := direction xs ys past d
    Dependencies.Blocks b ps right keep z x i → j ∈ keep → At b z (headSlot d j) →
    rank b z ≤ rank b (Dependencies.last b keep x) →
    ¬Has b z ∧ Dependencies.side xs ys past z (right x) = some (headSlot d j) := by
  intro d b right block sel incoming ge
  have sound : Sound b keep h := sound_input vx vy labels ok (Reassembly.positioned vy _ _)
  have no : Dependencies.side xs ys past z (!(right x)) ≠ some (headSlot d j) :=
    fun m => Nat.not_lt_of_ge ge (ordinary_rank vx vy labels hp ok block sel m)
  constructor
  · intro has
    have same := aligned (Reassembly.coherent vy ok.trace ps) x z block.face
      ⟨_,block.loc⟩ has ⟨j,incoming⟩
    obtain ⟨k,tail⟩ := has
    have normal : normal d (siteAt b z) := selected_normal sound sel incoming
    apply no
    change right x = right z at same
    rw [same]
    exact (double_data normal incoming tail).1
  rcases side_of_slot incoming with hit|hit <;> cases dir : right x <;>
    first | exact hit | exact (no (by rw [dir];exact hit)).elim

private theorem advance (m : f ∈ directed (a::p)) (fresh : f ∉ bonds xs)
    (sub : directed (a::p) ⊆ ds.flatMap bonds) : Ahead xs ds a := by
  induction p generalizing a with
  | nil => contradiction
  | cons y p ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact .start (sub (.head _)) fresh
    exact .step (sub (.head _)) (ih m (fun _ m => sub (.tail _ m)))

private theorem forward_run {rank : Int → Nat}
    (ordered : p.Pairwise (fun a b => rank a < rank b)) (sub : directed p ⊆ ds.flatMap bonds)
    (fromEdge : e ∈ directed p) (toEdge : f ∈ directed p) (fresh : f ∉ bonds xs)
    (lt : rank e.1 < rank f.1) : Ahead xs ds e.2 := by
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
      have late : f ∈ directed (y::p) := by
        rcases List.mem_cons.mp toEdge with rfl|m
        · rcases List.mem_cons.mp first with eq|m
          · rw [eq] at lt
            exact (Nat.lt_irrefl _ lt).elim
          · exact (Nat.lt_asymm lt ((List.pairwise_cons.mp ordered).1 _ m)).elim
        · exact m
      have sub' : directed (y::p) ⊆ ds.flatMap bonds := fun _ m => sub (.tail _ m)
      rcases List.mem_cons.mp fromEdge with rfl|m
      · exact advance late fresh sub'
      exact ih (List.pairwise_cons.mp ordered).2 sub' m late

private theorem index {w : Word} (m : w ∈ ds) : ds[ds.idxOf w]? = some w := by
  induction ds with
  | nil => contradiction
  | cons q ds ih =>
    by_cases same : q = w
    · simp [same]
    simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr same] using
      ih ((List.mem_cons.mp m).resolve_left (Ne.symm same))

private theorem ahead_tail (cover : Orientation.Covers xs ys past ds)
    (mi : i ∈ retained xs ys past) (mj : j ∈ retained xs ys past) :
    let blue := residual ys xs
    let d := Orientation.display blue ds
    d.piece i = d.piece j → d.pos i < d.pos j →
    Ahead xs ds (endpoint blue (tailSlot d i)) := by
  intro blue d same lt
  let e := oriented ds (atCut blue i)
  let f := oriented ds (atCut blue j)
  have tail : endpoint blue (tailSlot d i) = e.2 := by
    cases z : front ds (atCut blue i).1 <;>
      simp [endpoint,tailSlot,e,d,oriented,Orientation.turn,Orientation.display,z]
  rw [tail]
  obtain ⟨_,pe,p,pm,ep,pl⟩ := located cover mi
  obtain ⟨fresh,pf,q,qm,fq,ql⟩ := located cover mj
  have eq := pl.symm.trans (same.trans ql)
  have samePath : p = q := Option.some.inj ((index pm).symm.trans (by rw [eq,index qm]))
  subst q
  have strict := Reassembly.strict (Reassembly.nd cover.valid)
  have ordered := List.pairwise_map.mp (strict.sublist (Reassembly.all_firsts ds))
  obtain ⟨u,eu⟩ := List.getElem?_eq_some_iff.mp pe
  obtain ⟨v,fv⟩ := List.getElem?_eq_some_iff.mp pf
  have rel := List.pairwise_iff_getElem.mp ordered _ _ u v lt
  rw [eu,fv] at rel
  exact forward_run (e := e) (f := f) ((List.pairwise_flatten.mp strict).1 p pm)
    (fun _ m => List.mem_flatMap.mpr ⟨p,pm,List.mem_append_left _ m⟩) ep fq fresh rel

private theorem Ahead.live (vx : Valid xs) (vy : Valid ys)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)
    (port : -a ∈ labelsOf (Tally.both (active xs ys past)))
    (after : Ahead xs (Reassembly.target xs ys past) a) :
    ∃ s, lookup (residual ys xs) (retained xs ys past) (-a) = some s := by
  obtain ⟨run,count⟩ := Reassembly.realized vy ok.trace
  have inv := Tally.after_phases vx vy ok.trace run count
  have dis := (face_inventory xs).symm.nodup (distinct_faces vx)
  have red := (Tally.red_inventory vx vy ok).map (fun e => -e.1)
  rw [List.map_append] at red
  have apart := (List.nodup_append.mp (red.nodup (List.nodup_append.mp dis).2.1)).2.2
  obtain ⟨k,occ⟩ : ∃ k, (a,k) ∈ (Reassembly.target xs ys past).flatMap bonds := by
    cases after with
    | start edge _ => exact ⟨_,edge⟩
    | step edge _ => exact ⟨_,edge⟩
  rcases List.mem_append.mp (inv.subset occ) with static|live
  · exact (apart _ (List.mem_map_of_mem static) _ port rfl).elim
  obtain ⟨edge,m,side⟩ := List.mem_flatMap.mp live
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
  have face : ∃ r, endpoint (residual ys xs) (j,r) = -a := by
    rcases List.mem_cons.mp side with eq|other
    · exact ⟨false,by simp [endpoint,← (Prod.mk.inj eq).1]⟩
    have eq := (Prod.mk.inj (List.mem_singleton.mp other)).1
    exact ⟨true,by simp [endpoint,eq]⟩
  obtain ⟨r,eq⟩ := face
  have inside : retained xs ys past ⊆ ids (residual ys xs) :=
    fun _ m => (List.mem_filter.mp (List.mem_filter.mp m).1).1
  refine ⟨(j,r),?_⟩
  rw [← eq]
  exact lookup_complete (List.nodup_append.mp (unique_ports vy xs)).2.1 inside mj

/-- The block adjacent to a double site on its tail side has a surviving
slot at its far end. -/
theorem tail_neighbor (vx : Valid xs) (vy : Valid ys)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)
    {x z : Nat} :
    let d := Reassembly.readout xs ys past
    let b := input xs ys past d
    let right := direction xs ys past d
    normal d (siteAt b x) → Has b x → Head b x → Faces ps right x z →
    z < b.vs.length →
    ∃ s, Dependencies.side xs ys past z (!(right x)) = some s := by
  intro d b right nx has head face inside
  obtain ⟨i,hi⟩ := has
  obtain ⟨j,hj⟩ := head
  obtain ⟨head,tail,same,lt⟩ := double_data nx hj hi
  have cov := (Reassembly.realized vy ok.trace).1.covers vy ok.trace
  have ahead := ahead_tail (i := i) (j := j) cov (side_live tail) (side_live head) same.symm lt
  change Ahead xs _ (endpoint _ (tailSlot d i)) at ahead
  change Dependencies.side xs ys past x (right x) = some (tailSlot d i) at tail
  obtain ⟨e,he,se⟩ := Option.bind_eq_some_iff.mp tail
  rw [(lookup_sound se).2] at ahead
  have bound : z < (active xs ys past).length := by simpa [b,input,sites] using inside
  obtain ⟨f,hf⟩ : ∃ f, (active xs ys past)[z]? = some f :=
    ⟨_,List.getElem?_eq_getElem bound⟩
  rcases face with ⟨dir,rfl,_⟩ | ⟨dir,rfl,_⟩
  · rw [if_pos dir] at ahead
    have port : -f.1 ∈ labelsOf (Tally.both (active xs ys past)) :=
      List.mem_map.mpr ⟨f,List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? hf,.head _⟩,rfl⟩
    obtain ⟨s,m⟩ := Ahead.live vx vy ok port ((contracted_order cov he hf).right ahead)
    exact ⟨s,by simp [Dependencies.side,dir,hf,m]⟩
  · rw [if_neg (by simp [dir])] at ahead
    have port : - -f.2 ∈ labelsOf (Tally.both (active xs ys past)) :=
      List.mem_map.mpr ⟨(-f.2,-f.1),List.mem_flatMap.mpr
        ⟨_,List.mem_of_getElem? hf,.tail _ (.head _)⟩,rfl⟩
    obtain ⟨s,m⟩ := Ahead.live vx vy ok port ((contracted_order cov hf he).left ahead)
    rw [Int.neg_neg] at m
    exact ⟨s,by simp [Dependencies.side,dir,hf,m]⟩

private theorem pure_head {d : Display} {r : Bool}
    (good : normal d (siteAt (input xs ys past d) z))
    (pure : ¬ Has (input xs ys past d) z)
    (used : Dependencies.side xs ys past z r = some (headSlot d j)) :
    Dependencies.side xs ys past z (!r) = none := by
  cases other : Dependencies.side xs ys past z (!r) with
  | none => rfl
  | some s =>
    have no (m : joint d s (headSlot d j)) : False := by
      have := (role m).2
      simp [headSlot,onRight] at this
    have tail : joint d (headSlot d j) s := by
      cases r
      · rw [Bool.not_false] at other
        exact (good _ _ (by rw [sideAt,used,other];rfl)).resolve_right no
      · rw [Bool.not_true] at other
        exact (good _ _ (by rw [sideAt,used,other];rfl)).resolve_left no
    exact (pure (tail_direction good other (role tail).2).1).elim

/-- A non-decreasing dependency between nonsingletons must join a pure
sender and a pure terminal. The sender faces the terminal's unused side. -/
theorem exceptional (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 0 < h)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)
    {x z i j : Nat} :
    let d := Reassembly.readout xs ys past
    let b := input xs ys past d
    let right := direction xs ys past d
    Dependencies.Blocks b ps right keep z x i → j ∈ keep → At b z (headSlot d j) →
    rank b z ≤ rank b (Dependencies.last b keep x) →
    ¬Head b x ∧ ¬Has b z ∧ Dependencies.side xs ys past z (!(right x)) = none ∧
      Dependencies.side xs ys past z (right x) = some (headSlot d j) := by
  intro d b right block sel incoming ge
  have sound : Sound b keep h := sound_input vx vy labels ok (Reassembly.positioned vy _ _)
  have nx := selected_normal sound block.picked block.loc
  have nz := selected_normal sound sel incoming
  obtain ⟨pure,away⟩ := exceptional_terminal vx vy labels hp ok block sel incoming ge
  have empty := pure_head nz pure away
  refine ⟨?_,pure,empty,away⟩
  intro head
  obtain ⟨s,hit⟩ := tail_neighbor vx vy ok nx ⟨_,block.loc⟩ head block.face block.inside
  cases empty.symm.trans hit

/-- The slot across the block on the tail side is a head facing the sender. -/
theorem tail_faces_head (vx : Valid xs) (vy : Valid ys)
    (ok : Admissible xs ys (Reassembly.readout xs ys) h past bad ps keep)
    {x z : Nat} :
    let d := Reassembly.readout xs ys past
    let b := input xs ys past d
    let right := direction xs ys past d
    normal d (siteAt b x) → Has b x → Head b x → Faces ps right x z →
    z < b.vs.length →
    ∃ j, Dependencies.side xs ys past z (!(right x)) = some (headSlot d j) := by
  intro d b right nx has head face inside
  obtain ⟨s,m⟩ := tail_neighbor vx vy ok nx has head face inside
  obtain ⟨i,hi⟩ := has
  obtain ⟨j,hj⟩ := head
  have sent := (double_data nx hj hi).2.1
  change Dependencies.side xs ys past x (right x) = some (tailSlot d i) at sent
  change Dependencies.side xs ys past z (!(right x)) = some s at m
  have coh := Reassembly.coherent vy ok.trace ps
  have off : onRight d s false ≠ true := by
    intro eq
    have same : onRight d s false = onRight d (tailSlot d i) false := by
      rw [eq];simp [onRight,tailSlot]
    rcases face with ⟨dir,rfl,fit⟩|⟨dir,rfl,fit⟩
    · rw [dir] at sent m
      exact coh _ _ _ fit sent m same.symm
    rw [dir] at sent m
    exact coh _ _ _ fit m sent same
  have role : headSlot d s.1 = s := by
    obtain ⟨i,a⟩ := s
    cases a <;> cases f : d.reversed i <;> simp [onRight,headSlot,f] at off ⊢
  exact ⟨s.1,by rw [role];exact m⟩

end BurntLimit.Rate.Input
