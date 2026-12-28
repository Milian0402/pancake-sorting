import rate.Decoding

/-!
The dependency graph seen by an interval. A truncated query may
remove edges outside the component, but it cannot introduce a new
predecessor of a row in it. The entire component can therefore use
one local choice of order, signs and starting clock.
-/
namespace BurntLimit.Rate.ComponentOrder
open Assembly Wiring Timing FinalSteps Clocks Phases Incidences Dependencies Trimming
open scoped Classical

variable {n h x y z i : Nat} {ps : List Piece} {p : Pool n h}
    {b : Board} {right : Nat → Bool} {v : State} {s : Segment}
    {g : Trimming.Graph} {keep : List Nat}

theorem trans (l : Connected g x y) (r : Connected g y z) : Connected g x z := by
  induction r with
  | refl => exact l
  | forward _ e ih => exact .forward ih e
  | backward _ e ih => exact .backward ih e

theorem symm (c : Connected g x y) : Connected g y x := by
  induction c with
  | refl => exact .refl _
  | forward _ e ih => exact trans (.backward (.refl _) e) ih
  | backward _ e ih => exact trans (.forward (.refl _) e) ih

theorem separated (r : Local b p ps right) (v : State) :
    Dependencies.Separated b ps (arrows p v) := by
  have sub : arrows p v ⊆ (sample p v).1 := (prune_sublist _ _ _ _ _ _).subset
  have t := r.spacing v
  exact ⟨t.1,fun i j a c m l h => t.2 i j a c m (sub l) (sub h)⟩

private theorem grow {u w : Nat} (m : x ∈ ball b u z) (le : u ≤ w) :
    x ∈ ball b w z := by
  induction le with
  | refl => exact m
  | step _ ih => rw [ball]; exact List.mem_flatMap.mpr ⟨_,.head _,ih⟩

/-- Only links whose tail is recorded are queried. -/
def Region (b : Board) (s : Segment) (h : Nat) (x : Nat) :=
  x ∈ ball b h s.last ∧ ball b (extent h) s.last ⊆ s.region ∧
    nearbyNames b (ball b (extent h) s.last) ⊆ s.queries

theorem at_interval (r : Local b p ps right) {u : Interval}
    (path : Whole b (available p) u) (f : Instructions) (m : x ∈ u.vertices) :
    Region b (localize b (extent h) (f.segment b u)) h x := by
  refine ⟨?_,fun _ m => m,List.sublist_append_right _ _ |>.subset⟩
  have le := path.walk.route.short r.pos r.ok
  change x ∈ ball b h u.finish
  rcases List.mem_append.mp m with t|t
  · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp t
    have localQ := (path.walk.listed.1.located r.ok.nd).2 q mq
    exact grow localQ.1 (by omega)
  · rw [List.mem_singleton.mp t]
    exact center _ _ _

theorem near (r : Local b p ps right) (reg : Region b s h x)
    (m : Connected (p.graph (arrows p v)) x y) :
    y ∈ ball b (distance h) s.last := travel reg.1 (r.close v m)

theorem read (r : Local b p ps right) (reg : Region b s h x)
    (m : Connected (p.graph (arrows p v)) x y)
    (within : z ∈ ball b h y) {slot : Slot} (at_z : At b z slot) :
    slot.1 ∈ s.queries := by
  apply reg.2.2
  exact List.mem_flatMap.mpr ⟨z,travel (near r reg m) within,
    List.mem_map_of_mem (at_iff.mp at_z)⟩

theorem agree (r : Local b p ps right) (reg : Region b s h x)
    (m : Connected (p.graph (arrows p v)) x y) :
    Agree b (arrows p v) (s.view p v) (ball b h y) := by
  intro z within i at_z
  have seen : i ∈ s.queries := read r reg m within at_z
  simp [Segment.view,seen]

theorem sub (s : Segment) (p : Pool n h) (v : State) : s.view p v ⊆ arrows p v :=
  fun _ m => of_decide_eq_true (List.mem_filter.mp m).2

theorem outgoing (r : Local b p ps right) (reg : Region b s h x)
    (m : Connected (p.graph (arrows p v)) x y) :
    p.graph (arrows p v) y = p.graph (s.view p v) y := by
  rw [r.dep]
  exact graph_same r.pos (r.trimmed v) ((r.trimmed v).sub (sub s p v)) (agree r reg m)

/-- An incoming arc in the smaller view might start outside the
region already explored. Its sender still exists globally, and its
destination remains terminal. Thus it is a genuine dependency. -/
theorem incoming (r : Local b p ps right) (reg : Region b s h x)
    {a : Arc} (m : Connected (p.graph (arrows p v)) x a.dst)
    (e : p.graph (s.view p v) y = some a) :
    p.graph (arrows p v) y = some a := by
  have sm := sub s p v
  have ok := r.trimmed v
  have sy := ok.sub sm
  rw [r.dep] at e ⊢
  obtain ⟨z,t,dst⟩ := Dependencies.edge e
  have big : Dependencies.Blocks b ps right (arrows p v) y z a.sender :=
    ⟨t.inside,t.face,t.late,sm t.picked,t.loc⟩
  have stop : Terminal b (arrows p v) a.dst := by
    have old : Terminal b (s.view p v) a.dst := by
      rw [dst]
      exact (stops r.pos sy z).1
    rintro ⟨j,i,u,l,h⟩
    exact old ⟨j,i,(agree r reg m _ (center _ _ _) _ l).mp u,l,h⟩
  have fixed := last_eq r.pos ok stop
  have ret : last b (arrows p v) z = a.dst := by
    calc
      _ = last b (arrows p v) (last b (s.view p v) z) := (last_sub r.pos ok sm z).symm
      _ = a.dst := by rw [← dst,fixed]
  obtain ⟨q,hq,toQ,src⟩ := Dependencies.complete ok (separated r v) r.direction big
  have eq : q = a := by
    rw [ret] at toQ
    cases q; cases a; simp_all only
  exact eq ▸ hq

theorem connected (r : Local b p ps right) (reg : Region b s h x) (v : State) :
    Connected (p.graph (s.view p v)) x y ↔ Connected (p.graph (arrows p v)) x y := by
  constructor
  · intro l
    induction l with
    | refl => exact .refl _
    | forward _ e ih => exact .forward ih ((outgoing r reg ih).trans e)
    | backward _ e ih => exact .backward ih (incoming r reg ih e)
  · intro l
    induction l with
    | refl => exact .refl _
    | forward m e ih => exact .forward ih ((outgoing r reg m).symm.trans e)
    | backward m e ih => exact .backward ih ((outgoing r reg (.backward m e)).symm.trans e)

noncomputable def nodes (p : Pool n h) (keep : List Nat) (x : Nat) : List Nat :=
  (List.range n).filter (fun y => decide (Connected (p.graph keep) x y))

theorem mem : y ∈ nodes p keep x ↔ y < n ∧ Connected (p.graph keep) x y := by
  simp [nodes]

theorem same {z : Nat} (m : Connected (p.graph keep) x y) :
    z ∈ nodes p keep x ↔ z ∈ nodes p keep y := by
  rw [mem,mem]
  exact and_congr_right (fun _ => ⟨trans (symm m),trans m⟩)

theorem clean (p : Pool n h) (keep : List Nat) (x : Nat) : (nodes p keep x).Nodup :=
  List.filter_sublist.nodup List.nodup_range

theorem bounded (r : Local b p ps right) (v : State) (x : Nat) :
    (nodes p (arrows p v) x).length ≤ componentSize h := by
  obtain ⟨vs,k,reach⟩ := r.size v x
  exact Nat.le_trans (subset_length (clean _ _ _) (fun _ m => reach _ (mem.mp m).2)) k

theorem targets (r : Local b p ps right)
    (start : Terminal b (arrows p v) x) (m : Connected (p.graph (arrows p v)) x y) :
    Terminal b (arrows p v) y := by
  rw [r.dep] at m
  induction m with
  | refl => exact start
  | forward _ e _ =>
    obtain ⟨z,_,eq⟩ := Dependencies.edge e
    rw [eq]
    exact (stops r.pos (r.trimmed v) z).1
  | backward _ e _ =>
    obtain ⟨_,u,_⟩ := Dependencies.edge e
    exact u.terminal (r.trimmed v) (separated r v)

/-- All choices in a component may depend on the input board (fixed
before the trial), the dependency arrows and the actual set of retained
links near the component. The component is named by its sorted vertex
list, independently of the starting row. -/
structure View where
  rows : List Nat
  arcs : Trimming.Graph
  selected : List Nat

noncomputable def query (b : Board) (h : Nat) (vs : List Nat) :=
  nearbyNames b (vs.flatMap (ball b h))

noncomputable def view (b : Board) (p : Pool n h) (keep : List Nat) (x : Nat) : View :=
  let vs := nodes p keep x
  ⟨vs,fun y => if y ∈ vs then p.graph keep y else none,
    (query b h vs).filter (fun i => decide (i ∈ keep))⟩

theorem same_view (b : Board) (m : Connected (p.graph keep) x y) :
    view b p keep x = view b p keep y := by
  have eq : nodes p keep x = nodes p keep y := by
    apply List.filter_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨trans (symm m),trans m⟩
  simp only [view,eq]

theorem local_view (r : Local b p ps right) (reg : Region b s h x) (v : State) :
    view b p (s.view p v) x = view b p (arrows p v) x := by
  have eq : nodes p (s.view p v) x = nodes p (arrows p v) x := by
    apply List.filter_congr
    intro y _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact connected r reg v
  simp only [view,eq]
  congr 1
  · funext y
    split
    · rename_i m
      exact (outgoing r reg (mem.mp m).2).symm
    · rfl
  · apply List.filter_congr
    intro j m
    obtain ⟨z,nz,mz⟩ := List.mem_flatMap.mp m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mz
    obtain ⟨y,my,w⟩ := List.mem_flatMap.mp nz
    have := read r reg (mem.mp my).2 w (at_iff.mpr mq)
    simp [Segment.view,this]

theorem inside (r : Local b p ps right) (reg : Region b s h x) (v : State) :
    nodes p (arrows p v) x ⊆ s.region :=
  fun _ m => reg.2.1 (grow (near r reg (mem.mp m).2) (Nat.le_add_right _ _))

def Free (g : Trimming.Graph) (remaining : List Nat) (x : Nat) :=
  ∀ y ∈ remaining, ∀ a, g y = some a → a.dst ≠ x

/-- Process a source if there is one. When no such row remains the
remaining dependency graph consists of cycles, and the next step
starts one. Tie breaking may use physical directions and pieces. -/
inductive Greedy (g : Trimming.Graph) : List Nat → Prop
  | nil : Greedy g []
  | next {x : Nat} {xs : List Nat}
      (ready : (∃ z ∈ x::xs, Free g (x::xs) z) → Free g (x::xs) x)
      (rest : Greedy g xs) : Greedy g (x::xs)

private theorem sort (g : Trimming.Graph) (vs : List Nat) :
    ∃ ys, ys.Perm vs ∧ Greedy g ys := by
  induction len : vs.length using Nat.strongRecOn generalizing vs with
  | ind k ih =>
    cases vs with
    | nil => exact ⟨[],.nil,.nil⟩
    | cons x xs =>
      let remaining := x :: xs
      have take : ∃ y ∈ remaining, (∃ z ∈ remaining, Free g remaining z) →
          Free g remaining y := by
        by_cases f : ∃ z ∈ remaining, Free g remaining z
        · obtain ⟨z,m,ok⟩ := f
          exact ⟨z,m,fun _ => ok⟩
        · exact ⟨x,.head _,fun t => (f t).elim⟩
      obtain ⟨y,m,ready⟩ := take
      obtain ⟨w,perm,legal⟩ := ih (remaining.erase y).length (by
        rw [List.length_erase_of_mem m,← len]
        simp [remaining]) _ rfl
      have eq := (List.Perm.cons y perm).trans (List.perm_cons_erase m).symm
      refine ⟨y::w,eq,.next ?_ legal⟩
      have iff (j) : Free g (y::w) j ↔ Free g remaining j :=
        ⟨fun f z mz => f z (eq.symm.subset mz),fun f z mz => f z (eq.subset mz)⟩
      rintro ⟨z,mz,f⟩
      exact (iff _).mpr (ready ⟨z,eq.subset mz,(iff _).mp f⟩)

structure Schedule (d : View) where
  rows : List Nat
  sign : Nat → Bool
  perm : rows.Perm d.rows
  greedy : Greedy d.arcs rows

abbrev Test := View → List Nat → (Nat → Bool) → Prop

/-- The order and signs are chosen together. One can request any
additional local execution test. If feasible it is honored. The
unconditional inventory and timing properties do not depend on it. -/
noncomputable def choose (test : Test) (d : View) : Schedule d :=
  if feasible : ∃ a : Schedule d, test d a.rows a.sign then feasible.choose
  else
    let sorted := sort d.arcs d.rows
    ⟨sorted.choose,fun _ => false,sorted.choose_spec.1,sorted.choose_spec.2⟩

theorem preferred {test : Test} {d : View}
    (feasible : ∃ a : Schedule d, test d a.rows a.sign) :
    test d (choose test d).rows (choose test d).sign := by
  rw [choose,dif_pos feasible]
  exact feasible.choose_spec

noncomputable def policy (b : Board) (p : Pool n h) (test : Test)
    (scene : State → Venue h) (follow : State → Nat → Bool → List Nat) : Policy h where
  order kept x := (choose test (view b p kept x)).rows
  sign kept x := (choose test (view b p kept x)).sign x
  scene := scene
  follow := follow

variable {test : Test} {scene : State → Venue h} {follow : State → Nat → Bool → List Nat}
  {xs ys : List Int} {disp : List Phase → Display} {past : List Phase} {dir : Nat → Bool}
  {u : Interval} {us : List Interval}

noncomputable def order (b : Board) (p : Pool n h) (test : Test) (v : State) (x : Nat) :=
  (choose test (view b p (arrows p v) x)).rows

theorem permutation : (order b p test v x).Perm (nodes p (arrows p v) x) :=
  (choose _ _).perm

theorem contains : y ∈ order b p test v x ↔ y < n ∧ Connected (p.graph (arrows p v)) x y :=
  permutation.mem_iff.trans mem

theorem once : (order b p test v x).Nodup := permutation.symm.nodup (clean _ _ _)

theorem bound (r : Local b p ps right) :
    (order b p test v x).length ≤ componentSize h :=
  Nat.le_trans (Nat.le_of_eq permutation.length_eq) (bounded r v x)

theorem common (m : Connected (p.graph (arrows p v)) x y) :
    order b p test v x = order b p test v y := by
  rw [order,order,same_view b m]

/-- At every segment carrying a row of this component, both the length
cutoff and the filtering by region are identities. -/
theorem local_order (r : Local b p ps right) (reg : Region b s h x)
    (plan : s.order = (instructions xs ys disp past dir (policy b p test scene follow)).order) :
    s.lateOrder (s.view p v) x = order b p test v x := by
  have eq : s.order (s.view p v) x = order b p test v x := by
    rw [plan]
    simp only [instructions,policy,order]
    rw [local_view r reg v]
    exact List.take_of_length_le (bound (v := v) (x := x) (test := test) r)
  apply (s.lateOrder_eq _ _ _).trans eq
  rw [eq]
  exact List.Subset.trans permutation.subset (inside r reg v)

theorem local_sign (r : Local b p ps right) (reg : Region b s h x)
    (plan : s.sign = (policy b p test scene follow).sign) :
    s.sign (s.view p v) x = (choose test (view b p (arrows p v) x)).sign x := by
  rw [plan]
  simp only [policy]
  rw [local_view r reg v]

private theorem is_head {k : Nat} (path : Route b keep x y k)
    (nonempty : ¬Terminal b keep x) (term : Terminal b keep y) : Head b y := by
  have aux {a c l} (t : Route b keep a c l) (m : Head b a) : Head b c := by
    induction t with
    | done => exact m
    | step e _ ih => exact ih ⟨_,e.2.2⟩
  cases path with
  | done => exact False.elim (nonempty term)
  | step e t => exact aux t ⟨_,e.2.2⟩

/-- A pure tail has neither an incoming nor an outgoing dependency.
Consequently switching an early row to its own clock agrees with the
head that any component order would assign. -/
theorem isolated (r : Local b p ps right) (late : ¬Late b x)
    (m : Connected (p.graph (arrows p v)) x y) : y = x := by
  rw [r.dep] at m
  induction m with
  | refl => rfl
  | forward _ e ih =>
    obtain ⟨_,u,_⟩ := Dependencies.edge e
    exact False.elim (late (ih ▸ u.late))
  | backward _ e ih =>
    obtain ⟨j,u,eq⟩ := Dependencies.edge e
    obtain ⟨_,k,f⟩ := r.present _ ((selected_sub p v).subset u.picked)
    have nt : ¬Terminal b (arrows p v) j :=
      fun t => t ⟨k,_,u.picked,u.loc,f.2.2⟩
    obtain ⟨t,_,path⟩ := stops r.pos (r.trimmed v) j
    have head := is_head path nt t
    rw [← eq,ih] at head
    exact False.elim (late (.inr head))

theorem early_singleton (r : Local b p ps right) (lt : x < n) (late : ¬Late b x) :
    order b p test v x = [x] := by
  have m : x ∈ order b p test v x := contains.mpr ⟨lt,.refl _⟩
  have eq : ∀ y ∈ order b p test v x, y = x :=
    fun y my => isolated r late (contains.mp my).2
  have nd : (order b p test v x).Nodup := once
  generalize order b p test v x = xs at *
  cases xs with
  | nil => contradiction
  | cons y ys =>
    obtain rfl := eq _ (.head _)
    cases ys with
    | nil => rfl
    | cons z zs =>
      have := eq z (.tail _ (.head _))
      exact False.elim ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl this.symm)))

theorem early_pure {f : Instructions} (path : Whole b (available p) u)
    {chosen : List Nat} (early :
      ((localize b (extent h) (f.segment b u)).early chosen).isSome) : ¬Late b u.start := by
  by_cases head : Head b u.start
  · simp [Segment.early,localize,Instructions.segment,head] at early
  have dich {a c qs} (walk : StringOf b (available p) a c qs) : qs = [] ∨ Has b a := by
    cases walk with
    | point => exact .inl rfl
    | next e _ => exact .inr ⟨_,e.2.1⟩
  have m : Has b u.start := by
    rcases dich path.walk with empty|m
    · simp [Segment.early,localize,Instructions.segment,empty] at early
    · exact m
  exact fun l => (l.resolve_right head) m

noncomputable def lead (b : Board) (p : Pool n h) (test : Test) (v : State) (x : Nat) :=
  (order b p test v x).head?.getD x

theorem leading (lt : x < n) :
    lead b p test v x ∈ order b p test v x := by
  have m : x ∈ order b p test v x := contains.mpr ⟨lt,.refl _⟩
  unfold lead
  generalize order b p test v x = xs at *
  cases xs with
  | nil => contradiction
  | cons => exact .head _

theorem shared (lt : x < n) (m : Connected (p.graph (arrows p v)) x y) :
    lead b p test v x = lead b p test v y := by
  have hits : x ∈ order b p test v y := contains.mpr ⟨lt,symm m⟩
  rw [lead,lead,common m]
  generalize order b p test v y = all at *
  cases all with
  | nil => contradiction
  | cons => rfl

theorem vertex (r : Local b p ps right) (part : Partition b (available p) us)
    (mu : u ∈ us) (m : x ∈ u.vertices) : x < n :=
  Nat.lt_of_lt_of_le (List.mem_range.mp (part.vertices.subset
    (List.mem_flatMap.mpr ⟨u,mu,m⟩))) r.inside

theorem seed (r : Local b p ps right) (part : Partition b (available p) us)
    (mu : u ∈ us) (m : x ∈ u.vertices)
    {f : Instructions}
    (plan : f.order = (instructions xs ys disp past dir (policy b p test scene follow)).order) :
    proposed b p us f v x = lead b p test v x := by
  have has : ∃ t ∈ us, x ∈ t.vertices := ⟨u,mu,m⟩
  let t := has.choose
  have mt := has.choose_spec.1
  have path := part.paths t mt
  have reg := at_interval r path f has.choose_spec.2
  let s := localize b (extent h) (f.segment b t)
  have so : s.order = f.order := rfl
  have orderEq := local_order (v := v) r reg (so.trans plan)
  rw [proposed,dif_pos has]
  dsimp only
  split
  · rename_i h
    have pure : ¬Late b x := by
      rw [h.1]
      exact early_pure path h.2
    rw [lead,early_singleton r (vertex r part mu m) pure]
    rfl
  · rw [orderEq]
    rfl

theorem head_key (r : Local b p ps right) (part : Partition b (available p) us)
    (mu : u ∈ us) (m : x ∈ u.vertices)
    {f : Instructions}
    (plan : f.order = (instructions xs ys disp past dir (policy b p test scene follow)).order) :
    origin p v (proposed b p us f v) x = lead b p test v x := by
  have hit := contains.mp (leading (b := b) (test := test) (v := v) (p := p) (vertex r part mu m))
  rw [origin,seed r part mu m plan,if_pos ⟨hit.1,symm hit.2⟩]

theorem rank {xs : List Nat} (nd : xs.Nodup) (at_i : xs[i]? = some x) :
    xs.idxOf x = i := by
  induction xs generalizing i with
  | nil => simp at at_i
  | cons y ys ih =>
    cases i with
    | zero => simp at at_i; simp [at_i]
    | succ i =>
      have next : ys[i]? = some x := at_i
      obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
      have ne : y ≠ x := fun e => out (e ▸ List.mem_of_getElem? next)
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr ne,ih tail next]

noncomputable def segment (b : Board) (h : Nat) (f : Instructions) (u : Interval) :=
  localize b (extent h) (f.segment b u)

private theorem open_terminal (r : Local b p ps right)
    {qs : List Link} (path : StringOf b (available p) x z qs)
    {l : Link} (ml : l ∈ qs) (off : l.blue ∉ arrows p v) :
    Terminal b (arrows p v) l.src := by
  induction path with
  | point => contradiction
  | next e _ ih =>
    rcases List.mem_cons.mp ml with rfl|u
    · rintro ⟨y,j,m,o⟩
      have eq := (Dependencies.forward r.ok e
        (show Edge b (available p) _ j y from ⟨(selected_sub p v).subset m,o⟩)).1
      exact off (eq ▸ m)
    · exact ih u

/-- Each row index used by the timing primitive is the terminal of a
retained chain, even for an isolated visit. -/
theorem source (r : Local b p ps right) (path : Whole b (available p) u)
    (f : Instructions)
    (row : x ∈ (segment b h f u).sources ((segment b h f u).view p v)) :
    x ∈ u.vertices ∧ Terminal b (arrows p v) x := by
  let s := segment b h f u
  have links : s.links = u.steps := f.links b u
  rcases List.mem_append.mp row with first|last
  · obtain ⟨l,m,rfl⟩ := List.mem_map.mp first
    rw [Segment.boundaries_eq] at m
    obtain ⟨ml,off⟩ := List.mem_filter.mp m
    have step : l ∈ u.steps := links ▸ ml
    have visible : l.blue ∈ s.queries := List.mem_append_left _ (List.mem_map_of_mem ml)
    have neg : l.blue ∉ arrows p v := by
      intro chosen
      exact (of_decide_eq_true off) (List.mem_filter.mpr ⟨visible,decide_eq_true chosen⟩)
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem step),
      open_terminal r path.walk step neg⟩
  · have eq : x = u.finish := List.mem_singleton.mp last
    subst x
    refine ⟨List.mem_append_right _ (.head _),?_⟩
    rintro ⟨y,j,m,o⟩
    exact path.sink ⟨y,j,(selected_sub p v).subset m,o⟩

private theorem first_row (path : Whole b (available p) u) {f : Instructions}
    (m : ((segment b h f u).sources keep)[0]? = some x)
    (e : ((segment b h f u).early keep).isSome) : x = u.start := by
  let s := segment b h f u
  have st : front s.links s.last = u.start := by
    have eq : s.links = u.steps := f.links b u
    rw [eq]
    exact path.walk.first
  have some : ∃ l, s.early keep = Option.some l := Option.isSome_iff_exists.mp e
  obtain ⟨l,h⟩ := some
  have head : s.first = Option.some l := (Option.filter_eq_some_iff.mp h).1
  change (s.sources keep)[0]? = Option.some x at m
  rw [Segment.sources,Segment.boundaries,h] at m
  simp [Segment.links,head,front] at st
  exact (Option.some.inj m).symm.trans st

/-- The clock named in a visit is the owner of the actual booked job.
The shift is exactly the position in its component order. The two
states may differ on the tick and correction axes. -/
theorem scheduled (r : Local b p ps right) (part : Partition b (available p) us)
    (mu : u ∈ us) {f : Instructions}
    (plan : f.order = (instructions xs ys disp past dir (policy b p test scene follow)).order)
    {w : State} (same : arrows p v = arrows p w) (j : Nat)
    (row : ((segment b h f u).sources ((segment b h f u).view p v))[j/2]? = some x) :
    let s := segment b h f u
    let a := s.assign p (s.view p v) j
    a.input = Timing.input p (origin p w (proposed b p us f w) x) ∧
    a.shift = (order b p test w x).idxOf x := by
  intro s a
  obtain ⟨m,_⟩ := source r (part.paths u mu) f (List.mem_of_getElem? row)
  have region := at_interval r (part.paths u mu) f m
  have so : s.order = f.order := rfl
  have adjust : order b p test v x = order b p test w x := by rw [order,order,same]
  have chosen := (local_order (v := v) r region (so.trans plan)).trans adjust
  have batch : (if j < 2 ∧ (s.early (s.view p v)).isSome then [x]
      else s.lateOrder (s.view p v) x) = order b p test w x := by
    split
    · rename_i e
      rw [show j/2 = 0 by omega] at row
      have start := first_row (part.paths u mu) row e.2
      have pure := early_pure (part.paths u mu) e.2
      exact (early_singleton r (vertex r part mu m) (start.symm ▸ pure)).symm
    · exact chosen
  rw [head_key r part mu m plan]
  change (s.sources (s.view p v))[j/2]? = some x at row
  simp only [a,Segment.assign,row,Option.getD_some,batch,lead,and_self]

/-- At position i of the component permutation, the designated row
uses shift i. This certifies a consecutive occupied time interval. -/
theorem consecutive (r : Local b p ps right) (part : Partition b (available p) us)
    (mu : u ∈ us) {f : Instructions}
    (plan : f.order = (instructions xs ys disp past dir (policy b p test scene follow)).order)
    {w : State} (same : arrows p v = arrows p w) (j : Nat)
    (row : ((segment b h f u).sources ((segment b h f u).view p v))[j/2]? = some x)
    (at_i : (order b p test w y)[i]? = some x) :
    let s := segment b h f u
    let a := s.assign p (s.view p v) j
    a.input = Timing.input p (lead b p test w y) ∧ a.shift = i := by
  obtain ⟨m,_⟩ := source r (part.paths u mu) f (List.mem_of_getElem? row)
  have rel := symm (contains.mp (List.mem_of_getElem? at_i)).2
  obtain ⟨head,shift⟩ := scheduled r part mu plan same j row
  rw [head_key r part mu m plan,shared (vertex r part mu m) rel] at head
  rw [common rel,rank once at_i] at shift
  exact ⟨head,shift⟩

private theorem outgoing_link {qs : List Link}
    (path : StringOf b keep x z qs) {l : Link} (ml : l ∈ qs) :
    ∃ j, Edge b keep l.src l.blue j := by
  induction path with
  | point => contradiction
  | next e _ ih =>
    rcases List.mem_cons.mp ml with rfl|u
    · exact ⟨_,e⟩
    · exact ih u

theorem sources_iff (r : Local b p ps right) (path : Whole b (available p) u)
    (f : Instructions) :
    x ∈ (segment b h f u).sources ((segment b h f u).view p v) ↔
      x ∈ u.vertices ∧ Terminal b (arrows p v) x := by
  refine ⟨source r path f,?_⟩
  rintro ⟨m,end'⟩
  let s := segment b h f u
  have links : s.links = u.steps := f.links b u
  rcases List.mem_append.mp m with t|t
  · obtain ⟨l,ml,rfl⟩ := List.mem_map.mp t
    obtain ⟨j,e⟩ := outgoing_link path.walk ml
    have off : l.blue ∉ s.view p v := fun q =>
      end' ⟨j,l.blue,sub _ _ _ q,e.2⟩
    apply List.mem_append_left
    apply List.mem_map_of_mem
    rw [Segment.boundaries_eq]
    exact List.mem_filter.mpr ⟨links.symm ▸ ml,decide_eq_true off⟩
  · exact List.mem_append_right _ t

private theorem real {a : Slot} (at_x : At b x a) : x < b.vs.length := by
  obtain ⟨_,e,_⟩ := at_x
  exact (List.getElem?_eq_some_iff.mp e).choose

theorem actual (r : Local b p ps right) (lt : x < b.vs.length)
    (m : Connected (p.graph (arrows p v)) x y) : y < b.vs.length := by
  rw [r.dep] at m
  induction m with
  | refl => exact lt
  | backward _ e _ => exact (Dependencies.edge e).choose_spec.1.inside
  | forward _ e _ =>
    obtain ⟨j,q,dst⟩ := Dependencies.edge e
    rw [dst]
    obtain ⟨_,_,path⟩ := stops r.pos (r.trimmed v) j
    have aux {a c l} (t : Route b (arrows p v) a c l) (inside : a < b.vs.length) :
        c < b.vs.length := by
      induction t with
      | done => exact inside
      | step e _ ih => exact ih (real e.2.2)
    exact aux path (real q.loc)

/-- The list contains all and only actual terminal rows in the weak
component. In particular it has no dummy nodes from the graph's
infinite indexing type. -/
theorem inventory (r : Local b p ps right) (lt : x < b.vs.length)
    (t : Terminal b (arrows p v) x) :
    (order b p test v x).Nodup ∧ (order b p test v x).length ≤ componentSize h ∧
    ∀ y, y ∈ order b p test v x ↔
      y < b.vs.length ∧ Terminal b (arrows p v) y ∧ Connected (p.graph (arrows p v)) x y := by
  refine ⟨once,bound r,?_⟩
  intro y
  rw [contains]
  exact ⟨fun m => ⟨actual r lt m.2,targets r t m.2,m.2⟩,
    fun m => ⟨Nat.lt_of_lt_of_le m.1 r.inside,m.2.2⟩⟩

theorem all_shifts (r : Local b p ps right) (part : Partition b (available p) us)
    (lt : x < b.vs.length) (t : Terminal b (arrows p v) x)
    {f : Instructions}
    (plan : f.order = (instructions xs ys disp past dir (policy b p test scene follow)).order)
    {w : State} (same : arrows p v = arrows p w) (hi : i < (order b p test w x).length) :
    ∃ u ∈ us, ∃ k,
      let s := segment b h f u
      let chosen := s.view p v
      let a := s.assign p chosen (2*k)
      (s.sources chosen)[k]? = some (order b p test w x)[i] ∧
      a.input = Timing.input p (lead b p test w x) ∧ a.shift = i := by
  have at_i := List.getElem_mem hi
  rw [same] at t
  obtain ⟨inRange,term,_⟩ := ((inventory (test := test) r lt t).2.2 _).mp at_i
  obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp (part.vertices.symm.subset (List.mem_range.mpr inRange))
  rw [← same] at term
  obtain ⟨k,mk⟩ := List.mem_iff_getElem?.mp ((sources_iff r (part.paths a ma) f).mpr ⟨m,term⟩)
  exact ⟨a,ma,k,mk,consecutive r part ma plan same (2*k) (by rwa [Nat.mul_div_cancel_left _ (by decide)])
    (List.getElem?_eq_getElem hi)⟩

theorem Greedy.transfer {f g : Trimming.Graph} {vs : List Nat}
    (greedy : Greedy f vs) (eq : ∀ i ∈ vs, f i = g i) : Greedy g vs := by
  induction greedy with
  | nil => exact .nil
  | @next x xs ready _ ih =>
    have iff (j) : Free f (x::xs) j ↔ Free g (x::xs) j := by
      exact ⟨fun h y m a e => h _ m _ ((eq y m).trans e),
        fun h y m a e => h _ m _ ((eq y m).symm.trans e)⟩
    refine .next ?_ (ih (fun _ m => eq _ (.tail _ m)))
    rintro ⟨z,m,hz⟩
    exact (iff _).mp (ready ⟨z,m,(iff _).mpr hz⟩)

theorem greedy : Greedy (p.graph (arrows p v)) (order b p test v x) := by
  apply Greedy.transfer (choose test (view b p (arrows p v) x)).greedy
  intro z m
  exact if_pos ((choose test (view b p (arrows p v) x)).perm.subset m)

theorem Greedy.suffix {vs : List Nat} (greedy : Greedy g vs) (k : Nat) :
    Greedy g (vs.drop k) := by
  induction greedy generalizing k with
  | nil => simp; exact .nil
  | next ready rest ih =>
    cases k with
    | zero => exact .next ready rest
    | succ k => exact ih k

/-- With no available source, the functional graph forces cycle
execution in successor order. Deleting the first row frees its
successor, unless that dependency was a self-loop. -/
theorem Greedy.cycle_step {xs : List Nat} (greedy : Greedy g (x::xs))
    (nd : (x::xs).Nodup) (blocked : ¬Free g (x::xs) x) :
    ∃ a, g x = some a ∧ (a.dst = x ∨ xs.head? = some a.dst) := by
  cases greedy with
  | next ready rest =>
    let targets := xs.filterMap (fun j => (g j).map Arc.dst)
    have miss : ∃ z ∈ x::xs, z ∉ targets := by
      apply Classical.byContradiction
      intro no
      have sub : x::xs ⊆ targets := by
        intro z mz
        exact Classical.byContradiction (fun bad => no ⟨z,mz,bad⟩)
      have := Nat.le_trans (subset_length nd sub) (List.length_filterMap_le _ _)
      simp at this
      omega
    obtain ⟨z,mz,missing⟩ := miss
    have freed : Free g xs z := by
      intro j m a e he
      exact missing (List.mem_filterMap.mpr ⟨_,m,by simp [e,he]⟩)
    have old {j} (m : j ∈ x::xs) (now : Free g xs j) : ∃ a, g x = some a ∧ a.dst = j := by
      apply Classical.byContradiction
      intro no
      apply blocked
      apply ready
      refine ⟨j,m,?_⟩
      intro w mw a e he
      rcases List.mem_cons.mp mw with rfl|u
      · exact no ⟨a,e,he⟩
      · exact now w u a e he
    obtain ⟨a,e,eq⟩ := old mz freed
    refine ⟨a,e,?_⟩
    rcases List.mem_cons.mp mz with t|u
    · exact .inl (eq.trans t)
    right
    cases rest with
    | nil => contradiction
    | @next w ws ready' _ =>
      obtain ⟨b,hb,h⟩ := old (.tail _ (.head _)) (ready' ⟨z,u,freed⟩)
      obtain rfl := Option.some.inj (e.symm.trans hb)
      exact congrArg Option.some h.symm

section Physical

variable {p : Pool xs.length h} {bad : Nat → Bool} {W : Nat}

theorem owner_eq
    (r : Local (Dependencies.input xs ys past (disp past)) p ps right)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (hh : 4 ≤ h) (blue : Targets xs.length past)
    (mu : u ∈ us) (m : x ∈ u.vertices)
    (term : last (Dependencies.input xs ys past (disp past)) (arrows p v) z = x) :
    let b := Dependencies.input xs ys past (disp past)
    let plan := policy b p test scene follow
    let book := assignedBooking hh r blue us dir plan v
    book.owner (xs.length + z) = xs.length + lead b p test v x := by
  intro b plan book
  let f := instructions xs ys disp past dir plan
  have pm : f.order = (instructions xs ys disp past dir (policy b p test scene follow)).order := rfl
  change owner b p past v (proposed b p us f v) (xs.length + z) = _
  rw [owner,if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,
    term,head_key r part mu m pm]

theorem booked
    (r : Local (Dependencies.input xs ys past (disp past)) p ps right)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (hh : 4 ≤ h) (blue : Targets xs.length past)
    (mu : u ∈ us) (m : x ∈ u.vertices)
    (t : Terminal (Dependencies.input xs ys past (disp past)) (arrows p v) x) :
    let b := Dependencies.input xs ys past (disp past)
    let plan := policy b p test scene follow
    let book := assignedBooking hh r blue us dir plan v
    ∃ job ∈ book.jobs, job.key p = Timing.input p (lead b p test v x) ∧
      ∀ z < xs.length, Connected (p.graph (arrows p v)) x
        (last b (arrows p v) z) → xs.length + z ∈ job.visits := by
  intro b plan book
  have lt := vertex r part mu m
  have eq : book.owner (xs.length+x) = xs.length + lead b p test v x :=
    owner_eq r part hh blue mu m (last_eq r.pos (r.trimmed v) t)
  have covers := (book.covers (xs.length+x) (by omega)).1
  rw [eq] at covers
  refine ⟨_,covers,?_,?_⟩
  · simp [Booking.job,Job.key,Nat.not_lt_of_ge (Nat.le_add_right _ _)]
  intro z l active
  have vtx : x < b.vs.length := List.mem_range.mp (part.vertices.subset
    (List.mem_flatMap.mpr ⟨u,mu,m⟩))
  obtain ⟨u',mu',mem⟩ := List.mem_flatMap.mp (part.vertices.symm.subset
    (List.mem_range.mpr (actual r vtx active)))
  apply book.member.mpr
  rw [shared (test := test) (b := b) lt active]
  exact ⟨by omega,owner_eq r part hh blue mu' mem rfl⟩

/-- For an arbitrary local execution test, compile the policy into the
actual work object. At every trial, each physical terminal belongs to
a single ordered component with one booked job and consecutive ticks.
All visits of all its rows are covered by that job. -/
theorem compiled (vx : Valid xs) (vy : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (ne : ys ≠ []) (hh : 4 ≤ h) (hn : h ≤ xs.length) (enough : 24 ≤ W)
    (pre : Physical.Prepared xs ys disp h past bad ps p)
    (r : Local (Dependencies.input xs ys past (disp past)) p ps right)
    (part : Partition (Dependencies.input xs ys past (disp past)) (available p) us)
    (test : Test) (scene : State → Venue h) (follow : State → Nat → Bool → List Nat)
    (i : Nat) :
    let b := Dependencies.input xs ys past (disp past)
    let w := compileClock vx vy labels ne hh hn enough pre r part (policy b p test scene follow)
    let ss := (us.map (w.f.segment b)).map (localize b (extent h))
    let state := Windows.strip (corrections r.guide r.distinct ss) (w.stateAt i)
    let kept := p.kept w.trials i
    i ∈ p.trials w.trials → ∀ x < b.vs.length, Terminal b kept x →
      ∃ (rows : List Nat), rows.Nodup ∧ rows.length ≤ componentSize h ∧
        Greedy (p.graph kept) rows ∧
        (∀ y, y ∈ rows ↔ y < b.vs.length ∧ Terminal b kept y ∧ Connected (p.graph kept) x y) ∧
        ∃ job ∈ w.jobList i,
          (∀ z < xs.length, Connected (p.graph kept) x (last b kept z) →
            xs.length+z ∈ job.visits) ∧
          ∀ j, (hj : j < rows.length) → ∃ u ∈ us, ∃ k,
            let s := segment b h w.f u
            let localKeep := s.view p state
            let a := s.assign p localKeep (2*k)
            (s.sources localKeep)[k]? = some rows[j] ∧
            a.input = job.key p ∧ a.shift = j := by
  intro b w ss state kept mem x lt term
  let base := Windows.strip w.wheels (w.stateAt i)
  have read : arrows p state = kept := Domains.selected_view w mem
  have jobs : arrows p base = kept := Thinning.selected w mem
  have first : Terminal b (arrows p base) x := jobs.symm ▸ term
  have t := inventory (test := test) r lt first
  refine ⟨order b p test base x,t.1,t.2.1,?_,?_,?_⟩
  · rw [← jobs]
    exact greedy
  · intro y
    rw [t.2.2,jobs]
  obtain ⟨u,mu,m⟩ := List.mem_flatMap.mp (part.vertices.symm.subset (List.mem_range.mpr lt))
  have size := labels.length_eq
  rw [List.length_map,List.length_map] at size
  have blue := physical_targets size.symm ne pre
  let dir := (facing r.ok).choose
  let plan := policy b p test scene follow
  have pm : w.f.order = (instructions xs ys disp past dir plan).order := rfl
  obtain ⟨job,mj,key,cover⟩ := booked (dir := dir) (test := test) (scene := scene)
    (follow := follow) r part hh blue mu m first
  refine ⟨job,mj,?_,?_⟩
  · rwa [jobs] at cover
  intro j hj
  rw [key]
  exact all_shifts r part lt (show Terminal b (arrows p state) x by rwa [read])
    pm (read.trans jobs.symm) hj

end Physical

end BurntLimit.Rate.ComponentOrder
