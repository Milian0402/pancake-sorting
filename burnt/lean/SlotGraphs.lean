import Circuits

/-!
Physical graph construction for one side of the schedule. Each
contracted item has at most two slots. A slot belongs to a single
block and has one possible partner in each of two matchings. The
first matching represents cuts and the second contacts and joins.
-/
namespace BurntLimit.Blocks

variable {m R h : Nat}

/-- A loop at a vertex can connect different slots. No slot is
paired with itself. We need neither a degree bound for the full graph
nor one for the graphs between successive colors as input. -/
structure Slots (m R : Nat) where
  item : Nat → Nat
  ends : Nat → List Nat
  positions : ∀ v, (ends v).length ≤ 2
  atItem : ∀ x v, x ∈ ends v ↔ item x = v
  block : Nat → Nat
  used : Nat → List Nat
  once : ∀ j, (used j).Nodup
  size : ∀ j, (used j).length ≤ 2*R
  localSlot : ∀ j, ∀ x ∈ used j, block x = j
  mate : Bool → Nat → Option Nat
  paired : ∀ b x y, mate b x = some y →
    mate b y = some x ∧ x ≠ y ∧ block x < m ∧ x ∈ used (block x) ∧ block y = block x

namespace Slots

variable (f : Slots m R)

def neighbor (x : Nat) := (f.mate false x).toList ++ (f.mate true x).toList

def adj (v : Nat) := ((f.ends v).flatMap f.neighbor).map f.item

private theorem nei {x y : Nat} :
    y ∈ f.neighbor x ↔ ∃ b, f.mate b x = some y := by
  simp [neighbor,Bool.exists_bool]

theorem symmetric (v w : Nat) (m : w ∈ f.adj v) : v ∈ f.adj w := by
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,mx,p⟩ := List.mem_flatMap.mp my
  obtain ⟨b,e⟩ := (f.nei).mp p
  have eq := (f.atItem x v).mp mx
  exact List.mem_map.mpr ⟨x,List.mem_flatMap.mpr ⟨y,(f.atItem y _).mpr rfl,
    (f.nei).mpr ⟨b,(f.paired b x y e).1⟩⟩,eq⟩

theorem degree (v : Nat) : (f.adj v).length ≤ 4 := by
  rw [adj,List.length_map]
  apply Nat.le_trans (flat_bound _ _ (k := 2) ?_)
  · have := f.positions v
    omega
  intro x _
  unfold neighbor
  cases f.mate false x <;> cases f.mate true x <;> simp

def graph : Network m R where
  adj := f.adj
  degree := f.degree
  symmetric := f.symmetric
  support i := (f.used i).map f.item
  small i _ := by rw [List.length_map]; exact f.size _
  touching v := (f.ends v).map f.block
  slots v := by rw [List.length_map]; have := f.positions v; omega
  covers i _ v mv := by
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mv
    exact List.mem_map.mpr ⟨x,(f.atItem x _).mpr rfl,f.localSlot _ _ mx⟩

private def lower (b : Bool) (x : Nat) := decide (x < (f.mate b x).getD x)

def representatives (b : Bool) (i : Nat) := (f.used i).filter (f.lower b)

private theorem low {b : Bool} {i x : Nat} (hit : x ∈ f.representatives b i) :
    ∃ y, f.mate b x = some y ∧ x < y := by
  have e := (List.mem_filter.mp hit).2
  cases eq : f.mate b x with
  | none => simp [lower,eq] at e
  | some y => exact ⟨y,rfl,by simpa [lower,eq] using e⟩

theorem number (b : Bool) (i : Nat) : (f.representatives b i).length ≤ R := by
  let xs := f.representatives b i
  let other := fun x => (f.mate b x).getD x
  have inv (x) (hx : x ∈ xs) :
      f.mate b (other x) = some x ∧ other x ∈ f.used i ∧ x < other x := by
    obtain ⟨y,e,lt⟩ := f.low hx
    obtain ⟨rev,_,_,_,owner⟩ := f.paired _ _ _ e
    have same := f.localSlot _ _ (List.mem_filter.mp hx).1
    have used := (f.paired _ _ _ rev).2.2.2.1
    rw [owner,same] at used
    simpa [other,e] using And.intro rev (And.intro used lt)
  have incl : xs ++ xs.map other ⊆ f.used i := by
    refine List.append_subset.mpr ⟨List.filter_sublist.subset,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (inv x hx).2.1
  have nd : xs.Nodup := List.filter_sublist.nodup (f.once i)
  have fresh : (xs ++ xs.map other).Nodup := by
    refine List.nodup_append.mpr ⟨nd,List.pairwise_map.mpr ?_,?_⟩
    · refine List.Pairwise.imp_of_mem ?_ nd
      intro a b ma mb ne eq
      have q := (inv a ma).1
      rw [eq,(inv b mb).1] at q
      exact ne (Option.some.inj q.symm)
    · intro a ha z hz eq
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp hz
      have r := (inv x mx).1
      obtain ⟨y,e,lt⟩ := f.low ha
      rw [eq,r] at e
      have := Option.some.inj e
      have := (inv x mx).2.2
      omega
  have count := Tiles.Branches.length_le fresh incl
  rw [List.length_append,List.length_map] at count
  have := f.size i
  change xs.length ≤ R
  omega

private theorem mate_min {b : Bool} {x y : Nat} (e : f.mate b x = some y) :
    min x y ∈ f.representatives b (f.block x) ∧ f.block (min x y) = f.block x := by
  obtain ⟨rev,ne,_,here,same⟩ := f.paired _ _ _ e
  by_cases le : x < y
  · rw [Nat.min_eq_left (by omega)]
    exact ⟨List.mem_filter.mpr ⟨here,by simp [lower,e,le]⟩,rfl⟩
  · rw [Nat.min_eq_right (by omega),← same]
    have used := (f.paired _ _ _ rev).2.2.2.1
    exact ⟨List.mem_filter.mpr ⟨used,by simp [lower,rev]; omega⟩,rfl⟩

/-- The extra bit distinguishes the old and new copies of an edge,
even when both sides happen to match the very same slots. -/
def code (b : Bool) (x : Nat) := 2*x + b.toNat

def kind (d : Nat) := d%2 == 1

@[simp] theorem key_code (b : Bool) (x : Nat) : code b x / 2 = x := by
  cases b <;> simp [code] <;> omega

@[simp] theorem kind_code (b : Bool) (x : Nat) : kind (code b x) = b := by
  cases b <;> simp [code,kind] <;> omega

def dest (d : Nat) := f.item ((f.mate (kind d) (d/2)).getD (d/2))

def edge (d : Nat) := code (kind d) (min (d/2) ((f.mate (kind d) (d/2)).getD (d/2)))

theorem dest_eq {b : Bool} {x y : Nat} (e : f.mate b x = some y) :
    f.dest (code b x) = f.item y := by simp [dest,e]

theorem edge_eq {b : Bool} {x y : Nat} (e : f.mate b x = some y) :
    f.edge (code b x) = code b (min x y) := by simp [edge,e]

def owner (id : Nat) := f.block (id/2)

def side (color : Nat → Nat) (c i : Nat) := decide (color i < c)

def choose (color : Nat → Nat) (c x : Nat) :=
  let b := side color c (f.block x)
  if color (f.block x) = c then none
  else (f.mate b x).map (fun _ => code b x)

def out (color : Nat → Nat) (c v : Nat) := (f.ends v).filterMap (f.choose color c)

theorem mem_out {c v d : Nat} {color : Nat → Nat} : d ∈ f.out color c v ↔
    ∃ b x y, f.item x = v ∧ f.mate b x = some y ∧
      b = side color c (f.block x) ∧ color (f.block x) ≠ c ∧ d = code b x := by
  rw [out,List.mem_filterMap]
  constructor
  · rintro ⟨x,m,e⟩
    unfold choose at e
    dsimp only at e
    split at e
    · contradiction
    next diff =>
      cases eq : f.mate (side color c (f.block x)) x with
      | none => simp [eq] at e
      | some y =>
        simp only [eq,Option.map_some,Option.some.injEq] at e
        exact ⟨_,x,y,(f.atItem x v).mp m,eq,rfl,diff,e.symm⟩
  · rintro ⟨b,x,y,rfl,eq,rfl,diff,rfl⟩
    exact ⟨x,(f.atItem x _).mpr rfl,by simp [choose,eq,diff]⟩

private theorem same_slot {b : Bool} {x y u v : Nat}
    (a : f.mate b x = some y) (d : f.mate b u = some v)
    (eq : min x y = min u v) : x = u ∨ x = v := by
  have p := (f.paired _ _ _ a).1
  have q := (f.paired _ _ _ d).1
  by_cases first : x ≤ y
  · omega
  by_cases second : u ≤ v
  · have h : y = u := by omega
    rw [h,d] at p
    exact .inr (Option.some.inj p.symm)
  · have h : y = v := by omega
    rw [h,q] at p
    exact .inl (Option.some.inj p.symm)

def scene (color : Nat → Nat) : Scene f.graph where
  choices := f.out color
  dest := f.dest
  edge := f.edge
  owner := f.owner
  ids c j := (f.representatives (side color c j) j).map (code (side color c j))
  degree _ v := Nat.le_trans (List.length_filterMap_le _ _) (f.positions v)
  reverse := by
    intro c v d m
    obtain ⟨b,x,y,rfl,e,tag,diff,rfl⟩ := f.mem_out.mp m
    obtain ⟨rev,_,_,_,same⟩ := f.paired _ _ _ e
    refine ⟨code b y,f.mem_out.mpr ⟨b,y,x,(f.dest_eq e).symm,rev,?_,?_,rfl⟩,?_⟩
    · rw [same,tag]
    · rwa [same]
    · rw [f.edge_eq e,f.edge_eq rev,Nat.min_comm]
  incident := by
    intro c a d m z t n eq
    obtain ⟨b,x,y,rfl,e,_,_,rfl⟩ := f.mem_out.mp m
    obtain ⟨b',u,v,rfl,e',_,_,rfl⟩ := f.mem_out.mp n
    rw [f.edge_eq e,f.edge_eq e'] at eq
    have same := congrArg kind eq
    simp only [kind_code] at same
    rw [← same] at e' eq ⊢
    have key := congrArg (fun a => a/2) eq
    simp only [key_code] at key
    rw [f.dest_eq e']
    exact (f.same_slot e e' key).imp (congrArg _) (congrArg _)
  actual := by
    intro c v d m
    obtain ⟨b,x,y,rfl,e,_,_,rfl⟩ := f.mem_out.mp m
    rw [f.dest_eq e]
    exact List.mem_map.mpr ⟨y,List.mem_flatMap.mpr
      ⟨x,(f.atItem x _).mpr rfl,f.nei.mpr ⟨b,e⟩⟩,rfl⟩
  inside := by
    intro c v d m
    obtain ⟨b,x,y,rfl,e,_,_,rfl⟩ := f.mem_out.mp m
    rw [f.edge_eq e,owner,key_code,(f.mate_min e).2]
    exact (f.paired b x y e).2.2.1
  contains := by
    intro c v d m
    obtain ⟨b,x,y,rfl,e,tag,_,rfl⟩ := f.mem_out.mp m
    rw [f.edge_eq e,owner,key_code,(f.mate_min e).2,← tag]
    exact List.mem_map.mpr ⟨_,(f.mate_min e).1,rfl⟩
  cap := by
    intro c j
    rw [List.length_map]
    exact f.number _ _

open Pairing

/-- Only internal joins of a block need to occur. A join that was
cut to open a cycle or at a boundary between blocks may be absent.
All other paired slots must be adjacent in the original frame. -/
structure Placement (f : Slots m R) (frame : Frame) (hs : History) where
  position : Nat → Nat
  installed : History
  accepted : installed ⊆ hs
  actual : ∀ e ∈ installed,
    f.item (position e.1) = frame.item e.1 ∧ f.item (position e.2) = frame.item e.2 ∧
    f.mate true (position e.1) = some (position e.2)
  covers : ∀ b x y, f.mate b x = some y →
    (f.item y ∈ frame.base (f.item x) ∧ f.item x ∈ frame.base (f.item y)) ∨
    (b = true ∧ ∃ e ∈ installed, min x y = min (position e.1) (position e.2))

namespace Placement

variable {f : Slots m R} {frame : Frame} {hs : History} (p : f.Placement frame hs)

def name (e : Nat × Nat) := code true (min (p.position e.1) (p.position e.2))

def label (id : Nat) := p.installed.find? (fun e => p.name e == id)

theorem found {id : Nat} {e : Nat × Nat} (a : p.label id = some e) :
    e ∈ p.installed ∧ p.name e = id :=
  ⟨List.mem_of_find?_eq_some a,eq_of_beq (List.find?_some (p := fun e => p.name e == id) a)⟩

private theorem to_route {x y : Nat} {b : Bool} (pair : f.mate b x = some y) :
    Route frame (f.item x) (f.item y) 1 (p.label (code b (min x y))).toList := by
  cases t : p.label (code b (min x y)) with
  | none =>
    rcases p.covers b x y pair with ⟨e,d⟩ | ⟨rfl,z,hit,eq⟩
    · exact .old e d
    · exact False.elim ((List.find?_eq_none.mp t) z hit (by simp [name,eq]))
  | some e =>
    obtain ⟨m,eq⟩ := p.found t
    obtain ⟨left,right,real⟩ := p.actual e m
    unfold name at eq
    have kn := congrArg kind eq
    simp only [kind_code] at kn
    rw [← kn] at pair
    have same := congrArg (fun id => id/2) eq
    simp only [key_code] at same
    rcases f.same_slot pair real same.symm with a|a
    · rw [a,real] at pair
      have z := Option.some.inj pair
      rw [a,← z,left,right]
      exact .added _ _
    · have rev := (f.paired _ _ _ real).1
      rw [a,rev] at pair
      have z := Option.some.inj pair
      rw [a,← z,left,right]
      exact .backward _ _

def tags (color : Nat → Nat) : Tags (f.scene color) frame hs color where
  tag := p.label
  owner e := f.owner (p.name e)
  valid := fun _ _ h => p.accepted (p.found h).1
  unique := fun a b e u v => (p.found u).2.symm.trans (p.found v).2
  external := by
    intro c v d m e hit
    obtain ⟨b,x,y,rfl,pair,_,diff,rfl⟩ := f.mem_out.mp m
    rw [(p.found hit).2]
    change color (f.owner (f.edge (code b x))) ≠ c
    rw [f.edge_eq pair,owner,key_code,(f.mate_min pair).2]
    exact diff
  step := by
    intro c v d m
    obtain ⟨b,x,y,rfl,pair,_,_,rfl⟩ := f.mem_out.mp m
    change Route frame (f.item x) (f.dest (code b x)) 1 (p.label (f.edge (code b x))).toList
    rw [f.dest_eq pair, f.edge_eq pair]
    exact p.to_route pair

end Placement

variable {f : Slots m R}

theorem uses_vertex {x i : Nat} (a : x ∈ f.used i) : f.item x ∈ f.graph.support i :=
  List.mem_map.mpr ⟨_,a,rfl⟩

theorem owner_eq {c v d : Nat} {color : Nat → Nat} (m : d ∈ (f.scene color).choices c v) :
    f.owner (f.edge d) = f.block (d/2) := by
  obtain ⟨b,x,y,rfl,e,_,_,rfl⟩ := f.mem_out.mp m
  rw [f.edge_eq e,owner,key_code,key_code,(f.mate_min e).2]

theorem outside_at {c v x y : Nat} {b : Bool} {color : Nat → Nat}
    (m : code b x ∈ (f.scene color).choices c v) (paired : f.mate b x = some y) :
    v = f.item x ∧ f.item y ∈ f.graph.support (f.block x) ∧
    ((b = true ∧ color (f.block x) < c) ∨ (b = false ∧ c < color (f.block x))) := by
  obtain ⟨u,i,j,eq,_,role,diff,same⟩ := f.mem_out.mp m
  have a := congrArg (fun z => z/2) same
  have t := congrArg kind same
  simp only [key_code] at a
  simp only [kind_code] at t
  rw [← a] at eq role diff
  rw [← t] at role
  have rev := (f.paired _ _ _ paired).1
  have used := (f.paired _ _ _ rev).2.2.2.1
  rw [(f.paired _ _ _ paired).2.2.2.2] at used
  refine ⟨eq.symm,uses_vertex used,?_⟩
  rw [role]
  by_cases e : color (f.block x) < c
  · exact .inl ⟨decide_eq_true e,e⟩
  · exact .inr ⟨decide_eq_false e,by omega⟩

/-- Equal-color blocks are disjoint, and a short return within a
block cannot span an accepted join. -/
def Separate {frame : Frame} {hs : History} (p : f.Placement frame hs) (h : Nat)
    (color : Nat → Nat) (drop : Nat → Bool) : Prop :=
  let s := f.scene color
  ∀ i < m, ∀ j < m, color i = color j → drop i = false →
    ∀ x ∈ f.used i, ∀ y ∈ f.used j, ∀ ds, s.Walk (color i) (f.item x) (f.item y) ds →
      s.Survives drop ds →
      i = j ∧ ∀ k js, Route frame (f.item x) (f.item y) k js → k ≤ 2*R →
        (∀ e ∈ js, f.owner (p.name e) = i) → js.Nodup → js ⊆ hs →
        js = [] ∧ ∃ es : List Nat, es.Sublist ds ∧
          s.Walk (color i) (f.item x) (f.item y) es ∧ es.length < horizon h R ∧
          (p.tags color).joins es = [] ∧ Route frame (f.item x) (f.item y) es.length []

theorem isolate {C G : Nat} {frame : Frame} {hs : History}
    (hp : 0 < h) (rp : 0 < R)
    (f : Slots m R) (base : Nat → Nat) (bound : ∀ i < m, base i < C)
    (p : f.Placement frame hs) (safe : Sparse frame G hs)
    (room : horizon h R + 2*R ≤ G) :
    ∃ (color : Nat → Nat) (tests : Nat → List (List Nat)), Scene.Refines base color m ∧
      (∀ i < m, color i < C * palette (horizon h R) R) ∧
      Outside h R m tests ∧
      ∀ drop : Nat → Bool, (∀ i < m, drop i = false → ∀ t ∈ tests i, ∃ j ∈ t, drop j = true) →
        f.Separate p h color drop := by
  obtain ⟨color,order,size,sep⟩ :=
    Scene.refine_colors f.graph (horizon h R) C base bound
  let s := f.scene color
  refine ⟨color,_,order,size,s.outside color h,?_⟩
  intro drop hits
  have clear : s.Clear color (horizon h R) drop := ⟨hits⟩
  intro i hi j hj same keep x mx y my ds walk live
  have first := clear.disjoint (Scene.horizon_pos hp rp) sep hi hj same keep
    (uses_vertex mx) (uses_vertex my) walk live
  refine ⟨first,?_⟩
  intro k js path cap belongs nd sub
  exact (p.tags color).projection safe room hp rp clear hi keep (uses_vertex mx) path
    cap belongs nd sub walk live

/-- All surviving supports are disjoint in the outside graph at a
common color. A return to one support skips no internal join of its
length-bounded segments. The two sides can apply this independently. -/
theorem select {β : Type} {n C G : Nat} {frame : Frame} {hs : History}
    (hp : 0 < h) (rp : 0 < R)
    (bs : List (List (List β))) (total : bs.flatten.flatten.length ≤ n)
    (f : Slots bs.length R) (base : Nat → Nat) (bound : ∀ i < bs.length, base i < C)
    (p : f.Placement frame hs) (safe : Sparse frame G hs)
    (room : horizon h R + 2*R ≤ G) :
    ∃ (color : Nat → Nat) (drop : Nat → Bool),
      let s := f.scene color
      Scene.Refines base color bs.length ∧
      (∀ i < bs.length, color i < C * palette (horizon h R) R) ∧
      (dropped bs drop).flatten.flatten.length ≤ n/h ∧
      ∀ i < bs.length, ∀ j < bs.length, color i = color j → drop i = false →
        ∀ x ∈ f.used i, ∀ y ∈ f.used j, ∀ ds, s.Walk (color i) (f.item x) (f.item y) ds →
          s.Survives drop ds →
          i = j ∧ ∀ k js, Route frame (f.item x) (f.item y) k js → k ≤ 2*R →
            (∀ e ∈ js, f.owner (p.name e) = i) → js.Nodup → js ⊆ hs →
            js = [] ∧ ∃ es : List Nat, es.Sublist ds ∧
              s.Walk (color i) (f.item x) (f.item y) es ∧ es.length < horizon h R ∧
              (p.tags color).joins es = [] ∧ Route frame (f.item x) (f.item y) es.length [] := by
  obtain ⟨color,tests,order,size,outside,run⟩ := f.isolate hp rp base bound p safe room
  obtain ⟨drop,cost,hits⟩ := discard hp rp bs tests outside total
  exact ⟨color,drop,order,size,cost,run drop hits⟩

end BurntLimit.Blocks.Slots
