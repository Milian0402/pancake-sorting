import rate.Records

/-!
Physical slot supports of the packed blocks. The two matchings
inside a block are its opened cuts and installed bonds. The latter
are internal to its flattened visit list, including the row seams.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

namespace Supports

variable {bs : Group} {out : Int → Int} {x y z : Int} {c : Bool} {r : Nat}

def edges (out : Int → Int) (c : Bool) (b : Chain) :=
  if c then internal out b.flatten else openings out b.flatten

def allEdges (out : Int → Int) (c : Bool) (bs : Group) := bs.flatMap (edges out c)

def slotsOf (out : Int → Int) (b : Chain) := labelsOf (openings out b.flatten)

def stock (out : Int → Int) (bs : Group) := bs.flatMap (slotsOf out)

theorem contents (out : Int → Int) (bs : Group) :
    stock out bs = labelsOf (allEdges out false bs) := by
  simp [stock,allEdges,edges,labelsOf,List.map_flatMap]
  rfl

private theorem pairs (out : Int → Int) (bs : Group) (c : Bool) :
    ∃ es : Edges, allEdges out c bs = both es := by
  induction bs with
  | nil => exact ⟨[],rfl⟩
  | cons b bs ih =>
    obtain ⟨es,e⟩ := ih
    rw [show allEdges out c (b::bs) = edges out c b ++ allEdges out c bs from rfl,e]
    cases c with
    | false => exact ⟨b.flatten.map (fun x => (out x,-out (-x))) ++ es,
        by rw [both_append]; unfold both; rw [List.flatMap_map];rfl⟩
    | true => exact ⟨formed out b.flatten ++ es,by rw [both_append,(made_one _ _).1]; rfl⟩

theorem flip_edge (m : (-x,y) ∈ allEdges out c bs) :
    (-y,x) ∈ allEdges out c bs := by
  obtain ⟨es,e⟩ := pairs out bs c
  rw [e] at m ⊢
  obtain ⟨⟨a,b⟩,h,q⟩ := List.mem_flatMap.mp m
  refine List.mem_flatMap.mpr ⟨(a,b),h,?_⟩
  simp [PhaseRows.both,bond] at q ⊢
  grind

theorem different (nd : (labelsOf (allEdges out c bs)).Nodup)
    (m : (-x,y) ∈ allEdges out c bs) : x ≠ y := by
  obtain ⟨es,e⟩ := pairs out bs c
  rw [e] at m nd
  rw [both_ports] at nd
  obtain ⟨⟨a,b⟩,h,q⟩ := List.mem_flatMap.mp m
  have n : (ports (a,b)).Nodup := (List.pairwise_flatMap.mp nd).1 _ h
  simp [PhaseRows.both,bond] at q
  simp [ports] at n
  omega

theorem unique (nd : (labelsOf (allEdges out c bs)).Nodup)
    (p : (-x,y) ∈ allEdges out c bs) (q : (-x,z) ∈ allEdges out c bs) : y = z := by
  unfold labelsOf at nd
  generalize allEdges out c bs = es at *
  induction es with
  | nil => contradiction
  | cons e es ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp p with u|u <;> rcases List.mem_cons.mp q with v|v
    · exact (Prod.mk.inj (u.trans v.symm)).2
    · subst e; exact False.elim (nd.1 (List.mem_map.mpr ⟨_,v,rfl⟩))
    · subst e; exact False.elim (nd.1 (List.mem_map.mpr ⟨_,u,rfl⟩))
    · exact ih nd.2 u v

theorem present {b : Chain} (m : (-x,y) ∈ edges out c b) :
    x ∈ slotsOf out b ∧ y ∈ slotsOf out b := by
  have hit : x ∈ labelsOf (edges out c b) ∧ y ∈ labelsOf (edges out c b) := by
    have e : allEdges out c [b] = edges out c b := by simp [allEdges]
    have p := flip_edge (bs := [b]) (c := c) (out := out) (x := x) (y := y) (by rwa [e])
    rw [e] at p
    exact ⟨List.mem_map.mpr ⟨_,m,Int.neg_neg _⟩,List.mem_map.mpr ⟨_,p,Int.neg_neg _⟩⟩
  cases c with
  | false => exact hit
  | true =>
    by_cases h : b.flatten = []
    · simp [edges,h,internal] at m
    have sub : labelsOf (internal out b.flatten) ⊆ slotsOf out b :=
      (List.subset_append_left _ _).trans (row_ports out _ h).symm.subset
    exact ⟨sub hit.1,sub hit.2⟩

theorem labels_sub (bs : Group) (out : Int → Int) (c : Bool) :
    labelsOf (allEdges out c bs) ⊆ stock out bs := by
  intro x m
  obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨chain,mem,u⟩ := List.mem_flatMap.mp h
  have := present (out := out) (c := c) (x := -a) (y := b) (b := chain) (by simpa using u)
  exact List.mem_flatMap.mpr ⟨_,mem,this.1⟩

theorem labels_unique (nd : (stock out bs).Nodup) (c : Bool) :
    (labelsOf (allEdges out c bs)).Nodup := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    rw [stock,List.flatMap_cons,List.nodup_append] at nd
    have head : (labelsOf (edges out c b)).Nodup := by
      cases c with
      | false => exact nd.1
      | true =>
        by_cases ne : b.flatten = []
        · simp [edges,ne,internal,labelsOf]
        exact (List.nodup_append.mp ((row_ports out _ ne).nodup nd.1)).1
    rw [show allEdges out c (b::bs) = edges out c b ++ allEdges out c bs from rfl,
      show labelsOf (edges out c b ++ allEdges out c bs) =
        labelsOf (edges out c b) ++ labelsOf (allEdges out c bs) from List.map_append,
      List.nodup_append]
    refine ⟨head,ih nd.2.1,?_⟩
    intro x m y n
    have sub := labels_sub [b] out c
    simp only [allEdges,stock,List.flatMap_cons,List.flatMap_nil,List.append_nil] at sub
    exact nd.2.2 _ (sub m) _ (labels_sub bs out c n)

def owner (out : Int → Int) (bs : Group) (x : Int) :=
  bs.findIdx (fun b => decide (x ∈ slotsOf out b))

theorem located (nd : (stock out bs).Nodup) {j : Nat} (lt : j < bs.length)
    (m : x ∈ slotsOf out bs[j]) : owner out bs x = j := by
  induction bs generalizing j with
  | nil => contradiction
  | cons b bs ih =>
    cases j with
    | zero =>
      change x ∈ slotsOf out b at m
      simp [owner,List.findIdx_cons,m]
    | succ j =>
      rw [stock,List.flatMap_cons,List.nodup_append] at nd
      have u : x ∈ stock out bs := List.mem_flatMap.mpr ⟨_,List.getElem_mem (l := bs)
        (n := j) (Nat.lt_of_succ_lt_succ lt),m⟩
      have miss : x ∉ slotsOf out b := fun h => nd.2.2 _ h _ u rfl
      have next := ih nd.2.1 (Nat.lt_of_succ_lt_succ lt) m
      simp [owner,List.findIdx_cons,miss] at next ⊢
      exact next

theorem location (nd : (stock out bs).Nodup) (m : (-x,y) ∈ allEdges out c bs) :
    ∃ hj : owner out bs x < bs.length, x ∈ slotsOf out bs[owner out bs x] ∧
      owner out bs y = owner out bs x := by
  obtain ⟨b,hb,u⟩ := List.mem_flatMap.mp m
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨left,right⟩ := present u
  have p := located nd hj left
  have q := located nd hj right
  simp only [p,q]
  exact ⟨hj,left,trivial⟩

end Supports

end BurntLimit.Rate
