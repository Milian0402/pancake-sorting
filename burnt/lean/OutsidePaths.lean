import Coloring
import Discard

/-!
The outside graph seen when a color is processed. A dart is an oriented
edge with a physical edge name, so parallel edges are distinguishable.
At degree at most two, a first dart determines a simple path of any
specified positive length if one exists. Thus one test per first dart
is enough even when a support vertex is visited repeatedly.
-/
namespace BurntLimit.Blocks

variable {m R h L : Nat} {g : Network m R}

/-- At each color, at most R outside edges can be supplied by a given
block. The owner of a dart is the block of its undirected edge. -/
structure Scene (g : Network m R) where
  choices : Nat → Nat → List Nat
  dest : Nat → Nat
  edge : Nat → Nat
  owner : Nat → Nat
  ids : Nat → Nat → List Nat
  degree : ∀ c x, (choices c x).length ≤ 2
  reverse : ∀ c x, ∀ e ∈ choices c x, ∃ d ∈ choices c (dest e), edge d = edge e
  incident : ∀ c x, ∀ e ∈ choices c x, ∀ y, ∀ d ∈ choices c y, edge e = edge d →
    x = y ∨ x = dest d
  actual : ∀ c x, ∀ e ∈ choices c x, dest e ∈ g.adj x
  inside : ∀ c x, ∀ e ∈ choices c x, owner (edge e) < m
  contains : ∀ c x, ∀ e ∈ choices c x, edge e ∈ ids c (owner (edge e))
  cap : ∀ c j, (ids c j).length ≤ R

namespace Scene
open Pairing

variable {s : Scene g} {c x y z i j a b : Nat} {ds es : List Nat}

inductive Walk (s : Scene g) (c : Nat) : Nat → Nat → List Nat → Prop
  | stop (x : Nat) : Walk s c x x []
  | go {x y d ds} : d ∈ s.choices c x → Walk s c (s.dest d) y ds → Walk s c x y (d :: ds)

theorem Walk.near (w : Walk s c x y ds) : Within g.adj ds.length x y := by
  induction w with
  | stop => exact .here _ _
  | go first _ ih => exact .step (s.actual _ _ _ first) ih

theorem Walk.dart (w : Walk s c x y ds) (ma : a ∈ ds) : ∃ t, a ∈ s.choices c t := by
  induction w with
  | stop => contradiction
  | go first _ ih =>
    rcases List.mem_cons.mp ma with rfl|u
    · exact ⟨_,first⟩
    · exact ih u

theorem Walk.initial (w : Walk s c x y ds) (le : L ≤ ds.length) :
    ∃ t, Walk s c x t (ds.take L) := by
  induction w generalizing L with
  | stop =>
    have : L = 0 := by simpa using le
    subst L
    exact ⟨_,.stop _⟩
  | go first _ ih =>
    cases L with
    | zero => exact ⟨_,.stop _⟩
    | succ L =>
      obtain ⟨t,take⟩ := ih (L := L) (by simpa using le)
      exact ⟨t,.go first take⟩

private theorem unique_exit {o t u : Nat} {xs : List Nat} (few : xs.length ≤ 2)
    (first : o ∈ xs) (second : t ∈ xs) (third : u ∈ xs)
    (left : t ≠ o) (right : u ≠ o) : t = u := by
  by_cases e : t = u
  · exact e
  have nd : [t,u,o].Nodup := by simp [e,left,right]
  have sub : [t,u,o] ⊆ xs := by simpa [List.cons_subset] using And.intro second (And.intro third first)
  have := Tiles.Branches.length_le nd sub
  simp at this
  omega

/-- At each later vertex the reverse of the preceding dart is present
and forbidden to a trail. There is at most one remaining exit. -/
theorem Walk.unique (p : Walk s c x y ds) (q : Walk s c x z es)
    (same : ds.length = es.length) (pd : (ds.map s.edge).Nodup)
    (qd : (es.map s.edge).Nodup) (start : ds.head? = es.head?) : ds = es := by
  induction p generalizing es with
  | stop => exact (List.eq_nil_of_length_eq_zero same.symm).symm
  | @go x y d ds step p ih =>
    cases q with
    | stop => contradiction
    | @go _ _ e es _ q =>
      have eq : d = e := Option.some.inj start
      subst e
      rw [List.map_cons,List.nodup_cons] at pd qd
      apply congrArg (List.cons d)
      apply ih q (Nat.succ.inj same) pd.2 qd.2
      obtain ⟨r,mr,back⟩ := s.reverse _ _ _ step
      cases ds with
      | nil =>
        have : es = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj same).symm
        exact this.symm ▸ rfl
      | cons a t =>
        cases es with
        | nil => simp at same
        | cons b u =>
          have ha : a ∈ s.choices c (s.dest d) := by cases p; assumption
          have hb : b ∈ s.choices c (s.dest d) := by cases q; assumption
          have diff₁ : a ≠ r := fun hit => pd.1 (List.mem_map.mpr ⟨a,.head _,hit ▸ back⟩)
          have diff₂ : b ≠ r := fun hit => qd.1 (List.mem_map.mpr ⟨b,.head _,hit ▸ back⟩)
          exact congrArg some (unique_exit (s.degree _ _) mr ha hb diff₁ diff₂)

theorem Walk.suffix (p : Walk s c x y ds) (visit : z ∈ x :: ds.map s.dest) :
    ∃ es : List Nat, es.Sublist ds ∧ Walk s c z y es ∧
      (z :: es.map s.dest).Sublist (x :: ds.map s.dest) := by
  induction p with
  | stop v =>
    have eq := List.mem_singleton.mp visit
    subst z
    exact ⟨[],.slnil,.stop _,.refl _⟩
  | @go x y a t first w ih =>
    rcases List.mem_cons.mp visit with rfl|later
    · exact ⟨_,.refl _,.go first w,.refl _⟩
    obtain ⟨es,sub,walk,nodes⟩ := ih later
    exact ⟨_,sub.cons a,walk,nodes.cons _⟩

private theorem simple_vertices (p : Walk s c x y ds) :
    ∃ es : List Nat, es.Sublist ds ∧ Walk s c x y es ∧ (x :: es.map s.dest).Nodup := by
  induction p with
  | stop => exact ⟨[],.slnil,.stop _,by simp⟩
  | @go x y a t first _ ih =>
    obtain ⟨es,sub,walk,nd⟩ := ih
    by_cases hit : x ∈ s.dest a :: es.map s.dest
    · obtain ⟨us,small,w,nodes⟩ := walk.suffix hit
      exact ⟨_,(small.trans sub).cons a,w,nodes.nodup nd⟩
    exact ⟨_,sub.cons_cons a,.go first walk,List.nodup_cons.mpr ⟨hit,nd⟩⟩

private theorem endpoint (p : Walk s c y z ds) (start : a ∈ s.choices c x)
    (used : s.edge a ∈ ds.map s.edge) : x ∈ y :: ds.map s.dest := by
  induction p with
  | stop => contradiction
  | @go y z b us first _ ih =>
    rw [List.map_cons] at used
    rcases List.mem_cons.mp used with eq | e
    · rcases s.incident c _ a start y b first eq with rfl | rfl
      · exact .head _
      · exact .tail _ (.head _)
    · exact .tail _ (ih e)

private theorem distinct_edges (p : Walk s c x y ds) (nd : (x :: ds.map s.dest).Nodup) :
    (ds.map s.edge).Nodup := by
  induction p with
  | stop => simp
  | go first w ih =>
    obtain ⟨avoid,tail⟩ := List.nodup_cons.mp nd
    exact List.nodup_cons.mpr ⟨fun hit => avoid (endpoint w first hit),ih tail⟩

/-- Deleting loops does not pass through a new block. -/
theorem Walk.simple (p : Walk s c x y ds) :
    ∃ es : List Nat, es.Sublist ds ∧ Walk s c x y es ∧ (es.map s.edge).Nodup := by
  obtain ⟨es,sub,w,nd⟩ := simple_vertices p
  exact ⟨_,sub,w,distinct_edges w nd⟩

def sequence (s : Scene g) (ds : List Nat) := (ds.map s.edge).map s.owner

theorem Walk.capacity (p : Walk s c x y ds) (nd : (ds.map s.edge).Nodup) (j : Nat) :
    (s.sequence ds).count j ≤ R := by
  rw [sequence,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  apply Nat.le_trans _ (s.cap c j)
  refine Tiles.Branches.length_le (List.filter_sublist.nodup nd) ?_
  intro e me
  obtain ⟨m,hit⟩ := List.mem_filter.mp me
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp m
  have eq : s.owner (s.edge d) = j := eq_of_beq hit
  obtain ⟨t,mt⟩ := p.dart hd
  rw [← eq]
  exact s.contains _ _ _ mt

theorem Walk.owner_lt (p : Walk s c x y ds) (owner : j ∈ s.sequence ds) : j < m := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp owner
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  obtain ⟨t,mt⟩ := p.dart hd
  exact s.inside _ _ _ mt

/-- One candidate path from a specified dart. -/
def Attempt (s : Scene g) (c x L d : Nat) (ds : List Nat) :=
  ds.length = L ∧ ds.head? = some d ∧ (ds.map s.edge).Nodup ∧ ∃ y, Walk s c x y ds

open scoped Classical

noncomputable def test (s : Scene g) (c x L d : Nat) :=
  if h : ∃ ds, s.Attempt c x L d ds then [s.sequence h.choose] else []

private theorem test_sound {t : List Nat} (hit : t ∈ s.test c x L a) :
    ∃ ds, s.Attempt c x L a ds ∧ t = s.sequence ds := by
  unfold test at hit
  split at hit
  next h => exact ⟨_,h.choose_spec,List.mem_singleton.mp hit⟩
  next => contradiction

private theorem tested (p : s.Attempt c x L a ds) : s.sequence ds ∈ s.test c x L a := by
  have h : ∃ es, s.Attempt c x L a es := ⟨_,p⟩
  rw [test,dif_pos h,List.mem_singleton]
  obtain ⟨len,head,nd,_,w⟩ := p
  obtain ⟨le,he,unique,_,t⟩ := h.choose_spec
  exact congrArg s.sequence (w.unique t (len.trans le.symm) nd unique (head.trans he.symm))

noncomputable def tests (s : Scene g) (color : Nat → Nat) (L i : Nat) :=
  (g.support i).flatMap (fun x =>
    (s.choices (color i) x).flatMap (s.test (color i) x L))

theorem test_budget (s : Scene g) (color : Nat → Nat) (hi : i < m) :
    (s.tests color L i).length ≤ 4*R := by
  apply Nat.le_trans (flat_bound _ _ (k := 2) ?_)
  · have := g.small i hi
    omega
  intro x _
  apply Nat.le_trans (flat_bound _ _ (k := 1) ?_)
  · rw [Nat.mul_one]
    exact s.degree _ _
  intro d _
  unfold test
  split <;> simp

theorem from_test {color : Nat → Nat} {t : List Nat} (hit : t ∈ s.tests color L i) :
    t.length = L ∧ (∀ j ∈ t, j < m) ∧ (∀ j, t.count j ≤ R) := by
  obtain ⟨x,_,e⟩ := List.mem_flatMap.mp hit
  obtain ⟨d,_,e⟩ := List.mem_flatMap.mp e
  obtain ⟨ds,⟨len,_,nd,_,w⟩,rfl⟩ := test_sound e
  exact ⟨by simp [sequence,len],fun _ m => w.owner_lt m,w.capacity nd⟩

theorem outside (s : Scene g) (color : Nat → Nat) (h : Nat) :
    Outside h R m (s.tests color (horizon h R)) := by
  refine ⟨fun _ hi => s.test_budget color hi,?_,?_,?_⟩
  · exact fun _ _ _ e => Nat.le_of_eq (from_test e).1.symm
  · exact fun _ _ _ e => (from_test e).2.1
  · exact fun _ _ _ e => (from_test e).2.2

def Survives (s : Scene g) (drop : Nat → Bool) (ds : List Nat) :=
  ∀ d ∈ ds, drop (s.owner (s.edge d)) = false

theorem Survives.sub {drop : Nat → Bool} (live : s.Survives drop ds)
    (sub : es.Sublist ds) : s.Survives drop es :=
  fun _ m => live _ (sub.subset m)

structure Clear (s : Scene g) (color : Nat → Nat) (L : Nat) (drop : Nat → Bool) : Prop where
  cuts : ∀ i < m, drop i = false → ∀ t ∈ s.tests color L i, ∃ j ∈ t, drop j = true

variable {color : Nat → Nat} {drop : Nat → Bool}

/-- The fixed list of tests rules out any surviving simple outside
path at or beyond the horizon. -/
theorem Clear.short (safe : s.Clear color L drop) (pos : 0 < L)
    (hi : i < m) (keep : drop i = false) (start : x ∈ g.support i)
    (p : Walk s (color i) x y ds) (live : s.Survives drop ds)
    (nd : (ds.map s.edge).Nodup) : ds.length < L := by
  by_cases le : L ≤ ds.length
  · obtain ⟨t,take⟩ := p.initial le
    have d := ((List.take_sublist L ds).map s.edge).nodup nd
    have len := List.length_take_of_le le
    have clean := live.sub (List.take_sublist L ds)
    generalize ds.take L = es at take d len clean
    cases es with
    | nil => simp at len; omega
    | cons e es =>
      have first : e ∈ s.choices (color i) x := by cases take; assumption
      have a : s.Attempt (color i) x L e (e::es) := ⟨len,rfl,d,t,take⟩
      have hit : s.sequence (e::es) ∈ s.tests color L i :=
        List.mem_flatMap.mpr ⟨_,start,List.mem_flatMap.mpr ⟨_,first,tested a⟩⟩
      obtain ⟨j,hj,bad⟩ := safe.cuts i hi keep _ hit
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      rw [clean q hq] at bad
      contradiction
  · omega

/-- Different surviving blocks of the same color have no outside
connection, even allowing repeated vertices and repeated edges. -/
theorem Clear.disjoint (safe : s.Clear color L drop) (pos : 0 < L)
    (sep : ∀ i < m, ∀ j < m, color i = color j →
      ∀ x ∈ g.support i, ∀ y ∈ g.support j, Within g.adj L x y → i = j) (hi : i < m) (hj : j < m)
    (same : color i = color j) (keep : drop i = false)
    (start : x ∈ g.support i) (stop : y ∈ g.support j)
    (p : Walk s (color i) x y ds) (live : s.Survives drop ds) : i = j := by
  obtain ⟨es,sub,w,nd⟩ := p.simple
  have short := safe.short pos hi keep start w (live.sub sub) nd
  exact sep i hi j hj same _ start _ stop (farther w.near (by omega))

structure Refines (base color : Nat → Nat) (m : Nat) : Prop where
  order : ∀ i < m, ∀ j < m, base i < base j → color i < color j

/-- Subdivide each class by the same palette. The resulting integer
clocks preserve every strict comparison of original classes. -/
theorem refine_colors (g : Network m R) (L C : Nat) (base : Nat → Nat)
    (bound : ∀ i < m, base i < C) :
    ∃ color : Nat → Nat, Refines base color m ∧
      (∀ i < m, color i < C * palette L R) ∧
      (∀ i < m, ∀ j < m, color i = color j →
        ∀ x ∈ g.support i, ∀ y ∈ g.support j, Within g.adj L x y → i = j) := by
  obtain ⟨sub,sep⟩ := g.paint L
  let color := fun i => base i * palette L R + sub i
  have above {i a} (hi : i < m) (gt : base i < a) : color i < a * palette L R := by
    have big := Nat.mul_le_mul_right (palette L R) gt
    rw [Nat.succ_mul] at big
    have t := sep.small i hi
    unfold color
    omega
  have order (i) (hi : i < m) (j) (_ : j < m) (gt : base i < base j) : color i < color j :=
    Nat.lt_of_lt_of_le (above hi gt) (Nat.le_add_right _ _)
  refine ⟨color,⟨order⟩,fun i hi => above hi (bound i hi),?_⟩
  intro i hi j hj eq
  have same : base i = base j := by
    by_cases small : base i < base j
    · exact False.elim ((Nat.ne_of_lt (order _ hi _ hj small)) eq)
    by_cases big : base j < base i
    · exact False.elim ((Nat.ne_of_lt (order _ hj _ hi big)) eq.symm)
    omega
  unfold color at eq
  rw [same] at eq
  exact sep.far _ hi _ hj (Nat.add_left_cancel eq)

theorem horizon_pos (hp : 0 < h) (rp : 0 < R) : 0 < horizon h R :=
  have pd := Nat.mul_pos hp (show 0 < 1+4*R by omega)
  Nat.mul_pos (Nat.mul_pos pd pd) rp

/-- Bounded class refinement and the weighted omission estimate.
The outside graph may depend on the entire new ordering of classes. -/
theorem separate {β : Type} {n C : Nat} (hp : 0 < h) (rp : 0 < R)
    (bs : List (List (List β))) (total : bs.flatten.flatten.length ≤ n)
    (g : Network bs.length R) (base : Nat → Nat) (bound : ∀ i < bs.length, base i < C)
    (outsideGraph : (Nat → Nat) → Scene g) :
    ∃ (color : Nat → Nat) (drop : Nat → Bool),
      let s := outsideGraph color
      Refines base color bs.length ∧
      (∀ i < bs.length, color i < C * palette (horizon h R) R) ∧
      (dropped bs drop).flatten.flatten.length ≤ n/h ∧
      s.Clear color (horizon h R) drop ∧
      ∀ i < bs.length, ∀ j < bs.length, color i = color j → drop i = false →
        ∀ x ∈ g.support i, ∀ y ∈ g.support j, ∀ ds, Walk s (color i) x y ds →
          s.Survives drop ds → i = j := by
  obtain ⟨clock,order,small,sep⟩ := refine_colors g (horizon h R) C base bound
  let s := outsideGraph clock
  obtain ⟨reject,cost,cuts⟩ := discard hp rp bs _ (s.outside clock h) total
  have clear : s.Clear clock (horizon h R) reject := ⟨cuts⟩
  exact ⟨clock,reject,order,small,cost,clear,fun _ hi _ hj same keep _ hx _ hy _ p live =>
    clear.disjoint (horizon_pos hp rp) sep hi hj same keep hx hy p live⟩

end BurntLimit.Blocks.Scene
