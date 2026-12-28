import OutsidePaths

/-!
Shortcuts in block supports. A route keeps exactly the list of joins
it traverses, preserving the original orientation of each pair as its
name. Initial edges need no tags. Only the joins have to be distinct
for the last-insertion argument to work.
-/
namespace BurntLimit.Blocks
open Pairing

variable {f : Frame} {G x y z u v k n : Nat} {hs js ts : History}

inductive Route (f : Frame) : Nat → Nat → Nat → History → Prop
  | here (x : Nat) : Route f x x 0 []
  | old {x y : Nat} : y ∈ f.base x → x ∈ f.base y → Route f x y 1 []
  | added (u v : Nat) : Route f (f.item u) (f.item v) 1 [(u,v)]
  | backward (u v : Nat) : Route f (f.item v) (f.item u) 1 [(u,v)]
  | seq {x y z p q hs ts} : Route f x y p hs → Route f y z q ts →
      Route f x z (p+q) (hs ++ ts)

namespace Route

theorem reverse (w : Route f x y k hs) : Route f y x k hs.reverse := by
  induction w with
  | here => exact .here _
  | old a b => exact .old b a
  | added => exact .backward _ _
  | backward => exact .added _ _
  | seq _ _ a b => rw [Nat.add_comm,List.reverse_append]; exact .seq b a

theorem path (w : Route f x y k js) (nd : (ends hs).Nodup) (sub : js ⊆ hs) :
    Within (f.side.adj hs) k x y := by
  induction w with
  | here => exact .here _ _
  | old a _ => exact .step (List.mem_append.mpr (.inl a)) (.here _ _)
  | added u v => exact .step (join_edges f (sub (.head _)) nd).1 (.here _ _)
  | backward u v => exact .step (join_edges f (sub (.head _)) nd).2 (.here _ _)
  | seq _ _ a b =>
    obtain ⟨le,ri⟩ := List.append_subset.mp sub
    exact join_paths (a le) (b ri)

private theorem cut (w : Route f x y k js) (hit : (u,v) ∈ js) :
    ∃ a b p q ls rs, ((a = f.item u ∧ b = f.item v) ∨ (a = f.item v ∧ b = f.item u)) ∧
      Route f x a p ls ∧ Route f b y q rs ∧ k = p+q+1 ∧ js = ls ++ (u,v) :: rs := by
  induction w with
  | here => contradiction
  | old => contradiction
  | added =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
    exact ⟨_,_,_,_,_,_,.inl ⟨rfl,rfl⟩,.here _,.here _,rfl,rfl⟩
  | backward =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
    exact ⟨_,_,_,_,_,_,.inr ⟨rfl,rfl⟩,.here _,.here _,rfl,rfl⟩
  | seq a b left right =>
    rcases List.mem_append.mp hit with hl | hr
    · obtain ⟨_,_,_,_,_,_,d,r,s,len,eq⟩ := left hl
      refine ⟨_,_,_,_,_,_,d,r,.seq s b,by omega,?_⟩
      rw [eq,List.append_assoc,List.cons_append]
    · obtain ⟨_,_,_,_,_,_,d,r,s,len,eq⟩ := right hr
      exact ⟨_,_,_,_,_,_,d,.seq a r,s,by omega,by rw [eq,List.append_assoc]⟩

end Route

structure Sparse (f : Frame) (G : Nat) (hs : History) : Prop where
  clean : (ends hs).Nodup
  tested : ∀ a b u v, hs = a ++ (u,v) :: b →
    ¬Within (f.side.adj b) G (f.item u) (f.item v)

theorem sparse_both {r : Roles} {cells : List (List Nat)} {l r' : Frame}
    (built : Built r (obstacles l.side r'.side G) cells hs) (nd : (ends hs).Nodup) :
    Sparse l G hs ∧ Sparse r' G hs := by
  constructor
  · exact ⟨nd,fun _ _ _ _ h => (last_join (h ▸ built)).1⟩
  · exact ⟨nd,fun _ _ _ _ h => (last_join (h ▸ built)).2⟩

namespace Sparse

private theorem tail (safe : Sparse f G ((u,v)::hs)) : Sparse f G hs := by
  refine ⟨(List.nodup_cons.mp (List.nodup_cons.mp safe.clean).2).2,?_⟩
  intro a b x y e
  exact safe.tested ((u,v)::a) b x y (by rw [e,List.cons_append])

/-- Remove the newest join on the route and read the rest in the
earlier graph. Neither a simple vertex path nor a simple base-edge
trail is necessary. A zero-length return is included. -/
theorem closed (safe : Sparse f G hs) (w : Route f x x k js)
    (bound : k ≤ G+1) (nd : js.Nodup) (sub : js ⊆ hs) : js = [] := by
  induction hs with
  | nil => exact List.eq_nil_of_subset_nil sub
  | cons e hs ih =>
    obtain ⟨u,v⟩ := e
    by_cases hit : (u,v) ∈ js
    · obtain ⟨a,b,p,q,ls,rs,d,r,t,size,eq⟩ := w.cut hit
      have far := safe.tested [] hs u v rfl
      rw [eq] at nd sub
      obtain ⟨_,rights,apart⟩ := List.nodup_append.mp nd
      have left : ls ⊆ hs := by
        intro z mz
        have m := sub (List.mem_append.mpr (.inl mz))
        exact (List.mem_cons.mp m).resolve_left (apart _ mz _ (.head _))
      have right : rs ⊆ hs := by
        intro z mz
        have m := sub (List.mem_append.mpr (.inr (.tail _ mz)))
        exact (List.mem_cons.mp m).resolve_left (fun e => (List.nodup_cons.mp rights).1 (e ▸ mz))
      have path := join_paths (t.path safe.tail.clean right) (r.path safe.tail.clean left)
      have reverse := join_paths (r.reverse.path safe.tail.clean
        (fun _ m => left (List.mem_reverse.mp m))) (t.reverse.path safe.tail.clean
        (fun _ m => right (List.mem_reverse.mp m)))
      rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (far (farther reverse (by omega))).elim
      · exact (far (farther path (by omega))).elim
    · apply ih safe.tail
      intro z m
      exact (List.mem_cons.mp (sub m)).resolve_left (fun e => hit (e ▸ m))

/-- The alternating support of a cycle of words has two edges per
visit, including the wraparound join. -/
theorem long {β : Type} {h W : Nat} {cycle : List (List β)}
    (safe : Sparse f G hs) (size : 2*(h*W) ≤ G+1)
    (row : ∀ a ∈ cycle, a ≠ [] ∧ a.length ≤ W)
    (w : Route f x x (2*cycle.flatten.length) js)
    (linked : js ≠ []) (nd : js.Nodup) (sub : js ⊆ hs) : h < cycle.length := by
  apply Nat.lt_of_not_ge
  intro short
  have count := Nat.le_trans (flatten_bounds row).2 (Nat.mul_le_mul_right _ short)
  exact linked (safe.closed w (Nat.le_trans (Nat.mul_le_mul_left 2 count) size) nd sub)

theorem shortcut (safe : Sparse f G hs)
    (inside : Route f x y k js) (outside : Route f x y n ts)
    (short : k+n ≤ G+1) (nd : (js ++ ts).Nodup) (sub : js ++ ts ⊆ hs) :
    js = [] ∧ ts = [] := by
  have perm := (List.reverse_perm ts).append_left js
  have clean := perm.symm.nodup nd
  have empty := safe.closed (.seq inside outside.reverse) short clean
    (fun _ m => sub (perm.mem_iff.mp m))
  simpa using empty

end Sparse

variable {m R h : Nat} {g : Network m R} {s : Scene g}
  {color : Nat → Nat} {drop : Nat → Bool} {ds : List Nat} {i c : Nat}

/-- Connect the edge IDs of the outside graph to the accepted joins.
The label of an old edge is none. Different parallel edges get
different IDs. No join used by a block has its own block color in
the outside graph. -/
structure Tags (s : Scene g) (f : Frame) (hs : History) (color : Nat → Nat) where
  tag : Nat → Option (Nat × Nat)
  owner : Nat × Nat → Nat
  valid : ∀ a e, tag a = some e → e ∈ hs
  unique : ∀ a b e, tag a = some e → tag b = some e → a = b
  external : ∀ c x, ∀ d ∈ s.choices c x, ∀ e, tag (s.edge d) = some e → color (owner e) ≠ c
  step : ∀ c x, ∀ d ∈ s.choices c x, Route f x (s.dest d) 1 (tag (s.edge d)).toList

namespace Tags

variable (q : Tags s f hs color)

private theorem distinct {xs : List Nat} (nd : xs.Nodup) : (xs.filterMap q.tag).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨avoid,d⟩ := List.nodup_cons.mp nd
    rw [List.filterMap_cons]
    cases t : q.tag x with
    | none => exact ih d
    | some e =>
      refine List.nodup_cons.mpr ⟨?_,ih d⟩
      intro hit
      obtain ⟨a,ma,e'⟩ := List.mem_filterMap.mp hit
      have := q.unique a x e e' t
      exact avoid (this ▸ ma)

def joins (ds : List Nat) := (ds.map s.edge).filterMap q.tag

theorem path (p : s.Walk c x y ds) : Route f x y ds.length (q.joins ds) := by
  induction p with
  | stop => exact .here _
  | @go x y a t first _ ih =>
    have step := Route.seq (q.step _ _ _ first) ih
    rw [Nat.add_comm] at step
    unfold joins at *
    rw [List.map_cons,List.filterMap_cons]
    cases he : q.tag (s.edge a) <;> rw [he] at step <;> exact step

theorem avoids (p : s.Walk c x y ds) {e : Nat × Nat} (used : e ∈ q.joins ds) :
    color (q.owner e) ≠ c := by
  obtain ⟨id,m,eq⟩ := List.mem_filterMap.mp used
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,mt⟩ := p.dart hd
  exact q.external c t d mt e eq

/-- A surviving connection between two occurrences on one support
cannot bypass an internal join. Furthermore it admits a simple
outside route using only the original edges of the frame. -/
theorem projection_at {L : Nat} (safe : Sparse f G hs) (room : L + 2*R ≤ G)
    (pos : 0 < L)
    (clear : s.Clear color (L) drop)
    (hi : i < m) (keep : drop i = false) (start : x ∈ g.support i)
    (inside : Route f x y k js) (short : k ≤ 2*R)
    (owned : ∀ e ∈ js, q.owner e = i) (nd : js.Nodup) (sub : js ⊆ hs)
    (outside : s.Walk (color i) x y ds) (live : s.Survives drop ds) :
    js = [] ∧ ∃ es : List Nat, es.Sublist ds ∧ s.Walk (color i) x y es ∧
      es.length < L ∧ q.joins es = [] ∧ Route f x y es.length [] := by
  obtain ⟨es,subset,step,d⟩ := outside.simple
  have cap := clear.short pos hi keep start step (live.sub subset) d
  have all : (js ++ q.joins es).Nodup := by
    refine List.nodup_append.mpr ⟨nd,q.distinct d,?_⟩
    intro a ma b mb same
    subst b
    exact q.avoids step mb (congrArg color (owned a ma))
  have small : js ++ q.joins es ⊆ hs := by
    refine List.append_subset.mpr ⟨sub,?_⟩
    intro e me
    obtain ⟨id,_,eq⟩ := List.mem_filterMap.mp me
    exact q.valid id e eq
  have path' := q.path step
  obtain ⟨inj,outj⟩ := safe.shortcut inside path' (by omega) all small
  rw [outj] at path'
  exact ⟨inj,es,subset,step,cap,outj,path'⟩

theorem projection (safe : Sparse f G hs) (room : horizon h R + 2*R ≤ G)
    (hp : 0 < h) (rp : 0 < R)
    (clear : s.Clear color (horizon h R) drop)
    (hi : i < m) (keep : drop i = false) (start : x ∈ g.support i)
    (inside : Route f x y k js) (short : k ≤ 2*R)
    (owned : ∀ e ∈ js, q.owner e = i) (nd : js.Nodup) (sub : js ⊆ hs)
    (outside : s.Walk (color i) x y ds) (live : s.Survives drop ds) :
    js = [] ∧ ∃ es : List Nat, es.Sublist ds ∧ s.Walk (color i) x y es ∧
      es.length < horizon h R ∧ q.joins es = [] ∧ Route f x y es.length [] := by
  exact q.projection_at safe room (Scene.horizon_pos hp rp) clear hi keep start inside short
    owned nd sub outside live

end Tags

/-- The factor 2 counts a cut and its following contact or join.
On a cycle the last contact is the wraparound join. -/
def Circuit {β : Type} (f : Frame) (hs : History) (rows : List (List β)) :=
  ∃ x js, Route f x x (2*rows.flatten.length) js ∧ js ≠ [] ∧ js.Nodup ∧ js ⊆ hs

/-- Apply the decomposition directly to cycles of an accepted join
history. The row-count lower bound is now a conclusion. -/
theorem divide_circuits {β : Type} {W : Nat} (hp : 0 < h)
    (safe : Sparse f G hs) (room : 2*(h*W) ≤ G+1)
    (paths cycles : List (List (List β)))
    (closed : ∀ c ∈ cycles, Circuit f hs c)
    (row : ∀ x ∈ (paths ++ cycles).flatten, x ≠ [] ∧ x.length ≤ W)
    (total : (paths ++ cycles).flatten.flatten.length ≤ n) :
    ∃ gs : List (List (List (List β))), gs.map List.flatten = paths ++ cycles ∧
      (∀ b ∈ gs.flatten, b ≠ [] ∧ b.length ≤ h ∧ b.flatten.length ≤ h*W) ∧
      gs.flatten.length ≤ paths.length + 2*(n/h) := by
  apply divide_groups hp paths cycles _ row total
  intro c mc
  obtain ⟨_,_,walk,live,d,sub⟩ := closed c mc
  apply safe.long room _ walk live d sub
  intro x mx
  exact row x (List.mem_flatten.mpr ⟨c,List.mem_append.mpr (.inr mc),mx⟩)

end BurntLimit.Blocks
