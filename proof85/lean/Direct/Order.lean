import Direct.Strategy

/-!
Preimages with incompatible orders cannot both be realized.
These lemmas relate order in a partial view to order in the full
permutation, and certify backwards steps along already visible contacts.
-/
namespace Pancakes.Direct.Boost
open List Tok

variable {a : Net} {p q l r marks u v : Row} {n i j k x y z d : Nat} {w : Tally}
    {ts us vs : View} {e : Edges} {f : Env} {c : Base a n p} {s : Board}

def earlier (x y : Nat) : Row → Bool
  | [] => false
  | z::zs => if z=y then false else if z=x then true else earlier x y zs

theorem earlier_skip (hx : x ∉ l) (hy : y ∉ l) :
    earlier x y (l++r) = earlier x y r := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [mem_cons,not_or] at hx hy
    simp [earlier,Ne.symm hx.1,Ne.symm hy.1,ih hx.2 hy.2]

theorem Panel.order (h : Panel n marks f ts p w) (nd : p.Nodup)
    (mi : i ∈ ports ts) (mj : j ∈ ports ts) :
    earlier (f i) (f j) p = earlier i j (ports ts) := by
  induction h with
  | nil => simp [ports] at mi
  | @dot ts p _ z clear t ih =>
    have eq (k : Nat) (m : k ∈ ports (run z z :: ts)) : f z = f k ↔ z = k := by
      exact ⟨(Panel.dot z clear t).inject nd (by simp [ports]) m,congrArg _⟩
    simp only [earlier,eq _ mi,eq _ mj,ports,if_true]
    by_cases hj : z=j
    · simp [hj]
    by_cases hi : z=i
    · simp [hi] at *
    simp [ports,Ne.symm hi] at mi
    simp [ports,Ne.symm hj] at mj
    simpa [hi,hj] using ih (nodup_cons.mp nd).2 mi mj
  | @hidden ts l r u v _ t ih =>
    obtain ⟨_,nd',diff⟩ := nodup_append.mp nd
    have drop (k : Nat) (m : k ∈ ports ts) : f k ∉ l := fun h =>
      diff _ h _ (t.pack.forget.member m) rfl
    rw [earlier_skip (drop i mi) (drop j mj)]
    exact ih nd' mi mj

def place (p old : Row) (x : Nat) := old.countP fun y => earlier y x p

theorem Panel.place_eq (h : Panel n marks f ts p w) (nd : p.Nodup)
    (mi : i ∈ ports ts) (vis : u ⊆ ports ts) :
    place p (u.map f) (f i) = place (ports ts) u i := by
  unfold place
  induction u with
  | nil => rfl
  | cons j u ih =>
    rw [map_cons,countP_cons,countP_cons,h.order nd (vis (mem_cons_self ..)) mi,
      ih (fun _ m => vis (mem_cons_of_mem _ m))]

def beside (x y : Nat) : View → Bool
  | [] => false
  | t::ts => (t == run x x && ts.head? == some (run y y)) || beside x y ts

theorem Panel.near (h : Panel n marks f ts p w) (adj : beside i j ts) :
    ∃ l r, p=l++f i::f j::r := by
  induction h with
  | nil => contradiction
  | dot z _ t ih =>
    simp [beside] at adj
    rcases adj with ⟨rfl,adj⟩|adj
    · obtain ⟨b,eq⟩ := head?_eq_some_iff.mp adj
      subst_vars
      obtain ⟨r,rfl⟩ := t.starts
      exact ⟨[],r,rfl⟩
    · obtain ⟨l,r,rfl⟩ := ih adj
      exact ⟨_::l,r,rfl⟩
  | @hidden _ front _ _ _ _ t ih =>
    simp [beside] at adj
    obtain ⟨l,r,rfl⟩ := ih adj
    exact ⟨front++l,r,by simp⟩

/-- A backwards path can use a different way to reach the same dot.
All four kinds of step require a contact certified by the current board. -/
def contact (s : Board) (d x y : Nat) : Bool :=
  if d=0 then s.e.contains (y,x)
  else if d=1 then s.e.contains (x,y)
  else if d=2 then beside y x s.ts
  else beside x y s.ts

theorem Ready.contact (h : Ready c w s) (ok : contact s d x y) :
    undo p n d (c.val x) = c.val y := by
  unfold Boost.contact at ok
  unfold undo
  split
  · rename_i eq
    simp [eq] at ok
    exact dec_unique (h.arrows _ _ ok).2.2
  split
  · rename_i ne eq
    simp [eq] at ok
    exact inc_unique (h.arrows _ _ ok).2.2 (c.lt _)
  split
  · rename_i ne ne' eq
    simp [eq] at ok
    obtain ⟨l,r,sh⟩ := h.tiles.near ok
    have nd := c.nd
    rw [sh] at nd
    exact (congrArg (fun q => along q.reverse (c.val x)) sh).trans (back_edge nd)
  · rename_i ne ne' ne''
    simp [ne,ne',ne''] at ok
    obtain ⟨l,r,sh⟩ := h.tiles.near ok
    have nd := c.nd
    rw [sh] at nd
    exact (congrArg (fun q => along q (c.val x)) sh).trans (along_edge nd)

end Pancakes.Direct.Boost
