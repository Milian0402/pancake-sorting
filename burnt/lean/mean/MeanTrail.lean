import mean.MeanRanks
import mean.MeanBlock

/-!
# Orientation test for productive runs

Trace a chain of forced joins to the original cut ranks. The first
input must be the blue partner of the exposed top, and each later
input must be the blue partner of the preceding output. Ranks are
distinct. Their order of use fixes every one of the required signs.
-/

namespace BurntMean.Coins

open Split

/-- The old marks are carried through the split. The new cut must
be visited first, with its output on the left. -/
inductive Ready : List Mark → Prop
  | nil : Ready []
  | add {j : Nat} {ms : List Mark} (positive : ∀ x ∈ ms, 0 < x.1)
      (prev : Ready ms) : Ready ((j,true) :: ms.map (step j))

private def undoRank (j k : Nat) := if k < j then j-k else k-1

private theorem undo_step (j : Nat) (m : Mark) (lo : 0 < m.1) :
    undoRank j (step j m).1 = m.1 := by
  unfold undoRank step
  split <;> dsimp <;> split <;> omega

private theorem undo_map (j : Nat) {ms : List Mark} (positive : ∀ x ∈ ms, 0 < x.1) :
    ((ms.map (step j)).map Prod.fst).map (undoRank j) = ms.map Prod.fst := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  exact fun m hm => undo_step j m (positive m hm)

/-- Fixed ranks allow at most one orientation vector. -/
theorem Ready.unique {ms ns : List Mark} (u : Ready ms) (v : Ready ns)
    (eq : ms.map Prod.fst = ns.map Prod.fst) : ms = ns := by
  induction u generalizing ns with
  | nil =>
    cases v with
    | nil => rfl
    | add => contradiction
  | @add j ms pos prev ih =>
    cases v with
    | nil => contradiction
    | @add k ns pos' prev' =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at eq
      have same : j = k := eq.1
      subst k
      have ranks := congrArg (List.map (undoRank j)) eq.2
      rw [undo_map j pos,undo_map j pos'] at ranks
      rw [ih prev' ranks]

/-- Each cut is listed as (output slot, input slot). The blue target
matching on signed slots joins two distinct labels summing to one. -/
def Linked (w : List Int) : Int → List Mark → Prop
  | _, [] => True
  | a, m :: ms => a + (display w m).2 = 1 ∧ Linked w (display w m).1 ms

structure Trail (w : List Int) (k : Nat) (ms : List Mark) : Prop where
  length : ms.length = k
  bounds : ∀ m ∈ ms, 1 ≤ m.1 ∧ m.1 < w.length
  fresh : (ms.map Prod.fst).Nodup
  linked : Linked w (w.headD 0) ms
  ready : Ready ms

private theorem relabel_blue {i : Nat} {x y : Int} (hi : 0 < i) (blue : x+y = 1) :
    relabel i x + relabel i y = 1 := by
  unfold relabel first bump
  repeat' first | omega | split

private theorem step_fresh {ms : List Mark} (j : Nat) (pos : ∀ x ∈ ms, 0 < x.1)
    (nd : (ms.map Prod.fst).Nodup) :
    (((j,true) :: ms.map (step j)).map Prod.fst).Nodup := by
  rw [List.map_cons,List.nodup_cons,List.map_map]
  constructor
  · intro h
    obtain ⟨m,hm,e⟩ := List.mem_map.mp h
    have := pos _ hm
    change (step j m).1 = j at e
    unfold step at e
    split at e <;> dsimp at e <;> omega
  · rw [List.Nodup,List.pairwise_map] at nd ⊢
    refine List.Pairwise.imp_of_mem ?_ nd
    intro a b ha hb ne eq
    apply ne
    have undo := congrArg (undoRank j) eq
    simp only [Function.comp_apply, undo_step j a (pos _ ha),undo_step j b (pos _ hb)] at undo
    exact undo

private theorem step_bound {n j : Nat} (hj : j ≤ n) {m : Mark}
    (hm : 1 ≤ m.1 ∧ m.1 < n) : 1 ≤ (step j m).1 ∧ (step j m).1 < n+1 := by
  unfold step
  split <;> dsimp <;> omega

variable {n k : Nat} {l r : List Int} {a : Int} {ms : List Mark}

private theorem carry_links (h : l ++ a :: r ∈ sample n) (pos : 0 < a.natAbs)
    (bounds : ∀ m ∈ ms, 1 ≤ m.1 ∧ m.1 < n)
    {x : Int} (links : Linked (l ++ a :: r) x ms) :
    Linked (splitStep l a r) (relabel a.natAbs x) (ms.map (step (l.length+1))) := by
  induction ms generalizing x with
  | nil => exact True.intro
  | cons m ms ih =>
    have bm := bounds _ (.head _)
    rw [Linked] at links
    rw [List.map_cons,Linked,physical_step h bm.1 bm.2 m.2]
    exact ⟨relabel_blue pos links.1,ih (fun y hy => bounds y (.tail _ hy)) links.2⟩

/-- The inserted rank begins the new trial, and all old contacts
remain forced after translating slot names. -/
theorem Trail.grow (h : l ++ a :: r ∈ sample n)
    (old : Trail (l ++ a :: r) k ms) :
    Trail (splitStep l a r) (k+1) ((l.length+1,true) :: ms.map (step (l.length+1))) := by
  have size : (l ++ a :: r).length = n := by simpa using (mem_sample.mp h).length_eq
  have big : (splitStep l a r).length = n+1 := by
    simpa using (mem_sample.mp (split_sample h)).length_eq
  have pos : 0 < a.natAbs := by
    have hx : a.natAbs ∈ (l ++ a :: r).map Int.natAbs := by simp
    obtain ⟨i,hi,e⟩ := List.mem_range'.mp ((mem_sample.mp h).subset hx)
    omega
  have pre : l.length+1 ≤ n := by simp at size; omega
  have inside := old.bounds
  rw [size] at inside
  have live : ∀ m ∈ ms, 0 < m.1 := fun _ hm => (inside _ hm).1
  refine ⟨by simp [old.length],?_,step_fresh _ live old.fresh,?_,.add live old.ready⟩
  · intro m hm
    rw [big]
    rcases List.mem_cons.mp hm with rfl | hm
    · dsimp; omega
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    exact step_bound pre (inside y hy)
  · rw [Linked,fresh_cut h]
    exact ⟨by rw [split_shape,List.headD_cons]; simp only [second]; omega,carry_links h pos inside old.linked⟩

/-- Every trial counted in the forward test has a rank sequence
with the forced orientations and the specified blue contacts. -/
theorem productive_trail {w : List Int} (hw : w ∈ productive n k) :
    ∃ ms, Trail w k ms := by
  induction k generalizing w with
  | zero =>
    exact ⟨[],by simp,by simp,by simp,True.intro,.nil⟩
  | succ k ih =>
    rw [productive,List.mem_flatMap] at hw
    obtain ⟨v,hv,m⟩ := hw
    obtain ⟨l,a,r,rfl,rfl⟩ := mem_choices m
    obtain ⟨ms,old⟩ := ih hv
    exact ⟨_,old.grow (productive_subset n k hv)⟩

end BurntMean.Coins
