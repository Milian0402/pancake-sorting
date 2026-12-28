import rate.Layers
import rate.Restarts

/-!
Build a quantitative gate from a static presentation at each processed
subset. The presentation gives a common symbolic action and disjoint
whole pieces in the canonical ordering. Orders, signs, all preparations,
the inverse record, the successor layer and its ledger are handled here.
-/
namespace BurntLimit.Rate.Register.Book
open Centers.Projection Batching Tally Ledger Incidences Splices Payment Runs Runs.Receipt Boxes

structure Exhibit (B : Book) (k j m : Nat) where
  ids : B.ids.Sublist (List.range k)
  slot : List Nat → Nat → Tuple
  action : List Nat → Word
  named : ∀ i ∈ B.ids, (B.row i).length = B.width ∧
    ∃ h t, B.row i = h::t ∧ B.owner h = i
  cut : ∀ x ∈ B.ids, ∀ i ∈ B.row x, B.cutID (-B.out i) = i
  run : ∀ d, d.Sublist B.ids → B.Feasible j m d → ∀ i ∈ B.pending d,
    ∃ q, Run B.out (B.row i) (display (Tiles.order (B.data d) i B.arity)) q ∧
      gaps q = action d
  located : ∀ d, d.Sublist B.ids → B.Feasible j m d → ∀ i ∈ B.pending d,
    ∀ y < B.arity, ∃ w, (B.pieces d)[slot d i y]? = some w ∧
      blockKey w = blockKey (B.data d i y).word
  disjoint : ∀ d, d.Sublist B.ids → B.Feasible j m d →
    (ranks B.arity (slot d) (B.pending d)).Nodup

namespace Exhibit

variable {B : Book} {k j m a n q : Nat} {s : Snapshot} (E : Exhibit B k j m)

def stage : Stage k (B.layer j m).size B.arity := ⟨B.pending,E.slot⟩

theorem ranked (ms : s ∈ (B.layer j m).states) : Ranked E.stage m s := by
  obtain ⟨sub,ok,neg,ord⟩ := B.member.mp ms
  have count := ok.2.2
  rw [count] at neg ord
  refine ⟨sub.trans E.ids,neg,ord,B.once.filter _,E.disjoint _ sub ok,?_,ok.1.symm⟩
  intro l ml
  obtain ⟨i,mi,v⟩ := List.mem_flatMap.mp ml
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp v
  obtain ⟨w,hit,_⟩ := E.located _ sub ok i mi y (List.mem_range.mp hy)
  have := (List.getElem?_eq_some_iff.mp hit).choose
  rw [count] at this
  exact List.mem_range.mpr this

include E in
theorem whole (ms : s ∈ (B.layer j m).states) {xs : List Nat} (live : xs ⊆ B.pending s.done) :
    (B.bands s.done xs).map blockKey ⊆ (B.pieces s.done).map blockKey := by
  obtain ⟨sub,ok,_⟩ := B.member.mp ms
  intro e me
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp me
  obtain ⟨i,mi,r⟩ := List.mem_flatMap.mp mw
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp r
  obtain ⟨z,hit,eq⟩ := E.located _ sub ok i (live mi) y (List.mem_range.mp (List.mem_reverse.mp hy))
  exact List.mem_map.mpr ⟨z,List.mem_of_getElem? hit,eq⟩

theorem distinct (ms : s ∈ (B.layer j m).states) (i : Nat) (live : i ∈ B.pending s.done) :
    ((List.range B.arity).map (readRank (E.slot s.done) s.order i)).Nodup := by
  obtain ⟨sub,ok,_,ord⟩ := B.member.mp ms
  have nd := ord.nodup_iff.mpr List.nodup_range
  have inside (y : Nat) (my : y ∈ List.range B.arity) : E.slot s.done i y < s.order.length := by
    obtain ⟨w,hit,_⟩ := E.located _ sub ok i live y (List.mem_range.mp my)
    rw [ord.length_eq,List.length_range]
    exact (List.getElem?_eq_some_iff.mp hit).choose
  have slots := (List.pairwise_flatMap.mp (E.disjoint _ sub ok)).1 i live
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp slots)
  intro x y mx my ne eq
  have a := inside x mx
  have b := inside y my
  simp only [readRank,Boxes.get,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,
    Option.getD_some] at eq
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · exact List.pairwise_iff_getElem.mp nd _ _ a b lt eq
  · exact List.pairwise_iff_getElem.mp nd _ _ b a lt eq.symm

noncomputable def view (s : Snapshot) (ms : s ∈ (B.layer j m).states) :
    View (P := B.layer j m) E.stage s where
  action := E.action s.done
  out := B.out
  row := B.row
  data := B.data s.done
  pieces := arrange (B.pieces s.done) s
  face i y := decide ((arrange (B.pieces s.done) s)[readRank (E.slot s.done) s.order i y]? =
    some (B.data s.done i y).word)
  seen := Visible.flatten _
  ready := by
    intro i mi
    obtain ⟨sub,ok,_,ord⟩ := B.member.mp ms
    obtain ⟨_,_,_,row,_⟩ := E.named i (List.mem_filter.mp mi).1
    refine ⟨by rw [row];simp,E.run _ sub ok i mi,?_⟩
    intro y hy
    obtain ⟨w,hit,eq⟩ := E.located _ sub ok i mi y hy
    obtain ⟨lt,atW⟩ := List.getElem?_eq_some_iff.mp hit
    have entry := arrange_at ord _ lt
    rw [atW] at entry
    change (arrange (B.pieces s.done) s)[readRank (E.slot s.done) s.order i y]? = _ at entry
    have options : (arrange (B.pieces s.done) s)[readRank (E.slot s.done) s.order i y]? =
        some (B.data s.done i y).word ∨
        (arrange (B.pieces s.done) s)[readRank (E.slot s.done) s.order i y]? =
          some (flip (B.data s.done i y).word) := by
      rw [entry]
      rcases blockKey_eq.mp eq with rfl|rfl <;> split <;> simp [flip_flip]
    change (arrange (B.pieces s.done) s)[readRank (E.slot s.done) s.order i y]? = _
    split
    · exact of_decide_eq_true (by assumption)
    · apply options.resolve_left
      exact fun yes => (by assumption : ¬decide (_ = some (B.data s.done i y).word) = true)
        (decide_eq_true yes)

noncomputable def gate (a q : Nat) (size : j+a ≤ n) :
    Gate n k B.arity m a q (B.layer j m) (B.layer (j+a) (m-a)) where
  count := rfl
  size := size
  table := B.table j m a
  stage := E.stage
  view := E.view
  fixed := fun _ _ => ⟨rfl,rfl⟩
  pool := fun _ ms => ⟨B.once.filter _,(B.member.mp ms).2.1.1⟩
  distinct := fun _ ms => E.distinct ms
  valid := fun _ ms => (B.physical ms).1.valid
  names := fun _ _ i m => E.named i (List.mem_filter.mp m).1
  recover := fun _ _ i m => E.cut i (List.mem_filter.mp m).1
  register := by
    intro s ms xs length nd live bands us vs vis perm _ batch inv ready _
    exact B.play ms length nd live (E.whole ms live) vis perm batch inv

end Exhibit

variable {B : Book} {k j m a n h g : Nat}

/-- Present each intermediate subset once, in its canonical order.
Successive packet choices and orientations are not part of this input. -/
def Displays (B : Book) (k j m : Nat) :=
  ∀ c ≤ m, Nonempty (Exhibit B k (j+c) (m-c))

theorem Displays.later (D : B.Displays k j m) (le : a ≤ m) : B.Displays k (j+a) (m-a) := by
  intro c hc
  rw [Nat.add_assoc,Nat.sub_sub]
  exact D _ (by omega)

theorem Displays.sweep (D : B.Displays k j m) (size : j+m ≤ n) :
    Sweep n k B.arity m (B.layer j m) (B.layer (j+m) 0) := by
  induction m generalizing j with
  | zero => exact .nil size
  | succ m ih =>
    obtain ⟨E⟩ := D 0 (by omega)
    rw [show j+(m+1) = j+1+m by omega]
    exact .cons (E.gate 1 _ (by omega)) (ih (D.later (a := 1) (by omega)) (by omega))

theorem Displays.round (D : B.Displays k j m) (size : j+m ≤ n)
    (room : Room n k h B.arity a g) :
    Round n k h B.arity a m (B.layer j m) (B.layer (j+m) 0) := by
  induction m using Nat.strongRecOn generalizing j with
  | ind m ih =>
    by_cases small : m*period h ≤ k
    · exact .tail small (D.sweep size)
    have large := Nat.lt_of_not_ge small
    have := (room.fit large).1
    have := room.copies
    obtain ⟨E⟩ := D 0 (by omega)
    rw [show j+m = j+a+(m-a) by omega]
    exact .batch large (E.gate a _ (by omega)) (fun _ ms => E.ranked ms)
      (ih (m-a) (by omega) (D.later (a := a) (by omega)) (by omega))

end BurntLimit.Rate.Register.Book
