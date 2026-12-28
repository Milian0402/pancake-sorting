import Iteration
import Receipt

/-!
Choose a single inverse-record size before seeing the input.
Both one-block and many-block transitions are obtained from the
same visible-band and update conditions.
-/
namespace BurntLimit.Runs
open Boxes Receipt

variable {n h R L k d a j : Nat} {P Q : Layer}

/-- Full batches set the largest number of visits to record. -/
def recordSize (h R : Nat) :=
  Table.cost (2*rack R) (2*(span h R*R)) (span h R)

theorem fits_record (arity : k ≤ R) (size : a ≤ span h R) :
    Table.cost (2*rack k) (2*(a*k)) a ≤ recordSize h R := by
  unfold recordSize Table.cost Table.bits
  exact Nat.add_le_add (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul size arity)) _)
    (Nat.mul_le_mul_left _ (rack_le arity)))
    (Nat.mul_le_mul (Nat.add_le_add_right size _) size)

private theorem distinct_ranks {slot : Nat → Tuple} {pool order : List Nat}
    (p : order.Perm (List.range j)) (nd : (ranks k slot pool).Nodup)
    (subset : ranks k slot pool ⊆ List.range j) (i : Nat) (m : i ∈ pool) :
    ((List.range k).map (readRank slot order i)).Nodup := by
  have s := ranks_sublist (List.singleton_sublist.mpr m) k slot
  have sub : ((List.range k).map (slot i)).Sublist (ranks k slot pool) := by
    simpa [ranks] using s
  have len : order.length = j := by simpa using p.length_eq
  change ((List.range k).map (Boxes.get order ∘ slot i)).Nodup
  rw [← List.map_map]
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (sub.nodup nd)
  intro x y mx my ne
  have hx : x < order.length := len.symm ▸ List.mem_range.mp (subset (sub.subset mx))
  have hy : y < order.length := len.symm ▸ List.mem_range.mp (subset (sub.subset my))
  have dist := List.pairwise_iff_getElem.mp (p.nodup_iff.mpr List.nodup_range)
  simp only [Boxes.get,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy,Option.getD_some]
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact dist x y hx hy lt
  · exact Ne.symm (dist y x hy hx gt)

/-- All data for one change of layer. The order and signs are read
from the actual state. The row list and cut names are fixed across
orders with different presentations. -/
structure Change (n k d a : Nat) (P Q : Layer) where
  table : Table P Q
  f : Stage n P.size k
  count : Q.size = P.size + a
  size : Q.size ≤ n
  orders : ∀ s ∈ P.states, s.done.Sublist (List.range n) ∧ s.neg.Sublist (List.range P.size) ∧
    s.order.Perm (List.range P.size)
  rows : ∀ s ∈ P.states, (f.pool s.done).Nodup ∧ (f.pool s.done).length = d
  slots : ∀ s ∈ P.states, (ranks k (f.slot s.done) (f.pool s.done)).Nodup ∧
    ranks k (f.slot s.done) (f.pool s.done) ⊆ List.range P.size
  view : ∀ s ∈ P.states, View (P := P) f s
  same : ∀ s, ∀ ms : s ∈ P.states, (view s ms).out = table.out ∧ (view s ms).row = table.row
  update : table.Registration f a

/-- Local closure under one batch of the specified size. The
threshold and choice of batch size depend only on n,h,R,L. -/
def takeCount (n h R L d : Nat) :=
  if 2*(n/cutoff h R L+1) ≤ d then span h R else 1

structure Local (n h R L : Nat) (ok : Layer → List Kind → Prop) : Prop where
  arity : ∀ {P k d xs}, ok P (⟨k,d⟩ :: xs) → 0 < d → 0 < k ∧ k ≤ R
  clear : ∀ {P k xs}, ok P (⟨k,0⟩ :: xs) → P.size ≤ n ∧ ok P xs
  step : ∀ {P k d xs}, ok P (⟨k,d⟩ :: xs) → 0 < d →
    let a := takeCount n h R L d
    a ≤ d → ∃ Q, Nonempty (Change n k d a P Q) ∧ ok Q (⟨k,d-a⟩ :: xs)
  terminal : ∀ {P}, ok P [] → ∀ z ∈ P.states,
    (P.atState z).visits = 0 ∧ (P.atState z).cuts = [] ∧ (P.atState z).made = []

theorem Local.rules {ok : Layer → List Kind → Prop} (localData : Local n h R L ok)
    (hp : 0 < h) : Rules n h R L (recordSize h R) ok := by
  refine ⟨localData.arity,localData.clear,?_,?_,localData.terminal⟩
  · intro P k d xs ready many fits
    have pos := Nat.lt_of_lt_of_le (span_pos hp R) fits
    have small := (localData.arity ready pos).2
    have step := localData.step ready pos
    simp only [takeCount,if_pos many] at step
    obtain ⟨Q,⟨c⟩,next⟩ := step fits
    refine ⟨Q,c.update.full c.count c.size ?_ c.view c.same
      (fits_record small (Nat.le_refl _)),next⟩
    intro s m
    obtain ⟨done,signs,ord⟩ := c.orders s m
    obtain ⟨nd,len⟩ := c.rows s m
    exact ⟨done,signs,ord,nd,(c.slots s m).1,(c.slots s m).2,len.symm ▸ many⟩
  · intro P k d xs ready few
    have small := (localData.arity ready (Nat.succ_pos d)).2
    have step := localData.step ready (Nat.succ_pos d)
    simp only [takeCount,if_neg (Nat.not_le_of_lt few),Nat.add_sub_cancel] at step
    obtain ⟨Q,⟨c⟩,next⟩ := step (Nat.succ_pos _)
    have bits := fits_record small (show 1 ≤ span h R from span_pos hp R)
    rw [Nat.one_mul] at bits
    refine ⟨Q,c.update.single c.count c.rows ?_ c.view c.same bits,next⟩
    exact fun s m => distinct_ranks (c.orders s m).2.2 (c.slots s m).1 (c.slots s m).2

def Invariant (n h R L : Nat) (P : Layer) (r : Nat) : Prop :=
  ∃ (xs : List Kind) (ok : Layer → List Kind → Prop),
    blocks xs = r ∧ xs.length ≤ L ∧ Local n h R L ok ∧ ok P xs

theorem Invariant.iterate (localData : Invariant n h R L P d) (hp : 0 < h) :
    Iteration n h R L (recordSize h R) P d := by
  obtain ⟨xs,ok,num,types,steps,init⟩ := localData
  exact ⟨xs,ok,num,types,steps.rules hp,init⟩

end BurntLimit.Runs
