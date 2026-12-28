import Blocks
import Clocks

/-!
Select a low-cost discard set for the outside paths of a block schedule.
An outside path is encoded by the block ID at each traversed edge.
The ID may repeat. The independent random variables are indexed by
blocks, and the final bound is weighted by actual visits.
-/

namespace BurntLimit.Blocks
open Clocks

variable {β : Type} {h R n m d i k L : Nat} {tests : Nat → List (List Nat)}

def horizon (h R : Nat) := (h*(1+4*R))*(h*(1+4*R))*R

structure Outside (h R m : Nat) (tests : Nat → List (List Nat)) : Prop where
  few : ∀ i < m, (tests i).length ≤ 4*R
  long : ∀ i < m, ∀ t ∈ tests i, horizon h R ≤ t.length
  inside : ∀ i < m, ∀ t ∈ tests i, ∀ j ∈ t, j < m
  sparse : ∀ i < m, ∀ t ∈ tests i, ∀ j, t.count j ≤ R

private theorem covers_length (t ids : List Nat)
    (sub : t ⊆ ids) (sparse : ∀ j, t.count j ≤ R) :
    t.length ≤ ids.length*R := by
  induction ids generalizing t with
  | nil => cases t with
    | nil => simp
    | cons x xs => exact (List.not_mem_nil (sub (.head _))).elim
  | cons i ids ih =>
    let rest := t.filter (fun x => x != i)
    have sub' : rest ⊆ ids := by
      intro j m
      obtain ⟨hit,diff⟩ := List.mem_filter.mp m
      exact (List.mem_cons.mp (sub hit)).resolve_left (by simpa using diff)
    have tail := ih rest sub' (fun j => Nat.le_trans
      (List.Sublist.count_le _ List.filter_sublist) (sparse _))
    have part (ts : List Nat) : ts.length = ts.count i + (ts.filter (fun x => x != i)).length := by
      induction ts with
      | nil => rfl
      | cons x xs h =>
        by_cases e : x = i <;> simp [e] <;> omega
    rw [part t,List.length_cons,Nat.succ_mul,Nat.add_comm (ids.length*R)]
    exact Nat.add_le_add (sparse _) tail

private theorem sample_path (hp : 0 < R)
    (t : List Nat) (long : L*R ≤ t.length)
    (inside : ∀ j ∈ t, j < m) (sparse : ∀ j, t.count j ≤ R) :
    ∃ is : List Nat, is ⊆ t ∧ is.Nodup ∧ is.length = L := by
  let ids := (List.range m).filter (fun j => decide (j ∈ t))
  have sub : t ⊆ ids := fun j h => List.mem_filter.mpr
    ⟨List.mem_range.mpr (inside j h),decide_eq_true h⟩
  have enough := Nat.le_of_mul_le_mul_right
    (Nat.le_trans long (covers_length t ids sub sparse)) hp
  refine ⟨ids.take L,?_,?_,List.length_take_of_le enough⟩
  · intro j h
    exact of_decide_eq_true (List.mem_filter.mp (List.take_subset _ _ h)).2
  · exact ((List.take_sublist _ ids).trans List.filter_sublist).nodup List.nodup_range

private def wheels (m d : Nat) : List Wheel := (List.range m).map (fun i => (i,d))

private theorem lookup (hi : i < m) : (wheels m d).lookup i = some d := by
  have aux (ids : List Nat) (hit : i ∈ ids) :
      (ids.map (fun x => (x,d))).lookup i = some d := by
    induction ids with
    | nil => contradiction
    | cons x xs ih =>
      by_cases h : x = i
      · simp [h]
      · rw [List.map_cons,List.lookup_cons,ih ((List.mem_cons.mp hit).resolve_left (Ne.symm h))]
        split <;> rfl
  exact aux _ (List.mem_range.mpr hi)

private def states (m d : Nat) := draw (wheels m d)

private theorem active (m : Nat) (hd : 0 < d) : 0 < (states m d).length := by
  apply draw_positive
  intro w mw
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mw
  exact hd

private def clear (t : List Nat) (v : State) := t.all (fun j => v j != 0)

private theorem own (hd : 0 < d) (hi : i < m) :
    d * (states m d).countP (fun v => v i == 0) = (states m d).length := by
  have law := miss_law (wheels m d) d [i] hd (by simp) (by
    intro j h
    obtain rfl := List.mem_singleton.mp h
    exact lookup hi)
  have rest (vs : List State) :
      vs.countP (clear [i]) + vs.countP (fun v => v i == 0) = vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.countP_cons,List.countP_cons,List.length_cons]
      by_cases e : v i = 0 <;> simp only [clear,List.all_cons,List.all_nil,Bool.and_true] at ih ⊢ <;>
        simp [e] <;> omega
  rw [show [i].length = 1 from rfl,Nat.pow_one,Nat.pow_one] at law
  change d * (states m d).countP (clear [i]) = (d-1)*(states m d).length at law
  rw [Nat.sub_mul,Nat.one_mul] at law
  have z := congrArg (fun x => d*x) (rest (states m d))
  dsimp only at z
  rw [Nat.mul_add] at z
  have := Nat.le_mul_of_pos_left (states m d).length hd
  omega

private theorem misses (hd : 0 < d) (rp : 0 < R)
    (prob : k*(d-1)^L ≤ d^L)
    (t : List Nat) (long : L*R ≤ t.length)
    (inside : ∀ j ∈ t, j < m) (sparse : ∀ j, t.count j ≤ R) :
    k * (states m d).countP (clear t) ≤ (states m d).length := by
  obtain ⟨is,sub,nd,size⟩ := sample_path rp t long inside sparse
  have law := miss_law (wheels m d) d is hd nd (fun j h => lookup (inside _ (sub h)))
  rw [size] at law
  have cmp : (states m d).countP (clear t) ≤ (states m d).countP (clear is) :=
    List.countP_mono_left (fun v _ h => List.all_eq_true.mpr
      fun j hj => List.all_eq_true.mp h _ (sub hj))
  apply Nat.le_trans (Nat.mul_le_mul_left k cmp)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := L) hd)
  rw [Nat.mul_left_comm,show d^L*(states m d).countP (clear is) =
    (d-1)^L*(states m d).length from law,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ prob

private theorem union_count (vs : List State) (p q : State → Bool) :
    vs.countP (fun v => p v || q v) ≤ vs.countP p + vs.countP q := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    cases a : p v <;> cases b : q v <;> simp <;> omega

private theorem at_risk (vs : List State) (ts : List (List Nat))
    (low : ∀ t ∈ ts, d * vs.countP (clear t) ≤ vs.length) :
    d * vs.countP (fun v => ts.any (fun t => clear t v)) ≤ ts.length * vs.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    specialize ih (fun s m => low s (.tail _ m))
    have cap := Nat.mul_le_mul_left d (union_count vs (clear t) (fun v => ts.any (fun s => clear s v)))
    rw [Nat.mul_add] at cap
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans cap (Nat.add_le_add (low t (.head _)) ih)

private def lose (tests : Nat → List (List Nat)) (v : State) (i : Nat) :=
  v i == 0 || (tests i).any (fun t => clear t v)

private theorem few_losses (rp : 0 < R) (pd : 0 < d) (pk : 0 < k)
    (prob : k*(d-1)^L ≤ d^L) (budget : h*(k+d*(4*R)) ≤ d*k)
    (few : ∀ i < m, (tests i).length ≤ 4*R)
    (long : ∀ i < m, ∀ t ∈ tests i, L*R ≤ t.length)
    (inside : ∀ i < m, ∀ t ∈ tests i, ∀ j ∈ t, j < m)
    (sparse : ∀ i < m, ∀ t ∈ tests i, ∀ j, t.count j ≤ R) (hi : i < m) :
    let vs := states m d
    h * vs.countP (fun v => lose tests v i) ≤ vs.length := by
  intro vs
  let first := vs.countP (fun v => v i == 0)
  let rest := vs.countP (fun v => (tests i).any (fun t => clear t v))
  have ownLoss : d*first = vs.length := own pd hi
  have risk : k * rest ≤ 4*R * vs.length := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (few i hi))
    exact at_risk vs _ (fun t mt => misses pd rp prob _ (long i hi t mt)
      (inside i hi t mt) (sparse i hi t mt))
  have cap : vs.countP (fun v => lose tests v i) ≤ first + rest :=
    union_count vs (fun v => v i == 0) (fun v => (tests i).any (fun t => clear t v))
  apply Nat.le_trans (Nat.mul_le_mul_left _ cap)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pd pk)
  calc
    d*k*(h*(first+rest)) = h*(k*(d*first) + d*(k*rest)) := by
      rw [Nat.mul_left_comm (d*k),Nat.mul_add (d*k),Nat.mul_comm d k,
        Nat.mul_assoc k d,Nat.mul_comm k d,Nat.mul_assoc d k]
    _ ≤ h*(k*vs.length + d*(4*R*vs.length)) := by
      rw [ownLoss]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ risk) _)
    _ = h*(k+d*(4*R))*vs.length := by rw [Nat.mul_assoc h,Nat.add_mul,Nat.mul_assoc d]
    _ ≤ d*k*vs.length := Nat.mul_le_mul_right _ budget

private theorem safe {v : State} (keep : lose tests v i = false) :
    ∀ t ∈ tests i, ∃ j ∈ t, lose tests v j = true := by
  intro t m
  have miss : clear t v ≠ true := by
    intro e
    have := List.any_eq_true.mpr (show ∃ r ∈ tests i, clear r v = true from ⟨_,m,e⟩)
    simp [lose,this] at keep
  apply Classical.byContradiction
  intro no
  apply miss
  apply List.all_eq_true.mpr
  intro j hj
  by_cases z : v j = 0
  · exact (no ⟨j,hj,by simp [lose,z]⟩).elim
  · simp [z]

private def cost (ps : List (List (List β) × Nat)) (tests : Nat → List (List Nat)) (v : State) :=
  ((ps.filter (fun p => lose tests v p.2)).map Prod.fst).flatten.flatten.length

private theorem cost_cons (x : List (List β)) (ps : List (List (List β) × Nat))
    (vs : List State) :
    (vs.map (cost ((x,i)::ps) tests)).sum =
      x.flatten.length * vs.countP (fun v => lose tests v i) + (vs.map (cost ps tests)).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.countP_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    have first : cost ((x,i)::ps) tests v = cost ps tests v +
        (if lose tests v i then x.flatten.length else 0) := by
      unfold cost
      cases z : lose tests v i <;> simp [z,Nat.add_comm]
    rw [first]
    split <;> simp <;> omega

private theorem weighted (vs : List State)
    (bound : ∀ i < m, h * vs.countP (fun v => lose tests v i) ≤ vs.length)
    (ps : List (List (List β) × Nat))
    (positions : ∀ p ∈ ps, p.2 < m) :
    h * (vs.map (cost ps tests)).sum ≤
      (ps.map Prod.fst).flatten.flatten.length * vs.length := by
  induction ps with
  | nil =>
    have zero : cost ([] : List (List (List β) × Nat)) tests = fun _ => 0 := rfl
    simp [zero,List.map_const', List.sum_replicate_nat]
  | cons p ps ih =>
    obtain ⟨x,i⟩ := p
    have low := Nat.mul_le_mul_left x.flatten.length
      (bound _ (positions _ (.head _)))
    rw [cost_cons,Nat.mul_add,Nat.mul_left_comm h x.flatten.length,List.map_cons,
      List.flatten_cons,List.flatten_append,List.length_append,Nat.add_mul]
    exact Nat.add_le_add low (ih (fun _ m => positions _ (.tail _ m)))

private theorem average (vs : List State) (f : State → Nat) (ne : 0 < vs.length)
    (small : h * (vs.map f).sum ≤ n * vs.length) : ∃ v, h * f v ≤ n := by
  apply Classical.byContradiction
  intro no
  have large (xs : List State) : (n+1)*xs.length ≤ h * (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have now : n+1 ≤ h*f x := Nat.lt_of_not_ge (fun e => no ⟨x,e⟩)
      rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons,Nat.mul_add,
        Nat.add_comm (h*f x)]
      exact Nat.add_le_add ih now
  have high := large vs
  rw [Nat.succ_mul] at high
  omega

/-- Mark independently with probability 1/d. For each of at most 4R
tests the probability of missing all L distinct owners is at most 1/k.
The budget accounts for both ways to lose a block. -/
theorem discard_with (hp : 0 < h) (rp : 0 < R) (pd : 0 < d) (pk : 0 < k)
    (prob : k*(d-1)^L ≤ d^L) (budget : h*(k+d*(4*R)) ≤ d*k)
    (bs : List (List (List β))) (tests : Nat → List (List Nat))
    (few : ∀ i < bs.length, (tests i).length ≤ 4*R)
    (long : ∀ i < bs.length, ∀ t ∈ tests i, L*R ≤ t.length)
    (inside : ∀ i < bs.length, ∀ t ∈ tests i, ∀ j ∈ t, j < bs.length)
    (sparse : ∀ i < bs.length, ∀ t ∈ tests i, ∀ j, t.count j ≤ R)
    (total : bs.flatten.flatten.length ≤ n) :
    ∃ drop : Nat → Bool, (dropped bs drop).flatten.flatten.length ≤ n/h ∧
      ∀ i < bs.length, drop i = false → ∀ t ∈ tests i, ∃ j ∈ t, drop j = true := by
  have positions : ∀ p ∈ bs.zipIdx, p.2 < bs.length := by
    rintro ⟨x,i⟩ m
    simpa using (List.mem_zipIdx m).2.1
  have weight := weighted (states bs.length d)
    (fun _ hi => few_losses rp pd pk prob budget few long inside sparse hi) _ positions
  rw [List.zipIdx_map_fst] at weight
  have pos := active bs.length pd
  obtain ⟨v,le⟩ := average _ _ pos (Nat.le_trans weight (Nat.mul_le_mul_right _ total))
  refine ⟨lose tests v, (Nat.le_div_iff_mul_le hp).mpr ?_, fun _ _ keep => safe keep⟩
  rw [Nat.mul_comm]
  exact le

/-- The selected set costs at most one visit in h and blocks every
listed long outside continuation from a surviving block. -/
theorem discard (hp : 0 < h) (rp : 0 < R)
    (bs : List (List (List β))) (tests : Nat → List (List Nat))
    (ok : Outside h R bs.length tests) (total : bs.flatten.flatten.length ≤ n) :
    ∃ drop : Nat → Bool, (dropped bs drop).flatten.flatten.length ≤ n/h ∧
      ∀ i < bs.length, drop i = false → ∀ t ∈ tests i, ∃ j ∈ t, drop j = true := by
  let d := h*(1+4*R)
  have pd : 0 < d := Nat.mul_pos hp (by omega)
  exact discard_with hp rp pd pd (Trimming.long_run d pd)
    (by change h*(d+d*(4*R)) ≤ d*d; unfold d; exact Nat.le_of_eq (by grind))
    bs tests ok.few ok.long ok.inside ok.sparse total

end BurntLimit.Blocks
