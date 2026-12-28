import mean.MeanTrim
import mean.MeanEnum
import mean.MeanEntries

/-!
# Transport through named setup pivots

First transport every row by every possible pivot rank. The transport is
uniform even when the admissible pivot ranks depend on the history.
Delete the inadmissible choices, remove windows crossing a replaced cut,
and add the new crossing windows as singletons. Each of the two crossing
counts costs at most twice the window length per pivot.
-/
namespace BurntMean.Named
open Names Coins

variable {s t k a l j : Nat} {z : State} {zs : List State} {parts : List Cell}

/-- The common rows are retained with their multiplicities. Each deletion
costs up to k cells, while an addition costs a single cell. -/
private def Repair (k b : Nat) (c d : Cell) : Prop :=
  ∃ kept lost fresh : Cell, c.Perm (kept ++ lost) ∧ d.Perm (kept ++ fresh) ∧
    k * lost.length + fresh.length ≤ b

private theorem regroup (x y u v : Cell) : ((x ++ y) ++ (u ++ v)).Perm
    ((x ++ u) ++ (y ++ v)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc _ _ _).append_left _

private theorem Repair.append {m n : Nat} {c d e f : Cell}
    (h : Repair k m c d) (g : Repair k n e f) : Repair k (m+n) (c ++ e) (d ++ f) := by
  obtain ⟨x,y,z,p,q,hb⟩ := h
  obtain ⟨u,v,w,r,s,gb⟩ := g
  refine ⟨x ++ u,y ++ v,z ++ w,(p.append r).trans (regroup _ _ _ _),
    (q.append s).trans (regroup _ _ _ _),?_⟩
  rw [List.length_append,List.length_append,Nat.mul_add]
  omega

private theorem Repair.flat {α : Type} {xs : List α} {f g : α → Cell}
    {b : Nat} (h : ∀ x ∈ xs, Repair k b (f x) (g x)) :
    Repair k (xs.length*b) (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact ⟨[],[],[],.nil,.nil,by simp⟩
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (h x (.head _)).append (ih (fun _ m => h _ (.tail _ m)))

private theorem Repair.apply {m : Nat} {c d : Cell} (h : Repair k m c d)
    (part : Partition c parts) (size : ∀ u ∈ c, u.length = k)
    (nd : ∀ u ∈ d, (u.map Prod.fst).Nodup) :
    ∃ ys, Partition d ys ∧ ys.length ≤ parts.length + m := by
  obtain ⟨kept,lost,fresh,p,q,b⟩ := h
  obtain ⟨ps,g,size'⟩ := part.trim size p
  have good := g.append (initial (c := fresh)
    (fun u hu => nd u (q.symm.subset (List.mem_append.mpr (.inr hu)))))
  refine ⟨_,⟨q.trans good.1,good.2⟩,?_⟩
  rw [List.length_append,List.length_map]
  omega

private def crossing (j : Nat) (u : Row) := decide (j ∈ u.map Prod.fst)

private theorem broken {w : Stack} (h : w ∈ sample t) (j k : Nat) :
    ((windows w k).filter (crossing j)).length ≤ 2*k := by
  apply windows_at_rank h j ((windows_nd _ _).filter _)
  · exact fun _ hu => mem_windows.mp (List.mem_filter.mp hu).1
  · exact fun _ hu => of_decide_eq_true (List.mem_filter.mp hu).2

private noncomputable def unbroken (w : Stack) (j k : Nat) :=
  (windows w k).filter (fun u => !crossing j u)

private theorem mem_unbroken {u : Row} {w : Stack} :
    u ∈ unbroken w j k ↔ Window w k u ∧ j ∉ u.map Prod.fst := by
  simp [unbroken,crossing]

private theorem regroup_windows (w : Stack) (j k : Nat) :
    (windows w k).Perm (unbroken w j k ++ (windows w k).filter (crossing j)) :=
  (List.filter_append_perm _ _).symm.trans List.perm_append_comm

private theorem backwards_setup {p r : Stack} {u : Row}
    (h : u ∈ unbroken (BurntLimit.flip p ++ r) p.length k) :
    u.map (setup p.length) ∈ unbroken (p ++ r) p.length k ∧
    (u.map (setup p.length)).map (setup p.length) = u := by
  obtain ⟨w,away⟩ := mem_unbroken.mp h
  have eq : u.map (setup p.length) = u.map (setupMark p.length) := by
    apply List.map_congr_left
    intro x hx
    have lo := (w.bounds _ hx).1
    exact if_neg (by omega)
  rw [eq]
  have old := w.before_setup away
  refine ⟨mem_unbroken.mpr ⟨old,setup_avoids w away⟩,?_⟩
  rw [List.map_map]
  suffices e : u.map (setup p.length ∘ setupMark p.length) = u.map id by simpa using e
  apply List.map_congr_left
  intro x hx
  have lo := (old.bounds _ (List.mem_map_of_mem (f := setupMark p.length) hx)).1
  simp only [Function.comp_apply,setup,if_neg (show (setupMark p.length x).1 ≠ 0 by omega)]
  exact setup_twice _ (w.bounds _ hx).1

private theorem mapped_unbroken (p r : Stack) (k : Nat) :
    (carry (setup p.length) (unbroken (p ++ r) p.length k)).Perm
      (unbroken (BurntLimit.flip p ++ r) p.length k) := by
  let src := unbroken (p ++ r) p.length k
  let dst := unbroken (BurntLimit.flip p ++ r) p.length k
  let old := carry (setup p.length) src
  have nd : old.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ ((windows_nd _ _).filter _)
    intro x y ne e
    exact ne ((List.map_inj_right (setup_motion _).inj).mp e)
  have dn : dst.Nodup := (windows_nd _ _).filter _
  apply List.perm_iff_count.mpr
  intro u
  rw [nd.count,dn.count]
  have equiv : u ∈ old ↔ u ∈ dst := by
    constructor
    · intro hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      have m : v ∈ unbroken (BurntLimit.flip (BurntLimit.flip p) ++ r)
          (BurntLimit.flip p).length k := by
        rw [BurntLimit.flip_flip,show (BurntLimit.flip p).length = p.length by simp [BurntLimit.flip]]
        exact hv
      have f := (backwards_setup m).1
      rw [show (BurntLimit.flip p).length = p.length by simp [BurntLimit.flip]] at f
      exact f
    · intro hu
      obtain ⟨hv,e⟩ := backwards_setup hu
      exact List.mem_map.mpr ⟨_,hv,e⟩
  by_cases present : u ∈ dst
  · rw [if_pos (equiv.mpr present),if_pos present]
  · rw [if_neg (fun m => present (equiv.mp m)),if_neg present]

private theorem repair_move {p r : Stack}
    (old : p ++ r ∈ sample t) (new : BurntLimit.flip p ++ r ∈ sample t) (k : Nat) :
    Repair k (k*(2*k)+2*k)
      (carry (setup p.length) (windows (p ++ r) k))
      (windows (BurntLimit.flip p ++ r) k) := by
  have left := (regroup_windows (p ++ r) p.length k).map (List.map (setup p.length))
  rw [List.map_append] at left
  refine ⟨_,_,_,left.trans ((mapped_unbroken p r k).append_right _),
    regroup_windows _ _ _,?_⟩
  rw [List.length_map]
  exact Nat.add_le_add (Nat.mul_le_mul_left k (broken old _ _)) (broken new _ _)


private theorem remainder {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    ∃ tail, ys.Perm (xs ++ tail) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,.refl _⟩
  | cons x xs ih =>
    have pos : x ∈ ys := sub (.head _)
    have pm := List.perm_cons_erase pos
    obtain ⟨nx,nodup⟩ := List.nodup_cons.mp nd
    have rest : xs ⊆ ys.erase x := by
      intro y hy
      rcases List.mem_cons.mp (pm.subset (sub (.tail _ hy))) with rfl|m
      · contradiction
      exact m
    obtain ⟨tail,g⟩ := ih nodup rest
    exact ⟨tail,pm.trans (g.cons x)⟩

private theorem named_ranks (h : Valid (s+l) z) (hs : 2 ≤ s) :
    (∀ x ∈ Families.pivots s, x ∈ z.order) ∧
    ∃ tail, (List.range (s+l)).Perm ((Families.pivots s).map z.order.idxOf ++ tail) ∧
      tail.length = l+1 := by
  have mem : Families.pivots s ⊆ z.order := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hx
    simp only [Nat.one_mul]
    exact order_mem h.names (by omega) (by omega)
  have nd : ((Families.pivots s).map z.order.idxOf).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show (Families.pivots s).Nodup from List.nodup_range' _)
    intro x y hx hy ne e
    exact ne (index_injective (Gaps.mem_draws.mp h.names).2.1 (mem hx) (mem hy) e)
  have sub : (Families.pivots s).map z.order.idxOf ⊆ List.range (s+l) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have lt := List.idxOf_lt_length_iff.mpr (mem hx)
    rw [h.order_length] at lt
    exact List.mem_range.mpr (by omega)
  obtain ⟨tail,pm⟩ := remainder nd sub
  refine ⟨fun _ hx => mem hx,tail,pm,?_⟩
  have len := pm.length_eq
  simp only [List.length_range,List.length_map,Families.pivots,List.length_range',
    List.length_append] at len
  omega

private theorem setup_budget (k s l : Nat) :
    (s-1)*(k*(2*k)+2*k) + (l+1)*(k*(2*(s+l))) ≤ 20*(k+l+1)^2*(s+l) := by
  have h1 : (s-1)*(k*(2*k)+2*k) ≤ (s+l)*(k*(2*k)+2*k) :=
    Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_trans (Nat.add_le_add_right h1 _)
  grind

private theorem repair_one (h : Valid (s+l) z) (hs : 2 ≤ s) (hk : 0 < k) (a : Nat) :
    Repair k (20*(k+l+1)^2*(s+l))
      ((List.range (s+l)).flatMap fun i => carry (setup (i+1)) (windows z.word k))
      (ws k (setups a s l z)) := by
  obtain ⟨mem,tail,pm,len⟩ := named_ranks h hs
  let f := fun i => carry (setup (i+1)) (windows z.word k)
  have moved (x : Nat) (hx : x ∈ Families.pivots s) :
      Repair k (k*(2*k)+2*k) (f (z.order.idxOf x)) (windows (prepare a s l x z).word k) := by
    obtain ⟨p,r,word,_,_,size,after⟩ := indexed_setup h (mem x hx) a s l
    have old := h.stack
    have new := (valid_prepare (a := a) (s := s) (l := l) h (by omega) x).stack
    rw [word] at old
    rw [after] at new
    unfold f
    rw [word,after,← size]
    exact repair_move old new k
  have unused (i : Nat) (_ : i ∈ tail) :
      Repair k (k*(2*(s+l))) (f i) [] := by
    refine ⟨[],f i,[],.refl _,.nil,?_⟩
    have small := window_count h.stack hk (windows_nd _ k) (fun _ m => mem_windows.mp m)
    rw [h.len] at small
    simp only [f,carry,List.length_map,List.length_nil,Nat.add_zero]
    exact Nat.mul_le_mul_left _ small
  have both := (Repair.flat moved).append (Repair.flat unused)
  have none : (tail.flatMap fun _ => ([] : Cell)) = [] := by simp
  rw [none,List.append_nil,len,show (Families.pivots s).length = s-1 by simp [Families.pivots]] at both
  have pm' := pm.flatMap_right f
  rw [List.flatMap_append,List.flatMap_map] at pm'
  obtain ⟨x,y,w,left,right,cost⟩ := both
  rw [ws,setups,List.flatMap_map]
  exact ⟨x,y,w,pm'.trans left,right,Nat.le_trans cost (setup_budget _ _ _)⟩

private theorem transpose {α β : Type} (xs : List α) (ys : List β) (f : α → β → Cell) :
    (xs.flatMap fun x => ys.flatMap (f x)).Perm
      (ys.flatMap fun y => xs.flatMap fun x => f x y) := by
  have distribute (g h : β → Cell) :
      (ys.flatMap g ++ ys.flatMap h).Perm (ys.flatMap fun y => g y ++ h y) := by
    induction ys with
    | nil => exact .nil
    | cons y ys ih =>
      simp only [List.flatMap_cons]
      exact (regroup _ _ _ _).trans (ih.append_left _)
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (distribute _ _)

/-- Transport the partition through one round of restricted setups. -/
theorem setup_transport (h : ∀ z ∈ zs, Valid (s+l) z) (hs : 2 ≤ s) (hk : 0 < k)
    (part : Partition (ws k zs) parts) (a : Nat) :
    ∃ ys, Partition (ws k (zs.flatMap (setups a s l))) ys ∧
      ys.length ≤ (s+l)*parts.length + 20*(k+l+1)^2*zs.length*(s+l) := by
  let fs := (List.range (s+l)).map fun i => setup (i+1)
  have motion : ∀ f ∈ fs, Motion f := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact setup_motion _
  obtain ⟨ys,full,count⟩ := transport part fs motion
  simp only [fs,List.length_map,List.length_range] at count
  simp only [fs,List.flatMap_map,ws,carry,List.map_flatMap] at full
  let f := fun (i : Nat) (z : State) => carry (setup (i+1)) (windows z.word k)
  have pm := transpose (List.range (s+l)) zs f
  have ordered : Partition
      (zs.flatMap fun z => (List.range (s+l)).flatMap fun i => f i z) ys :=
    ⟨pm.symm.trans full.1,full.2⟩
  have fix := Repair.flat (fun z hz => repair_one (h z hz) hs hk a)
  have size : ∀ u ∈ zs.flatMap (fun z => (List.range (s+l)).flatMap fun i => f i z),
      u.length = k := by
    intro u hu
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hu
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    exact (List.length_map _).trans (mem_windows.mp hv).length
  have fresh : ∀ u ∈ zs.flatMap (fun z => ws k (setups a s l z)), (u.map Prod.fst).Nodup := by
    intro u hu
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hu
    obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp hz
    exact (mem_windows.mp hw).fresh
  obtain ⟨ps,P,B⟩ := fix.apply ordered size fresh
  refine ⟨ps,?_,?_⟩
  · rw [ws,List.flatMap_assoc]
    exact P
  rw [count,← Nat.mul_assoc zs.length,Nat.mul_comm zs.length] at B
  exact B

end BurntMean.Named
