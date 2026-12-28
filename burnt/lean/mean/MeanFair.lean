import mean.MeanTrial

/-!
# Conditional law of the paired orientation choices

A cell consists of all outcomes of the concealed fair coins for a
single marked trial, with the same ordered ranks throughout. A fixed
insertion transports a cell. Pairing two insertion triples at a
previously fixed mark instead doubles its size. These refinements
are exact partitions of the full uniform draws, even if later choices
of designated marks depend on the cell.
-/
namespace BurntMean.Coins

abbrev Row := List Mark
abbrev Cell := List Row

structure Fair (c : Cell) (k : Nat) : Prop where
  size : c.length = 2^k
  distinct : c.Nodup
  fresh : ∀ u ∈ c, (u.map Prod.fst).Nodup
  same : ∀ u ∈ c, ∀ v ∈ c, u.map Prod.fst = v.map Prod.fst
  fixed : ∃ z : Row, (z.map Prod.fst).Nodup ∧ ∀ u ∈ c, z ⊆ u ∧ u.length ≤ z.length + k

variable {c : Cell} {k t i b d : Nat} {q : Triple}

theorem singleton (u : Row) (nd : (u.map Prod.fst).Nodup) : Fair [u] 0 := by
  constructor <;> simp [nd]
  exact ⟨u,nd,fun _ h => h, Nat.le_refl _⟩

open Classical in
noncomputable def passing (c : Cell) := (c.filter (fun u => decide (Test u ∧ ∀ m ∈ u, 1 ≤ m.1))).length

/-- A fixed rank order admits at most one passing vector. The conditional
probability is therefore at most 2⁻ᵏ after k successful pairings. -/
theorem Fair.passing (h : Fair c k) : 2^k * passing c ≤ c.length := by
  classical
  let us := c.filter (fun u => decide (Test u ∧ ∀ m ∈ u, 1 ≤ m.1))
  have nd : us.Nodup := h.distinct.filter _
  have only (u) (hu : u ∈ us) (v) (hv : v ∈ us) : u = v := by
    obtain ⟨m,r⟩ := List.mem_filter.mp hu
    obtain ⟨n,s⟩ := List.mem_filter.mp hv
    exact (of_decide_eq_true r).1.unique (of_decide_eq_true s).1 (of_decide_eq_true r).2 (h.same u m v n)
  have le : us.length ≤ 1 := by
    generalize us = L at *
    cases L with
    | nil => decide
    | cons u L =>
      cases L with
      | nil => simp
      | cons v vs =>
        have e := only u (.head _) v (.tail _ (.head _))
        exact False.elim ((List.nodup_cons.mp nd).1 (e.symm ▸ (.head _)))
  rw [h.size]
  exact Nat.le_trans (Nat.mul_le_mul_left _ le) (Nat.le_of_eq (Nat.mul_one _))

/-- Rank equality and inequality and the two signs of each cut are
preserved under one deterministic step. -/
structure Motion (f : Mark → Mark) : Prop where
  same : ∀ x y, (f x).1 = (f y).1 ↔ x.1 = y.1
  inj : ∀ x y, f x = f y → x = y

theorem Motion.comp {f g : Mark → Mark} (a : Motion f) (b : Motion g) :
    Motion (f ∘ g) :=
  ⟨fun x y => (a.same _ _).trans (b.same x y),fun x y e => b.inj x y (a.inj _ _ e)⟩

theorem step_motion (j : Nat) : Motion (step j) := by
  constructor
  · intro x y
    unfold step
    split <;> split <;> dsimp <;> omega
  · rintro ⟨i,s⟩ ⟨k,t⟩
    unfold step
    split <;> split <;> simp <;> intro h <;> try omega
    all_goals simp [show i = k by omega]

theorem run_motion (q : Triple) : Motion (run q) :=
  (step_motion q.2.2).comp ((step_motion q.2.1).comp (step_motion q.1))

def carry (f : Mark → Mark) (c : Cell) := c.map (List.map f)

theorem Fair.carry {f : Mark → Mark} (h : Fair c k) (m : Motion f) :
    Fair (carry f c) k := by
  have ranks (w : Row) :
      (w.map f).map Prod.fst = (w.map Prod.fst).map (fun i => (f (i,false)).1) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun x _ => (m.same _ _).mpr rfl)
  constructor
  · rw [Coins.carry,List.length_map,h.size]
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ h.distinct
    intro x y ne e
    exact ne ((List.map_inj_right m.inj).mp e)
  · intro u hu
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    rw [ranks]
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (h.fresh w hw)
    intro x y ne e
    exact ne ((m.same _ _).mp e)
  · intro u hu v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    rw [ranks,ranks,h.same w hw z hz]
  · obtain ⟨z,nd,fixed⟩ := h.fixed
    refine ⟨z.map f,?_,?_⟩
    · rw [ranks]
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ nd
      intro x y ne e
      exact ne ((m.same _ _).mp e)
    · intro u hu
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
      obtain ⟨sub,len⟩ := fixed w hw
      refine ⟨?_,by simpa using len⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (sub hy)


private theorem rank_unique {u : Row} {s e : Bool}
    (nd : (u.map Prod.fst).Nodup) (x : (i,s) ∈ u) (y : (i,e) ∈ u) : s = e := by
  induction u with
  | nil => contradiction
  | cons m u ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp x with rfl|xx <;> rcases List.mem_cons.mp y with h|y
    · exact (Prod.mk.inj h.symm).2
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,y,rfl⟩))
    · subst m
      exact False.elim (nd.1 (List.mem_map.mpr ⟨_,xx,rfl⟩))
    · exact ih nd.2 xx y

def twin (i b : Nat) (c : Cell) (q : Triple) :=
  carry (run (choose i b false q)) c ++ carry (run (choose i b true q)) c

theorem Fair.pair (h : Fair c k) (small : 20*b ≤ d) (hq : InBox b b b q)
    (stable : ∃ s, ∀ u ∈ c, (i,s) ∈ u)
    (space : ∀ u ∈ c, ∀ x ∈ u, x.1 = i ∨ Apart i d x.1) :
    Fair (twin i b c q) (k+1) := by
  have left := h.carry (run_motion (choose i b false q))
  have right := h.carry (run_motion (choose i b true q))
  have alt (u) (m : u ∈ twin i b c q) :
      ∃ w ∈ Coins.carry (run (choose i b false q)) c, u.map Prod.fst = w.map Prod.fst := by
    rcases List.mem_append.mp m with m|m
    · exact ⟨_,m,rfl⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    refine ⟨_,List.mem_map_of_mem hz,?_⟩
    rw [isolate small (space _ hz) hq,List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,toggle]
    split <;> rfl
  constructor
  · rw [twin,List.length_append,left.size,right.size,Nat.pow_succ,Nat.mul_two]
  · refine List.nodup_append.mpr ⟨left.distinct,right.distinct,?_⟩
    obtain ⟨s,fix⟩ := stable
    intro x hx y hy e
    have nd := left.fresh _ hx
    have l : (q.2.2,s) ∈ x := by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨_,fix _ hz,designated i s false hq⟩
    have r : (q.2.2,!s) ∈ y := by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact List.mem_map.mpr ⟨_,fix _ hz,designated i s true hq⟩
    rw [← e] at r
    have := rank_unique nd l r
    cases s <;> contradiction
  · intro u m
    rcases List.mem_append.mp m with m|m
    · exact left.fresh u m
    · exact right.fresh u m
  · intro u mu v mv
    obtain ⟨z,hz,lu⟩ := alt _ mu
    obtain ⟨w,hw,lv⟩ := alt _ mv
    rw [lu,lv,left.same _ hz _ hw]
  · obtain ⟨z,nd,fixed⟩ := left.fixed
    let y := q.2.2
    let z' := z.filter (fun x => decide (x.1 ≠ y))
    have remove : z'.map Prod.fst = (z.map Prod.fst).filter (fun i => decide (i ≠ y)) :=
      by rw [List.filter_map]; rfl
    have bound : z.length ≤ z'.length+1 := by
      have ee : z'.map Prod.fst = (z.map Prod.fst).erase y := by
        rw [remove,nd.erase_eq_filter]
        congr 1
        funext x
        by_cases h : x = y <;> simp [h]
      have le := congrArg List.length ee
      rw [List.length_map] at le
      by_cases b : y ∈ z.map Prod.fst
      · rw [List.length_erase_of_mem b,List.length_map] at le
        omega
      · rw [List.erase_of_not_mem b,List.length_map] at le
        omega
    refine ⟨z',by rw [remove]; exact nd.filter _,?_⟩
    intro u hu
    rcases List.mem_append.mp hu with m|m
    · obtain ⟨sub,len⟩ := fixed _ m
      exact ⟨fun _ a => sub (List.mem_filter.mp a).1,by omega⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
    obtain ⟨sub,len⟩ := fixed _ (List.mem_map_of_mem hw)
    rw [isolate small (space _ hw) hq]
    refine ⟨?_,by rw [List.length_map]; omega⟩
    intro x hx
    obtain ⟨mem,ne⟩ := List.mem_filter.mp hx
    exact List.mem_map.mpr ⟨x,sub mem,if_neg (of_decide_eq_true ne)⟩


private theorem interleave {α β : Type} (xs : List α) (f g : α → List β) :
    (xs.flatMap f ++ xs.flatMap g).Perm (xs.flatMap (fun x => f x ++ g x)) := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right _).trans
      (by rw [List.append_assoc]; exact ih.append_left _)

def draws (t : Nat) (c : Cell) := (box t (t+1) (t+2)).flatMap fun q => carry (run q) c

/-- Under the unchanged law of uniform triples, exactly b³ pairs
can be treated as fresh fair coins, while all remaining draws simply
transport every hidden outcome. All displayed equalities are on
multisets, so repeated rows retain their full weights. -/
theorem split_draws (h : Fair c k) (dt : d ≤ t) (small : 20*b ≤ d) (bottom : i+2*b ≤ t)
    (stable : ∃ s, ∀ u ∈ c, (i,s) ∈ u)
    (space : ∀ u ∈ c, ∀ x ∈ u, x.1 = i ∨ Apart i d x.1) :
    ∃ win rest : List Cell,
      (draws t c).Perm (win.flatten ++ rest.flatten) ∧
      win.length = b^3 ∧ 2*b^3 + rest.length = t*(t+1)*(t+2) ∧
      (∀ z ∈ win, Fair z (k+1)) ∧ ∀ z ∈ rest, Fair z k := by
  obtain ⟨ys,pm,len⟩ := decompose dt small bottom
  refine ⟨(box b b b).map (twin i b c),ys.map (fun q => carry (run q) c),?_,?_,?_,?_,?_⟩
  · refine (pm.flatMap_right (fun q => carry (run q) c)).trans ?_
    rw [List.flatMap_append]
    apply List.Perm.append_right
    rw [paired,List.flatMap_append,List.flatMap_map,List.flatMap_map]
    exact interleave (box b b b)
      (fun q => carry (run (choose i b false q)) c)
      (fun q => carry (run (choose i b true q)) c)
  · simp [box_length,Nat.pow_succ]
  · rwa [List.length_map]
  · intro z m
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
    exact h.pair small (box_mem.mp hw) stable space
  · intro z m
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
    exact h.carry (run_motion _)


/-- Mark-by-mark upper bound on the number of accepted rows in any
disjoint partition obtained by keeping paired choices concealed. -/
theorem passing_le_cells {cells : List Cell}
    (h : ∀ z ∈ cells, ∃ j, Fair z j) : passing cells.flatten ≤ cells.length := by
  induction cells with
  | nil => exact Nat.le_refl 0
  | cons z cells ih =>
    obtain ⟨j,hj⟩ := h z (.head _)
    have atMost : passing z ≤ 1 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^j from Nat.pow_pos (by decide))
      rw [Nat.mul_one,← hj.size]
      simpa only [hj.size] using hj.passing
    specialize ih (fun y hy => h y (.tail _ hy))
    have add : passing (z::cells).flatten = passing z + passing cells.flatten := by
      unfold passing
      rw [List.flatten_cons,List.filter_append,List.length_append]
    rw [add,List.length_cons]
    omega

end BurntMean.Coins
