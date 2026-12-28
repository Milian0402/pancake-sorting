import mean.MeanEntries
import mean.MeanEnum

/-!
# Transport of windows through uniform insertions

Every old window survives an insertion. A new one must use the fresh
cut, which allows two orientations at each of its k positions. The
same accounting applies to three insertions, keeping all copies of
every history and grouping old windows by the three insertion ranks.
-/
namespace BurntMean.Coins
open Split

variable {l r : Stack} {a : Int} {n k : Nat} {u : Row}

private theorem blue {i : Nat} {x y : Int} (hi : 0 < i) (e : x+y = 1) :
    relabel i x + relabel i y = 1 := by
  unfold relabel first bump
  repeat' first | omega | split

private theorem carried (h : l ++ a :: r ∈ sample n) (pos : 0 < a.natAbs)
    (bounds : ∀ m ∈ u, 1 ≤ m.1 ∧ m.1 < n)
    {x : Int} (links : Linked (l ++ a :: r) x u) :
    Linked (splitStep l a r) (relabel a.natAbs x) (u.map (step (l.length+1))) := by
  induction u generalizing x with
  | nil => exact True.intro
  | cons m u ih =>
    have bm := bounds _ (.head _)
    rw [Linked] at links
    rw [List.map_cons,Linked,physical_step h bm.1 bm.2 m.2]
    exact ⟨blue pos links.1,ih (fun y hy => bounds y (.tail _ hy)) links.2⟩

theorem Window.after_split (h : l ++ a :: r ∈ sample n) (old : Window (l ++ a :: r) k u) :
    Window (splitStep l a r) k (u.map (step (l.length+1))) := by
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
  refine ⟨by rw [List.length_map,old.length],?_,?_,?_⟩
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    have := inside x hx
    rw [big]
    unfold step
    split <;> dsimp <;> omega
  · have nd := old.fresh
    rw [List.map_map]
    rw [List.Nodup,List.pairwise_map] at nd ⊢
    apply List.Pairwise.imp _ nd
    intro x y ne e
    exact ne (((step_motion _).same _ _).mp e)
  · cases u with
    | nil => simp
    | cons m u =>
      intro b bs eq
      rw [List.map_cons,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have bm := inside m (.head _)
      rw [physical_step h bm.1 bm.2 m.2]
      exact carried h pos (fun _ hx => inside _ (.tail _ hx)) (old.chain m u rfl)

private theorem avoid_iff (h : l ++ a :: r ∈ sample n) :
    u ∈ carry (step (l.length+1)) (windows (l ++ a :: r) k) ↔
      u ∈ windows (splitStep l a r) k ∧ l.length+1 ∉ u.map Prod.fst := by
  constructor
  · intro hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    have old := mem_windows.mp hv
    refine ⟨mem_windows.mpr (old.after_split h),?_⟩
    rw [List.map_map]
    intro m
    obtain ⟨x,hx,e⟩ := List.mem_map.mp m
    have := old.bounds x hx
    change (step (l.length+1) x).1 = l.length+1 at e
    unfold step at e
    split at e <;> dsimp at e <;> omega
  · rintro ⟨hu,m⟩
    have new := mem_windows.mp hu
    refine List.mem_map.mpr ⟨_,mem_windows.mpr (new.before_step h m),?_⟩
    rw [List.map_map]
    suffices eq : u.map (step (l.length+1) ∘ unstep (l.length+1)) = u.map id by simpa using eq
    apply List.map_congr_left
    intro x hx
    exact step_unstep (new.bounds x hx).1 (fun e => m (List.mem_map.mpr ⟨x,hx,e⟩))

theorem split_transport (h : l ++ a :: r ∈ sample n) (k : Nat) :
    ∃ extras : Cell, (windows (splitStep l a r) k).Perm
      (carry (step (l.length+1)) (windows (l ++ a :: r) k) ++ extras) ∧
      extras.length ≤ 2*k := by
  let fresh := fun u : Row => decide (l.length+1 ∈ u.map Prod.fst)
  let c := windows (splitStep l a r) k
  let old := carry (step (l.length+1)) (windows (l ++ a :: r) k)
  have nd : old.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (windows_nd _ _)
    intro x y ne e
    exact ne ((List.map_inj_right (step_motion _).inj).mp e)
  have dn : c.Nodup := windows_nd _ _
  have eq : (c.filter fun u => !fresh u).Perm old := by
    apply List.perm_iff_count.mpr
    intro u
    rw [List.Nodup.count (dn.filter _),nd.count]
    have equiv : u ∈ (c.filter fun u => !fresh u) ↔ u ∈ old := by
      rw [List.mem_filter]
      exact (show (u ∈ c ∧ (!fresh u) = true) ↔ u ∈ c ∧ l.length+1 ∉ u.map Prod.fst by
        simp [fresh]).trans (avoid_iff h).symm
    by_cases present : u ∈ old
    · rw [if_pos (equiv.mpr present),if_pos present]
    · rw [if_neg (fun m => present (equiv.mp m)),if_neg present]
  refine ⟨c.filter fresh,?_,?_⟩
  · exact (List.filter_append_perm fresh c).symm.trans
      (List.perm_append_comm.trans (eq.append_right _))
  · apply windows_at_rank (split_sample h) (l.length+1) (dn.filter _)
    · exact fun _ hu => mem_windows.mp (List.mem_filter.mp hu).1
    · exact fun _ hu => of_decide_eq_true (List.mem_filter.mp hu).2

end BurntMean.Coins


namespace BurntMean.Named
open Coins

variable {c d e : Cell} {b m t k i : Nat} {z : State} {zs : List State}

private def Fits (c d : Cell) (b : Nat) : Prop :=
  ∃ extra : Cell, c.Perm (d ++ extra) ∧ extra.length ≤ b

private theorem Fits.append (h : Fits c d b) {x y : Cell} (g : Fits x y m) :
    Fits (c ++ x) (d ++ y) (b+m) := by
  obtain ⟨u,hu,lu⟩ := h
  obtain ⟨v,hv,lv⟩ := g
  refine ⟨u ++ v,(hu.append hv).trans ?_,by rw [List.length_append]; omega⟩
  simp only [List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right _

private theorem Fits.trans (h : Fits c d b) (g : Fits d e m) : Fits c e (b+m) := by
  obtain ⟨u,hu,lu⟩ := h
  obtain ⟨v,hv,lv⟩ := g
  refine ⟨v ++ u,hu.trans ?_,by rw [List.length_append]; omega⟩
  rw [← List.append_assoc]
  exact hv.append_right _

private theorem Fits.map (h : Fits c d b) (f : Mark → Mark) :
    Fits (carry f c) (carry f d) b := by
  obtain ⟨u,p,le⟩ := h
  have q := p.map (List.map f)
  rw [List.map_append] at q
  exact ⟨_,q,by simpa using le⟩

private theorem Fits.perm (h : Fits c d b) (q : d.Perm e) : Fits c e b := by
  obtain ⟨u,p,le⟩ := h
  exact ⟨u,p.trans (q.append_right _),le⟩

private theorem collect {α : Type} {xs : List α} {f g : α → Cell}
    (h : ∀ x ∈ xs, Fits (f x) (g x) b) :
    Fits (xs.flatMap f) (xs.flatMap g) (xs.length*b) := by
  induction xs with
  | nil => exact ⟨[],.nil,Nat.zero_le _⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (h x (.head _)).append (ih (fun _ m => h _ (.tail _ m)))

private theorem interleave {α : Type} (xs : List α) (f g : α → Cell) :
    (xs.flatMap fun x => f x ++ g x).Perm (xs.flatMap f ++ xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    refine (ih.append_left _).trans ?_
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _

private theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Cell) :
    (xs.flatMap fun x => ys.flatMap (f x)).Perm
      (ys.flatMap fun y => xs.flatMap fun x => f x y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (interleave ys (f x) _).symm

private def advance (t : Nat) (c : Cell) :=
  (List.range t).flatMap fun i => carry (step (i+1)) c

private theorem Fits.advance (h : Fits c d b) (t : Nat) :
    Fits (Named.advance t c) (Named.advance t d) (t*b) := by
  unfold Named.advance
  simpa only [List.length_range] using
    collect (xs := List.range t) (fun i _ => h.map (step (i+1)))


private theorem birth_fits (h : Valid t z) (hi : i < t) (k : Nat) :
    Fits (windows (birth t i z).word k)
      (carry (step (i+1)) (windows z.word k)) (2*k) := by
  have lt : i < z.word.length := by rw [h.len]; exact hi
  obtain ⟨p,b,r,eq,len⟩ : ∃ p b r, z.word = p ++ b :: r ∧ p.length = i := by
    exact ⟨z.word.take i, z.word[i], z.word.drop (i+1),
      by rw [← List.drop_eq_getElem_cons lt,List.take_append_drop],
      List.length_take_of_le (Nat.le_of_lt lt)⟩
  have old := h.stack
  rw [eq] at old
  rw [birth,← len]
  dsimp only
  rw [eq,choice_index,Option.getD_some]
  exact split_transport old k

theorem birth_size (t : Nat) (zs : List State) :
    (zs.flatMap (births t)).length = zs.length*t := by
  simp [List.length_flatMap,births,List.map_const',List.sum_replicate_nat]

private theorem all_births (h : ∀ z ∈ zs, Valid t z) (k : Nat) :
    Fits (ws k (zs.flatMap (births t))) (advance t (ws k zs))
      (2*k*(zs.flatMap (births t)).length) := by
  have point (z) (hz : z ∈ zs) :
      Fits (ws k (births t z)) (advance t (windows z.word k)) (t*(2*k)) := by
    rw [ws,births,List.flatMap_map,advance]
    simpa only [List.length_range] using collect (xs := List.range t)
      (fun i hi => birth_fits (h z hz) (List.mem_range.mp hi) k)
  rw [birth_size,Nat.mul_comm (2*k),Nat.mul_assoc]
  unfold ws
  rw [List.flatMap_assoc]
  apply (collect point).perm
  unfold advance carry
  simp only [List.map_flatMap]
  exact exchange zs (List.range t) (fun z i => (windows z.word k).map (List.map (step (i+1))))

/-- Each child inherits all the parent's windows. At most 2k new windows
can use the fresh cut. The decomposition retains all multiplicities. -/
theorem single_transport (h : ∀ z ∈ zs, Valid t z) (k : Nat) :
    ∃ extras : Cell, (ws k (zs.flatMap (births t))).Perm
      (((List.range t).flatMap (fun i => carry (step (i+1)) (ws k zs))) ++ extras) ∧
      extras.length ≤ 2*k*(zs.flatMap (births t)).length :=
  all_births h k


private theorem congr_flat {α : Type} (xs : List α) {f g : α → Cell}
    (h : ∀ x, (f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact (h a).append ih

private theorem advance_flat {α : Type} (xs : List α) (f : α → Cell) (t : Nat) :
    (advance t (xs.flatMap f)).Perm (xs.flatMap fun x => advance t (f x)) := by
  unfold advance carry
  simp only [List.map_flatMap]
  exact exchange (List.range t) xs (fun i x => (f x).map (List.map (step (i+1))))

private theorem three_positions (t : Nat) (c : Cell) :
    (advance (t+2) (advance (t+1) (advance t c))).Perm (Coins.draws t c) := by
  have eq : Coins.draws t c =
      (List.range t).flatMap fun i => (List.range (t+1)).flatMap fun j =>
        (List.range (t+2)).flatMap fun m =>
          carry (run (i+1,j+1,m+1)) c := by
    let box' := (List.range' 1 t).flatMap fun i =>
      ((List.range' 1 (t+1)).flatMap fun j => (List.range' 1 (t+2)).map (Prod.mk j)).map
        (Prod.mk i)
    change box'.flatMap (fun q => carry (run q) c) = _
    have range (n : Nat) : List.range' 1 n = (List.range n).map (·+1) := by
      rw [List.range'_eq_map_range]
      exact List.map_congr_left (fun i _ => Nat.add_comm _ i)
    simp only [box',range,List.flatMap_map,List.flatMap_assoc,List.map_map,Function.comp_def]
  rw [eq]
  have congr (c d : Cell) (pm : c.Perm d) :
      (advance (t+2) c).Perm (advance (t+2) d) :=
    congr_flat (List.range (t+2)) (fun j => pm.map (List.map (step (j+1))))
  refine (congr _ _ (advance_flat (List.range t) (fun i => carry (step (i+1)) c)
    (t+1))).trans ?_
  refine (advance_flat _ _ _).trans ?_
  apply congr_flat
  intro i
  refine (advance_flat (List.range (t+1))
    (fun j => carry (step (j+1)) (carry (step (i+1)) c)) _).trans ?_
  apply congr_flat
  intro j
  apply congr_flat
  intro m
  simp only [carry,List.map_map,Function.comp_def]
  exact .refl _

/-- Three insertions introduce at most 6k windows per history. The
old part is exactly the box of triples used in the pairing argument. -/
theorem triple_transport (h : ∀ z ∈ zs, Valid t z) (k : Nat) :
    ∃ extras : Cell, (ws k (iterate t zs 3)).Perm (Coins.draws t (ws k zs) ++ extras) ∧
      extras.length ≤ 6*k*(iterate t zs 3).length := by
  have first := all_births h k
  have second := all_births (valid_iterate h 1) k
  have third := all_births (valid_iterate h 2) k
  have main := third.trans ((second.trans (first.advance (t+1))).advance (t+2))
  have pm := main.perm (three_positions t (ws k zs))
  obtain ⟨extras,g,le⟩ := pm
  refine ⟨extras,g,Nat.le_trans le (Nat.le_of_eq ?_)⟩
  simp only [iterate,birth_size,Nat.add_zero]
  grind

end BurntMean.Named

