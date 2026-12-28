import Tiles

/-!
The deterministic selection step of Qin, Sun and Wang, Lemma 13.
Theorem dense_programs takes a lower bound on the number of heavy
bin tuples, before separating orientations. It produces distinct
ordered batches and a visible Program for each. Theorem light_bound
counts the rows missed by the heavy support. The argument does not
estimate the fraction of states satisfying the density hypothesis.
-/
namespace BurntLimit.Boxes

open Centers.Projection Batching Tiles

abbrev Bins := Nat → List Nat
abbrev Cell := Nat × Nat

def get (l : List Nat) (i : Nat) : Nat := l[i]?.getD 0

private theorem readAt {l : List Nat} {i : Nat} (h : i < l.length) :
    get l i = l[i] := by simp [get,List.getElem?_eq_getElem h]

private theorem lt_line (xs : List Nat) (sorted : xs.Pairwise (· < ·))
    {i j : Nat} (hi : i < j) (hj : j < xs.length) :
    get xs i < get xs j := by
  rw [readAt (Nat.lt_trans hi hj), readAt hj]
  exact List.pairwise_iff_getElem.mp sorted _ _ _ _ hi

private theorem low {a : Nat} (ha : 0 < a) {xs : List Nat}
    (sorted : xs.Pairwise (· < ·)) (long : a ≤ xs.length) {x : Nat}
    (mem : x ∈ xs.take a) : x ≤ get xs (a-1) := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  rw [List.getElem_take, ← readAt]
  rw [List.length_take] at hi
  by_cases eq : i = a-1
  · simp [eq]
  · exact Nat.le_of_lt (lt_line xs sorted (by omega) (by omega))

private theorem high {a : Nat} (ha : 0 < a) {xs : List Nat}
    (sorted : xs.Pairwise (· < ·)) {x : Nat}
    (mem : x ∈ xs.drop a) : get xs (a-1) < x := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  rw [List.getElem_drop, ← readAt]
  rw [List.length_drop] at hi
  exact lt_line xs sorted (by omega) (by omega)

/-- Choose disjoint ordered ranges from overlapping bin lists. Take the
column with least a-th value and drop a entries in all remaining columns. -/
theorem thin (a : Nat) (ha : 0 < a) (js : List Nat) (nd : js.Nodup)
    (box : Bins) (wide : ∀ j ∈ js, (box j).Pairwise (· < ·) ∧ js.length*a ≤ (box j).length) :
    ∃ (ord : List Nat) (bins : Bins), ord.Perm js ∧
      (∀ j ∈ js, (bins j).length = a ∧ bins j ⊆ box j) ∧
      (ord.flatMap bins).Pairwise (· < ·) := by
  by_cases empty : js = []
  · subst js
    exact ⟨[],box,.nil,by simp,by simp⟩
  let cost := fun j => get (box j) (a-1)
  have ne : js.map cost ≠ [] := by simp [empty]
  obtain ⟨j,mem,minimal⟩ := List.mem_map.mp (List.min_mem ne)
  have best (i) (mi : i ∈ js) : cost j ≤ cost i := by
    rw [minimal]
    exact List.min_le_of_mem (List.mem_map_of_mem mi)
  have sj := wide j mem
  obtain ⟨u,v,e⟩ := List.mem_iff_append.mp mem
  let rest := u ++ v
  have perm : (j::rest).Perm js := by rw [e]; exact List.perm_middle.symm
  have sz := perm.length_eq
  rw [List.length_cons] at sz
  have clean := List.nodup_cons.mp (perm.symm.nodup nd)
  have sub (i) (hi : i ∈ rest) : i ∈ js := perm.mem_iff.mp (.tail _ hi)
  have width (i) (hi : i ∈ rest) :
      ((box i).drop a).Pairwise (· < ·) ∧ rest.length*a ≤ ((box i).drop a).length := by
    obtain ⟨s,w⟩ := wide i (sub i hi)
    rw [← sz,Nat.succ_mul] at w
    exact ⟨s.drop,by rw [List.length_drop]; omega⟩
  obtain ⟨ord,bins,ordp,used,sorted⟩ :=
    thin a ha rest clean.2 (fun i => (box i).drop a) width
  let out i := if i=j then (box j).take a else bins i
  have untouched (i) (hi : i ∈ rest) : out i = bins i := by
    have neq : i ≠ j := by intro eq; exact clean.1 (eq ▸ hi)
    simp [out,neq]
  have long : a ≤ (box j).length := by
    rw [← sz,Nat.succ_mul] at sj
    omega
  refine ⟨j::ord,out,(ordp.cons _).trans perm,?_,?_⟩
  · intro i hi
    rcases List.mem_cons.mp (perm.mem_iff.mpr hi) with rfl|m
    · simp [out,List.length_take, Nat.min_eq_left long,List.take_subset]
    · rw [untouched _ m]
      exact ⟨(used i m).1,List.Subset.trans (used i m).2 (List.drop_subset ..)⟩
  · have eq : ord.flatMap out = ord.flatMap bins := by
      rw [List.flatMap_def,List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left (fun i h => untouched i (ordp.mem_iff.mp h)))
    rw [List.flatMap_cons,eq,show out j = (box j).take a from if_pos rfl]
    refine List.pairwise_append.mpr ⟨sj.1.take,sorted,?_⟩
    intro x hx y hy
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hy
    have mi := ordp.mem_iff.mp hi
    have orig := sub i mi
    exact Nat.lt_of_le_of_lt (Nat.le_trans (low ha sj.1 long hx) (best i orig))
      (high ha (wide i orig).1 ((used i mi).2 h))
termination_by js.length
decreasing_by simp [e]

/-- Copy numbers in each column, in input order. -/
def cells (ord : List Nat) (copies : Bins) : List Cell :=
  ord.flatMap (fun j => (copies j).map (fun i => (i,j)))

private theorem assign (ids vals : List Nat) (nd : ids.Nodup)
    (len : ids.length = vals.length) :
    ∃ f : Nat → Nat, ids.map f = vals := by
  induction ids generalizing vals with
  | nil => exact ⟨id,by simpa using len.symm⟩
  | cons i ids ih =>
    cases vals with
    | nil => contradiction
    | cons x vals =>
      obtain ⟨f,eq⟩ := ih vals (List.nodup_cons.mp nd).2 (by simpa using len)
      let g j := if j = i then x else f j
      refine ⟨g,?_⟩
      have old : ids.map g = ids.map f := by
        apply List.map_congr_left
        intro j hj
        have ne : j ≠ i := fun e => (List.nodup_cons.mp nd).1 (e ▸ hj)
        simp [g,ne]
      rw [List.map_cons, old,eq]
      simp [g]

theorem replicateChoices {τ : Nat} (opts : Bins) (is : List Nat)
    (nd : is.Nodup) (ok : ∀ i ∈ is, (opts i).Nodup ∧ (opts i).length = τ) :
    ∃ bs : List (List Nat), bs.Nodup ∧ bs.length = τ ^ is.length ∧
      ∀ ys ∈ bs, ∃ f : Nat → Nat, ys = is.map f ∧ ∀ i ∈ is, f i ∈ opts i := by
  induction is with
  | nil =>
    refine ⟨[[]],by simp,by simp,?_⟩
    intro ys mem
    exact ⟨id,by simpa using mem,by simp⟩
  | cons i is ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨n,l⟩ := ok i (.head _)
    obtain ⟨bs,nb,lb,c⟩ := ih nd' (fun j h => ok j (.tail _ h))
    refine ⟨(opts i).flatMap (fun r => bs.map (r :: ·)),?_,?_,?_⟩
    · refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
      · intro r _
        exact List.pairwise_map.mpr (List.Pairwise.imp
          (fun h eq => h (List.cons.inj eq).2) nb)
      · refine List.Pairwise.imp ?_ n
        intro x y ne u mu v mv eq
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp mu
        obtain ⟨w',_,rfl⟩ := List.mem_map.mp mv
        exact ne (List.cons.inj eq).1
    · have h (xs : List Nat) :
          (xs.flatMap (fun r => bs.map (r :: ·))).length = xs.length * bs.length := by
        induction xs with
        | nil => simp
        | cons r rs ih => rw [List.flatMap_cons,List.length_append,ih,List.length_map,
            List.length_cons,Nat.succ_mul,Nat.add_comm]
      rw [h,l,lb,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    · intro ys hy
      obtain ⟨r,mr,m⟩ := List.mem_flatMap.mp hy
      obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp m
      obtain ⟨f,rfl,mf⟩ := c vs hv
      let g j := if j = i then r else f j
      have old (j : Nat) (mj : j ∈ is) : g j = f j := by
        have ne : j ≠ i := fun e => ni (e ▸ mj)
        simp [g,ne]
      refine ⟨g,?_,?_⟩
      · rw [List.map_cons,List.map_congr_left old]
        simp [g]
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|m
        · simpa [g] using mr
        · rw [old j m]
          exact mf j m

/-- Each tuple supports at least τ distinct eligible rows. A common
orientation vector may be included in the eligibility predicate. -/
def Heavy (k τ : Nat) (eligible : Nat → Prop) (record : Nat → Nat → Nat)
    (box : Bins) : Prop :=
  ∀ t : Nat → Nat, (∀ j < k, t j ∈ box j) →
    ∃ rs : List Nat, rs.Nodup ∧ τ ≤ rs.length ∧
      ∀ r ∈ rs, eligible r ∧ ∀ j < k, record r j = t j

/-- All prescribed orders use the same ordered batch of distinct rows.
The bin numbers strictly increase along the entire concatenation, so
the selected columns are consecutive on restriction to the marked list. -/
theorem select {k a τ : Nat} (hk : 0 < k) (ha : 0 < a)
    (box copies : Bins) (eligible : Nat → Prop) (record : Nat → Nat → Nat)
    (wide : ∀ j < k, (box j).Pairwise (· < ·) ∧ k*a ≤ (box j).length)
    (heavy : Heavy k τ eligible record box)
    (prescribed : ∀ j < k, (copies j).Perm (List.range a)) :
    ∃ (ord : List Nat) (bs : List (List Nat)), ord.Perm (List.range k) ∧
      bs.Nodup ∧ bs.length = τ ^ a ∧
      ∀ ys ∈ bs, ∃ f : Nat → Nat, ys = (List.range a).map f ∧ ys.Nodup ∧
        (∀ i < a, eligible (f i)) ∧
        ((cells ord copies).map (fun c => record (f c.1) c.2)).Pairwise (· < ·) := by
  obtain ⟨ord,bins,perm,size,increasing⟩ :=
    thin a ha (List.range k) List.nodup_range box (by simpa using wide)
  have ext (j) : ∃ t : Nat → Nat, j < k → (copies j).map t = bins j := by
    by_cases h : j < k
    · have p := prescribed j h
      have l := (size j (List.mem_range.mpr h)).1
      obtain ⟨t,eq⟩ := assign (copies j) (bins j) (p.symm.nodup List.nodup_range)
        (by rw [p.length_eq,List.length_range,l])
      exact ⟨t,fun _ => eq⟩
    · exact ⟨id,fun hj => (h hj).elim⟩
  let target j := Classical.choose (ext j)
  have placed (j) (hj : j < k) : (copies j).map (target j) = bins j :=
    Classical.choose_spec (ext j) hj
  have pick (i) : ∃ opts : List Nat, i < a → opts.Nodup ∧ opts.length = τ ∧
      ∀ r ∈ opts, eligible r ∧ ∀ j < k, record r j = target j i := by
    by_cases hi : i < a
    · have inside (j) (hj : j < k) : target j i ∈ box j := by
        apply (size j (List.mem_range.mpr hj)).2
        rw [← placed j hj]
        exact List.mem_map_of_mem ((prescribed j hj).mem_iff.mpr (List.mem_range.mpr hi))
      obtain ⟨rs,nd,l,g⟩ := heavy (fun j => target j i) inside
      exact ⟨rs.take τ,fun _ => ⟨nd.take,by simp [Nat.min_eq_left l],fun r m =>
        g r (List.take_subset _ _ m)⟩⟩
    · exact ⟨[],fun h => (hi h).elim⟩
  let opts i := Classical.choose (pick i)
  have pick' (i) (hi : i < a) := Classical.choose_spec (pick i) hi
  obtain ⟨bs,nb,lb,g⟩ := replicateChoices (τ := τ) opts (List.range a)
    List.nodup_range (fun i m =>
      let h := pick' i (List.mem_range.mp m)
      ⟨h.1,h.2.1⟩)
  refine ⟨ord,bs,perm,nb,by simpa using lb,?_⟩
  intro ys my
  obtain ⟨f,rfl,mf⟩ := g ys my
  have hit (i) (hi : i < a) := (pick' i hi).2.2 _ (mf i (List.mem_range.mpr hi))
  have block (j) (hj : j < k) :
      (copies j).map (fun i => record (f i) j) = bins j := by
    rw [← placed j hj]
    apply List.map_congr_left
    intro i hi
    exact (hit i (List.mem_range.mp ((prescribed j hj).mem_iff.mp hi))).2 j hj
  have valid (j) (mj : j ∈ ord) := List.mem_range.mp (perm.mem_iff.mp mj)
  refine ⟨f,rfl,?_,fun i hi => (hit i hi).1,?_⟩
  · have m : 0 ∈ ord := perm.mem_iff.mpr (List.mem_range.mpr hk)
    have h := (List.pairwise_flatMap.mp increasing).1 0 m
    rw [← block 0 hk] at h
    apply ((prescribed 0 hk).map f).nodup
    refine List.pairwise_map.mpr (List.Pairwise.imp ?_ (List.pairwise_map.mp h))
    intro i j lt e
    rw [e] at lt
    exact Nat.lt_irrefl _ lt
  · rw [cells,List.map_flatMap]
    have eq : (fun j => ((copies j).map (fun i => (i,j))).map (fun c =>
          record (f c.1) c.2)) = (fun j => (copies j).map (fun i => record (f i) j)) := by
      funext j
      simp [Function.comp_def]
    rw [eq,List.flatMap_def,List.map_congr_left (fun j m => block j (valid j m))]
    exact increasing

/-- The order prescribed by a rack, read in the reference direction. -/
def column (r : Rack) (j : Nat) : List Nat :=
  (loads r).flatMap (fun x => if x.2 = j then [x.1] else [])

private theorem extract (x : Nat) (js : List Nat) (nd : js.Nodup) (j : Nat) :
    (js.flatMap (fun y => if y=j then [x] else [])) = if j ∈ js then [x] else [] := by
  induction js with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons,ih (List.nodup_cons.mp nd).2]
    by_cases h : j = y
    · simp [h,(List.nodup_cons.mp nd).1]
    · simp [h,Ne.symm h]

theorem column_perm {r : Rack} {k a : Nat}
    (inventory : (loads r).Perm ((List.range a).flatMap (fun i => demands i k)))
    (j : Nat) (hj : j < k) : (column r j).Perm (List.range a) := by
  unfold column
  apply (inventory.flatMap_right _).trans
  have one (i : Nat) : (demands i k).flatMap
      (fun x => if x.2 = j then [x.1] else []) = [i] := by
    rw [demands,List.flatMap_map]
    change (columns k).flatMap (fun y => if y=j then [i] else []) = _
    rw [extract i (columns k) ((List.reverse_perm (List.range k)).symm.nodup List.nodup_range)]
    simp [columns,hj]
  rw [List.flatMap_assoc]
  simp only [one,List.flatMap_singleton']
  exact .refl _

/-- Assign unused empty packets to column zero so that the permutation
counts all ports, even ports outside the indices of working columns. -/
private def index (k : Nat) (b : Bin) : Nat := if b.1.1 < k then b.1.1 else 0
private def group (k : Nat) (r : Rack) (j : Nat) : Rack :=
  r.filter (fun b => index k b == j)

private theorem regroup (k : Nat) (r : Rack) (ord : List Nat) (nd : ord.Nodup)
    (all : ∀ b ∈ r, index k b ∈ ord) :
    (ord.flatMap (group k r)).Perm r := by
  induction ord generalizing r with
  | nil =>
    cases r with
    | nil => exact .nil
    | cons b r => exact (List.not_mem_nil (all b (.head _))).elim
  | cons j ord ih =>
    let rs := r.filter (fun b => !(index k b == j))
    obtain ⟨nj,n⟩ := List.nodup_cons.mp nd
    have stay (b) (mb : b ∈ rs) : index k b ∈ ord := by
      obtain ⟨m,e⟩ := List.mem_filter.mp mb
      exact (List.mem_cons.mp (all b m)).resolve_left (by simpa using e)
    have eq (i) (mi : i ∈ ord) : group k r i = group k rs i := by
      have ne : i ≠ j := by intro e; exact nj (e ▸ mi)
      unfold group rs
      rw [List.filter_filter]
      apply List.filter_congr
      intro b _
      by_cases h : index k b = i <;> simp [h,ne]
    have same : ord.flatMap (group k r) = ord.flatMap (group k rs) := by
      rw [List.flatMap_def,List.flatMap_def,List.map_congr_left eq]
    rw [List.flatMap_cons,same]
    exact ((ih rs n stay).append_left _).trans (List.filter_append_perm _ _)

private theorem column_words (k : Nat) (r : Rack)
    (ok : ∀ b ∈ r, ∀ i ∈ b.2, b.1.1 < k) (d : Data) (j : Nat) :
    (contents d (group k r j)).flatten = (column r j).map (fun i => (d i j).word) := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    specialize ih (fun c m => ok c (.tail _ m))
    have step : column (b::r) j =
        (if b.1.1=j then b.2 else []) ++ column r j := by
      unfold column loads
      rw [List.flatMap_cons,List.flatMap_append,List.flatMap_map]
      by_cases h : b.1.1 = j <;> simp [h]
    rw [step,List.map_append,← ih]
    by_cases e : b.2 = []
    · simp [contents,group,List.filter_cons]
      split <;> simp [plain,e]
    · obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ e
      have live := ok b (.head _) i m
      by_cases h : b.1.1 = j
      · subst j
        simp [contents,group,index,live,plain]
      · simp [contents,group,index,live,h]

def reading (r : Rack) (dir : Nat → Bool) (j : Nat) :=
  if dir j then column r j else (column r j).reverse

def oriented (dir : Nat → Bool) (d : Data) (c : Cell) :=
  if dir c.2 then (d c.1 c.2).word else flip (d c.1 c.2).word

private def packets (k : Nat) (r : Rack) (d : Data) (dir : Nat → Bool) (j : Nat) :=
  let us := contents d (group k r j)
  if dir j then us else us.reverse.map reflect

private theorem turn_key (ws : List Word) : key (reflect ws) = key ws := by
  unfold key
  rw [reflect_reflect]
  split <;> split
  · exact List.le_antisymm (by assumption) (by assumption)
  · rfl
  · rfl
  · rcases List.le_total ws (reflect ws) with h | h <;> contradiction

theorem repack {k a : Nat} {r : Rack} (hk : 0 < k)
    (inventory : (loads r).Perm ((List.range a).flatMap (fun i => demands i k)))
    {ord : List Nat} (perm : ord.Perm (List.range k)) (dir : Nat → Bool) (d : Data) :
    ((ord.flatMap (packets k r d dir)).map key).Perm ((contents d r).map key) ∧
    (ord.flatMap (packets k r d dir)).flatten =
      (cells ord (reading r dir)).map (oriented dir d) := by
  have ok (b : Bin) (mb : b ∈ r) (i : Nat) (mi : i ∈ b.2) : b.1.1 < k := by
    have m : (i,b.1.1) ∈ loads r := List.mem_flatMap.mpr ⟨b,mb,List.mem_map_of_mem mi⟩
    obtain ⟨x,_,e⟩ := List.mem_flatMap.mp (inventory.mem_iff.mp m)
    obtain ⟨j,mj,eq⟩ := List.mem_map.mp e
    simpa [columns,(Prod.mk.inj eq).2] using mj
  have all (b : Bin) (_ : b ∈ r) : index k b ∈ ord := by
    apply perm.mem_iff.mpr
    rw [List.mem_range]
    unfold index
    split <;> omega
  have full := regroup k r ord (perm.nodup_iff.mpr List.nodup_range) all
  have reorder (js : List Nat) :
      ((js.flatMap (packets k r d dir)).map key).Perm
      ((contents d (js.flatMap (group k r))).map key) ∧
      (js.flatMap (packets k r d dir)).flatten =
        (cells js (reading r dir)).map (oriented dir d) := by
    induction js with
    | nil => exact ⟨.nil,rfl⟩
    | cons j js ih =>
      rw [List.flatMap_cons,List.map_append,List.flatMap_cons,List.flatten_append]
      have move : ((packets k r d dir j).map key).Perm
          ((contents d (group k r j)).map key) := by
        unfold packets
        cases dir j with
        | true => exact .refl _
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte,List.map_map,Function.comp_def,turn_key]
          exact (List.reverse_perm _).map _
      refine ⟨by simpa only [contents,List.map_append] using move.append ih.1,?_⟩
      rw [ih.2]
      have splitCells : cells (j::js) (reading r dir) =
          ((reading r dir j).map (fun i => (i,j))) ++ cells js (reading r dir) :=
        List.flatMap_cons
      rw [splitCells,List.map_append]
      congr 1
      have eq := column_words k r ok d j
      cases h : dir j with
      | true => simpa [packets,reading,oriented,h,Function.comp_def] using eq
      | false =>
        have refl (xs : List (List Word)) : (xs.reverse.map reflect).flatten =
            reflect xs.flatten := by
          induction xs with
          | nil => rfl
          | cons x xs ih =>
            rw [List.reverse_cons,List.map_append,List.flatten_append,ih]
            simp [reflect]
        simp only [packets,h,Bool.false_eq_true,↓reduceIte,refl]
        rw [eq]
        simp [reading,oriented,h,reflect,Function.comp_def]
  exact ⟨(reorder ord).1.trans ((full.map (plain d)).map key),(reorder ord).2⟩

/-- Selecting in strictly increasing rank order preserves physical
visibility. Unselected pieces and arbitrary hidden gaps may intervene. -/
theorem project {α : Type} (src : Word) (pieces : List Word) (seen : Visible pieces src)
    (xs : List α) (rank : α → Nat) (showWord : α → Word)
    (sorted : (xs.map rank).Pairwise (· < ·))
    (atRank : ∀ x ∈ xs, pieces[rank x]? = some (showWord x)) :
    Visible (xs.map showWord) src := by
  induction seen generalizing xs rank with
  | nil =>
    cases xs with
    | nil => exact .nil _
    | cons x xs => have e := atRank x (.head _); simp at e
  | @cons p b ps tail prev ih =>
    cases xs with
    | nil => exact .nil _
    | cons x xs =>
      rw [List.map_cons,List.pairwise_cons] at sorted
      have later (y) (my : y ∈ xs) := sorted.1 _ (List.mem_map_of_mem my)
      have reduce (ys : List α)
          (sub : ys ⊆ x::xs) (pos : ∀ y ∈ ys, 0 < rank y)
          (inc : (ys.map rank).Pairwise (· < ·)) : Visible (ys.map showWord) tail := by
        apply ih ys (fun y => rank y - 1)
        · apply List.pairwise_map.mpr
          refine (List.pairwise_map.mp inc).imp_of_mem ?_
          intro y z my _ lt
          have h := pos y my
          omega
        · intro y my
          have e := atRank y (sub my)
          rw [show rank y = rank y - 1 + 1 by have := pos y my; omega,
              List.getElem?_cons_succ] at e
          exact e
      by_cases first : rank x = 0
      · have matchWord : b = showWord x := by simpa [first] using atRank x (.head _)
        subst b
        exact .cons _ _ (reduce xs (fun _ m => .tail _ m)
          (fun y m => Nat.lt_of_le_of_lt (Nat.zero_le _) (later y m)) sorted.2)
      · apply Visible.before (p ++ b)
        refine reduce _ (List.Subset.refl _) ?_ ?_
        · intro y m
          rcases List.mem_cons.mp m with rfl|my
          · omega
          · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (later y my)
        · exact List.pairwise_cons.mpr sorted

/-- A row has the common signed gap action and the required orientation
vector at its current ranks on the input side. -/
def Ready (k : Nat) (π : Word) (out : Int → Int) (w : Nat → Word) (d : Data)
    (pieces : List Word) (rank : Nat → Nat → Nat) (dir : Nat → Bool) (x : Nat) : Prop :=
  w x ≠ [] ∧ (∃ q, Run out (w x) (display (order d x k)) q ∧ gaps q = π) ∧
  ∀ j < k, pieces[rank x j]? = some (if dir j then (d x j).word else flip (d x j).word)

/-- A packet preparation records both the visible input pieces and their
signed rearrangement before the batch runs. The counts bound setup flips
and the number of band endpoints that need to be recorded. -/
def Packet (k : Nat) (out : Int → Int) (w : Nat → Word) (src : Word)
    (ys : List Nat) (q : Nat) : Prop :=
  ∃ us vs : List (List Word), Visible us.flatten src ∧
    (us.map key).Perm (vs.map key) ∧ vs.length = q ∧
    vs.flatten.length ≤ ys.length*k ∧ Batch out vs.flatten (ys.map w)

/-- The selected bands in row order, before packing and orientation.
The names depend on the rows and their data, not the physical ranks. -/
def bandWords (k : Nat) (d : Data) (ys : List Nat) : List Word :=
  ys.flatMap (fun x => (columns k).map (fun j => (d x j).word))

/-- Keep the inventory of whole selected pieces. A certificate on an
arbitrary visible projection need not respect the current subdivision. -/
def BandPacket (k : Nat) (d : Data) (out : Int → Int) (w : Nat → Word) (src : Word)
    (ys : List Nat) (q : Nat) : Prop :=
  ∃ us vs : List (List Word), Visible us.flatten src ∧
    (us.map key).Perm (vs.map key) ∧ vs.length = q ∧
    vs.flatten.length ≤ ys.length*k ∧ Batch out vs.flatten (ys.map w) ∧
    (vs.flatten.map blockKey).Perm ((bandWords k d ys).map blockKey)

theorem BandPacket.packet {k q : Nat} {d : Data} {out : Int → Int} {w : Nat → Word}
    {src : Word} {ys : List Nat} (p : BandPacket k d out w src ys q) :
    Packet k out w src ys q := by
  obtain ⟨us,vs,v,e,l,c,b,_⟩ := p
  exact ⟨us,vs,v,e,l,c,b⟩

private theorem normalize (xs : List (List Word)) :
    ((xs.map key).flatten.map blockKey).Perm (xs.flatten.map blockKey) := by
  induction xs with
  | nil => exact .nil
  | cons u xs ih =>
    rw [List.map_cons,List.flatten_cons,List.map_append,List.flatten_cons,List.map_append]
    refine List.Perm.append ?_ ih
    unfold key
    split
    · exact .refl _
    · simp only [reflect,List.map_map,Function.comp_def,blockKey_flip]
      exact (List.reverse_perm _).map _

theorem packet_inventory {us vs : List (List Word)}
    (p : (us.map key).Perm (vs.map key)) :
    (us.flatten.map blockKey).Perm (vs.flatten.map blockKey) :=
  (normalize us).symm.trans ((p.flatten.map _).trans (normalize vs))

theorem rack_inventory {k : Nat} {ids : List Nat} {r : Rack} {vs : List (List Word)}
    (p : (loads r).Perm (ids.flatMap (fun i => demands i k)))
    (d : Data) (f : Nat → Nat)
    (eq : ((contents (fun i => d (f i)) r).map key).Perm (vs.map key)) :
    (vs.flatten.map blockKey).Perm ((bandWords k d (ids.map f)).map blockKey) := by
  apply (packet_inventory eq).symm.trans
  have inv := p.map (fun c => (d (f c.1) c.2).word)
  simp only [loads,demands,List.map_flatMap,List.map_map,Function.comp_def] at inv
  rw [bandWords,List.flatMap_map]
  exact inv.map _

theorem Packet.program {k q : Nat} {out : Int → Int} {w : Nat → Word}
    {src : Word} {ys : List Nat} (prepared : Packet k out w src ys q) :
    ∃ us, Visible us src ∧ Program us (ys.map w).flatten.length q
      ((ys.map w).flatMap (openings out)) ((ys.map w).flatMap (internal out)) := by
  obtain ⟨us,vs,vis,perm,len,_,batch⟩ := prepared
  have prog := Program.pack perm (Program.ofBatch batch)
  rw [Nat.add_zero,len] at prog
  exact ⟨_,vis,prog⟩

/-- A full box of heavy records in one orientation yields τ^a distinct
ordered batches. Each gives a packet certificate on visible bands. -/
theorem packet_batches {k a τ : Nat} {π : Word} (p : Pattern k π) (hk : 0 < k) (ha : 0 < a)
    (out : Int → Int) (w : Nat → Word) (d : Data)
    (pieces : List Word) (src : Word) (seen : Visible pieces src)
    (rank : Nat → Nat → Nat) (dir : Nat → Bool) (bin : Nat → Nat)
    (ordered : ∀ i j, bin i < bin j → i < j)
    (box : Bins) (wide : ∀ j < k, (box j).Pairwise (· < ·) ∧ k*a ≤ (box j).length)
    (pool : List Nat)
    (heavy : Heavy k τ (fun x => x ∈ pool ∧ Ready k π out w d pieces rank dir x)
      (fun x j => bin (rank x j)) box) :
    ∃ bs : List (List Nat), bs.Nodup ∧ bs.length = τ ^ a ∧
      ∀ ys ∈ bs, ys.length = a ∧ ys.Nodup ∧
        ys ⊆ pool ∧ (∀ x ∈ ys, Ready k π out w d pieces rank dir x) ∧
        Packet k out w src ys (join p.slots k).length := by
  obtain ⟨r,_,_,inventory,plan⟩ := p.columns_packets (List.range a)
  have presc (j : Nat) (hj : j < k) : (reading r dir j).Perm (List.range a) := by
    have cp := column_perm inventory j hj
    unfold reading
    split
    · exact cp
    · exact (List.reverse_perm _).trans cp
  obtain ⟨ord,bs,perm,nb,lb,g⟩ := select hk ha box (reading r dir) _ _ wide heavy presc
  refine ⟨bs,nb,lb,?_⟩
  intro ys my
  obtain ⟨f,rfl,nd,ok,inc⟩ := g ys my
  have eligible (x) (hx : x ∈ (List.range a).map f) :
      x ∈ pool ∧ Ready k π out w d pieces rank dir x := by
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx
    exact ok i (List.mem_range.mp m)
  refine ⟨by simp,nd,fun x m => (eligible x m).1,fun x m => (eligible x m).2,?_⟩
  let data i := d (f i)
  have compat : Compatible k π (List.range a) data out (w ∘ f) := by
    intro i hi
    have h := (ok i (List.mem_range.mp hi)).2
    exact ⟨h.1,h.2.1⟩
  obtain ⟨keys,words⟩ := repack hk inventory perm dir data
  obtain ⟨vs,permute,len,bandcount,batch⟩ := plan data out (w ∘ f) compat
  refine ⟨_,vs,?_,keys.trans permute,len,by simp [bandcount],?_⟩
  · rw [words]
    apply project src pieces seen _ (fun c => rank (f c.1) c.2)
    · exact List.pairwise_map.mpr ((List.pairwise_map.mp inc).imp (fun h => ordered _ _ h))
    · intro c mc
      obtain ⟨j,hj,m⟩ := List.mem_flatMap.mp mc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
      have jlt := List.mem_range.mp (perm.mem_iff.mp hj)
      have ilt := List.mem_range.mp ((presc j jlt).mem_iff.mp hi)
      exact (ok i ilt).2.2.2 j jlt
  · rw [List.map_map]
    exact batch

/-- A full box of heavy records in one orientation yields τ^a distinct
ordered batches. Each gives a Program on bands actually visible in src.
The preparation budget depends on the port pattern alone. -/
theorem programs {k a τ : Nat} {π : Word} (p : Pattern k π) (hk : 0 < k) (ha : 0 < a)
    (out : Int → Int) (w : Nat → Word) (d : Data)
    (pieces : List Word) (src : Word) (seen : Visible pieces src)
    (rank : Nat → Nat → Nat) (dir : Nat → Bool) (bin : Nat → Nat)
    (ordered : ∀ i j, bin i < bin j → i < j)
    (box : Bins) (wide : ∀ j < k, (box j).Pairwise (· < ·) ∧ k*a ≤ (box j).length)
    (pool : List Nat)
    (heavy : Heavy k τ (fun x => x ∈ pool ∧ Ready k π out w d pieces rank dir x)
      (fun x j => bin (rank x j)) box) :
    ∃ bs : List (List Nat), bs.Nodup ∧ bs.length = τ ^ a ∧
      ∀ ys ∈ bs, ys.length = a ∧ ys.Nodup ∧
        ys ⊆ pool ∧ (∀ x ∈ ys, Ready k π out w d pieces rank dir x) ∧
        ∃ us, Visible us src ∧
          Program us (ys.map w).flatten.length (join p.slots k).length
            ((ys.map w).flatMap (openings out)) ((ys.map w).flatMap (internal out)) := by
  obtain ⟨bs,nb,lb,g⟩ := packet_batches p hk ha out w d pieces src seen rank dir bin ordered
    box wide pool heavy
  refine ⟨bs,nb,lb,?_⟩
  intro ys my
  obtain ⟨l,n,h,ok,prep⟩ := g ys my
  exact ⟨l,n,h,ok,prep.program⟩

/-! ## A finite density bound for full boxes

We use a greedy common-neighbor argument. In a bipartite graph of
density at least 1/D, keep right vertices of degree at least |X|/(2D).
Pick d distinct left vertices in succession, each time retaining at
least 1/(4D) of the surviving right vertices. This gives a polynomial
threshold with a more generous exponent than the sampling argument.
-/

private def mass {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem average {α : Type} (xs : List α) (f : α → Nat)
    (b c : Nat) (ne : 0 < xs.length) (h : xs.length*b ≤ c*mass xs f) :
    ∃ x ∈ xs, b ≤ c*f x := by
  apply Classical.byContradiction
  intro fail
  have strict (ys : List α) (hy : ys ⊆ xs) :
      c * mass ys f + ys.length ≤ ys.length*b := by
    induction ys with
    | nil => simp [mass]
    | cons x ys ih =>
      have lt : c*f x < b := Nat.lt_of_not_ge (fun e => fail ⟨x,hy (.head _),e⟩)
      specialize ih (fun _ m => hy (.tail _ m))
      simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,
        Nat.succ_mul] at ih ⊢
      omega
  specialize strict xs (List.Subset.refl _)
  omega

private theorem swap_mass {α β : Type} (xs : List β) (ys : List α) (hit : β → α → Bool) :
    mass xs (fun x => (ys.filter (hit x)).length) =
      mass ys (fun y => (xs.filter (fun x => hit x y)).length) := by
  induction xs with
  | nil => induction ys <;> simp [mass] at * <;> omega
  | cons x xs ih =>
    change (ys.filter (hit x)).length + mass xs (fun z => (ys.filter (hit z)).length) = _
    rw [ih]
    clear ih
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [mass,List.map_cons,List.sum_cons,List.filter_cons] at ih ⊢
      cases hit x y <;> simp_all <;> omega

private theorem popular {α : Type} (xs : List Nat) (ys : List α)
    (hit : Nat → α → Bool) (D : Nat) (xn : 0 < xs.length)
    (many : xs.length*ys.length ≤ D*mass xs (fun x => (ys.filter (hit x)).length)) :
    ∃ zs : List α, zs.Sublist ys ∧ ys.length ≤ (2*D)*zs.length ∧
      ∀ y ∈ zs, xs.length ≤ (2*D)*(xs.filter (fun x => hit x y)).length := by
  let deg y := (xs.filter (fun x => hit x y)).length
  let good y := decide (xs.length ≤ (2*D)*deg y)
  have bound (ls : List α) : (2*D)*mass ls deg ≤
      xs.length*ls.length + xs.length*((2*D)*(ls.filter good).length) := by
    induction ls with
    | nil => simp [mass]
    | cons y ls ih =>
      change 2*D*(deg y+mass ls deg) ≤ _
      rw [List.filter_cons,List.length_cons,Nat.mul_add,Nat.mul_succ]
      by_cases h : good y
      · rw [if_pos h,List.length_cons,Nat.mul_succ (2*D),Nat.mul_add xs.length]
        have e := Nat.mul_le_mul_left (2*D) (show deg y ≤ xs.length from List.length_filter_le ..)
        rw [Nat.mul_comm (2*D) xs.length] at e
        omega
      · rw [if_neg h]
        simp only [good,decide_eq_true_eq] at h
        omega
  refine ⟨ys.filter good,List.filter_sublist,?_,?_⟩
  · rw [swap_mass] at many
    apply Nat.le_of_mul_le_mul_left _ xn
    specialize bound ys
    rw [Nat.mul_assoc] at bound
    change xs.length * ys.length ≤ D * mass ys deg at many
    omega
  · intro y hy
    exact of_decide_eq_true (List.mem_filter.mp hy).2

private theorem common {α : Type} (xs : List Nat) (ys : List α)
    (hit : Nat → α → Bool) (d c : Nat) (nd : xs.Nodup) (enough : d ≤ xs.length)
    (rich : ∀ y ∈ ys, xs.length + c*d ≤ c*(xs.filter (fun x => hit x y)).length) :
    ∃ us : List Nat, us.Nodup ∧ us.length = d ∧ us ⊆ xs ∧
      ys.length ≤ c^d * (ys.filter (fun y => us.all (fun x => hit x y))).length := by
  induction d generalizing xs ys with
  | zero => exact ⟨[],by simp, rfl, by simp, by rw [List.filter_eq_self.mpr (by simp)]; simp⟩
  | succ d ih =>
    have avg : xs.length * ys.length ≤ c * mass xs (fun x => (ys.filter (hit x)).length) := by
      rw [swap_mass]
      clear ih
      induction ys with
      | nil => simp [mass]
      | cons y ys ih =>
        have e := rich y (.head _)
        specialize ih (fun _ m => rich _ (.tail _ m))
        simp only [mass,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,
          Nat.mul_succ] at e ih ⊢
        omega
    obtain ⟨x,mx,e⟩ := average xs _ _ _ (by omega) avg
    obtain ⟨u,v,ex⟩ := List.mem_iff_append.mp mx
    let rest := u ++ v
    have pr : (x::rest).Perm xs := by rw [ex]; exact List.perm_middle.symm
    have nr := List.nodup_cons.mp (pr.symm.nodup nd)
    have size : rest.length+1 = xs.length := pr.length_eq
    have later (y) (my : y ∈ ys.filter (hit x)) :
        rest.length + c*d ≤ c*(rest.filter (fun z => hit z y)).length := by
      obtain ⟨m,h⟩ := List.mem_filter.mp my
      have deg := rich y m
      have count := (pr.filter (fun z => hit z y)).length_eq
      rw [List.filter_cons,if_pos h,List.length_cons] at count
      rw [← count,Nat.mul_succ,Nat.mul_succ] at deg
      omega
    obtain ⟨us,nu,lu,sub,many⟩ := ih rest (ys.filter (hit x)) nr.2 (by omega) later
    refine ⟨x::us,List.nodup_cons.mpr ⟨fun h => nr.1 (sub h),nu⟩,by simp [lu],?_,?_⟩
    · intro i mi
      rcases List.mem_cons.mp mi with rfl|m
      · exact mx
      · exact pr.mem_iff.mp (.tail _ (sub m))
    · have h := Nat.le_trans e (Nat.mul_le_mul_left c many)
      rw [List.filter_filter] at h
      simpa only [List.all_cons,Bool.and_comm,Nat.pow_succ',Nat.mul_assoc] using h

abbrev Tuple := Nat → Nat
def extend (t : Tuple) (k x : Nat) : Tuple := fun i => if i = k then x else t i

/-- All κ^k tuples, with a zero tail beyond the active coordinates. -/
def grid (κ : Nat) : Nat → List Tuple
  | 0 => [fun _ => 0]
  | k+1 => (List.range κ).flatMap (fun x => (grid κ k).map (fun t => extend t k x))

theorem grid_size (κ k : Nat) : (grid κ k).length = κ^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h (xs : List Nat) : (xs.flatMap (fun x =>
        (grid κ k).map (fun t => extend t k x))).length = xs.length * κ^k := by
      induction xs with
      | nil => simp
      | cons x xs h =>
        rw [List.flatMap_cons,List.length_append,List.length_map,ih,h,
          List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [grid,h,List.length_range,Nat.pow_succ']

/-- The box threshold as an integer recursion. One step costs a factor
2D (4D)^d in reciprocal density. -/
def threshold (d : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, D => max (4*D*d) (threshold d k (2*D * (4*D)^d))

private theorem narrow {κ k d D : Nat} (meet : Tuple → Bool)
    (pos : 0 < D) (kn : 0 < κ) (large : 4*D*d ≤ κ)
    (many : κ^(k+1) ≤ D*((grid κ (k+1)).filter meet).length) :
    ∃ us : List Nat, us.Nodup ∧ us.length = d ∧ us ⊆ List.range κ ∧
      κ^k ≤ (2*D * (4*D)^d) *
        ((grid κ k).filter (fun t => us.all (fun x => meet (extend t k x)))).length := by
  let hit (x : Nat) (t : Tuple) := meet (extend t k x)
  have size := grid_size κ k
  have total : (List.range κ).length*(grid κ k).length ≤
      D*mass (List.range κ) (fun x => ((grid κ k).filter (hit x)).length) := by
    rw [grid,List.filter_flatMap,List.length_flatMap] at many
    rw [List.length_range,size,← Nat.pow_succ']
    simpa only [List.filter_map,List.length_map] using many
  obtain ⟨ys,sub,ny,highDegree⟩ :=
    popular _ _ hit D (by rw [List.length_range]; exact kn) total
  have big : d ≤ (List.range κ).length := by
    rw [List.length_range]
    exact Nat.le_trans (Nat.le_mul_of_pos_left d (by omega)) large
  have rich (y) (my : y ∈ ys) : (List.range κ).length + (4*D)*d ≤
      (4*D)*((List.range κ).filter (fun x => hit x y)).length := by
    have e := highDegree y my
    rw [List.length_range,Nat.mul_assoc] at e
    rw [List.length_range,Nat.mul_assoc (4) D (_ : List Nat).length]
    omega
  obtain ⟨us,nd,len,inside,bound⟩ := common _ _ hit d _ List.nodup_range big rich
  refine ⟨us,nd,len,inside,?_⟩
  have more := (sub.filter (fun y => us.all (fun x => hit x y))).length_le
  rw [← size,Nat.mul_assoc]
  exact Nat.le_trans ny (Nat.mul_le_mul_left _ (Nat.le_trans bound (Nat.mul_le_mul_left _ more)))

/-- A tuple set is represented by its membership predicate on the
first k coordinates. Values in an unused tail carry no information. -/
def Local (k : Nat) (meet : Tuple → Bool) : Prop :=
  ∀ s t : Tuple, (∀ i < k, s i = t i) → meet s = meet t

theorem full_box {κ k d D : Nat} (meet : Tuple → Bool)
    (locality : Local k meet) (pos : 0 < D) (kn : 0 < κ)
    (large : threshold d k D ≤ κ)
    (many : κ^k ≤ D*((grid κ k).filter meet).length) :
    ∃ box : Bins,
      (∀ j < k, (box j).Pairwise (· < ·) ∧ (box j).length = d ∧ box j ⊆ List.range κ) ∧
      ∀ t : Tuple, (∀ j < k, t j ∈ box j) → meet t = true := by
  induction k generalizing D meet with
  | zero =>
    refine ⟨fun _ => [],by simp,?_⟩
    intro t _
    rw [locality t (fun _ => 0) (by simp)]
    cases h : meet (fun _ => 0) with
    | false => simp [grid,h] at many
    | true => rfl
  | succ k ih =>
    rw [threshold,Nat.max_le] at large
    obtain ⟨us,nd,len,inside,bound⟩ := narrow meet pos kn large.1 many
    let smaller t := us.all (fun x => meet (extend t k x))
    have stable : Local k smaller := by
      intro s t same
      have e : (fun x => meet (extend s k x)) = (fun x => meet (extend t k x)) := by
        funext x
        apply locality
        intro i hi
        unfold extend
        split
        · rfl
        · exact same i (by omega)
      unfold smaller
      rw [e]
    have p : 0 < 2*D * (4*D)^d := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    obtain ⟨box,ready,accept⟩ := ih smaller stable p large.2 bound
    let le := fun a b : Nat => decide (a ≤ b)
    have sorted := List.pairwise_mergeSort (le := le)
      (by intro a b c; simp [le]; omega) (by intro a b; simp [le]; omega) us
    have perm := List.mergeSort_perm us le
    have strict : (us.mergeSort le).Pairwise (· < ·) := by
      refine sorted.imp₂ ?_ (perm.symm.nodup nd)
      intro a b e ne
      simp only [le,decide_eq_true_eq] at e
      omega
    let out j := if j=k then us.mergeSort le else box j
    refine ⟨out,?_,?_⟩
    · intro j hj
      by_cases eq : j=k
      · rw [show out j = us.mergeSort le from if_pos eq]
        exact ⟨strict,perm.length_eq.trans len,fun _ m => inside (perm.mem_iff.mp m)⟩
      · rw [show out j = box j from if_neg eq]
        exact ready j (by omega)
    · intro t h
      have use (j) (hj : j < k) : t j ∈ box j := by
        simpa [out,show j ≠ k by omega] using h j (by omega)
      have a : t k ∈ us := perm.mem_iff.mp (by simpa [out] using h k (by omega))
      have e := List.all_eq_true.mp (accept t use) _ a
      have idt : extend t k (t k) = t := by
        funext i
        unfold extend
        split
        · congr; omega
        · rfl
      exact (congrArg meet idt).symm.trans e

/-- For fixed dimension and width the threshold grows at most
polynomially in the reciprocal density D. -/
theorem threshold_bound (d k D : Nat) (p : 0 < D) :
    threshold d k D ≤ (4*D*(d+1))^((d+2)^k) := by
  induction k generalizing D with
  | zero =>
    simp [threshold,Nat.mul_succ]
    omega
  | succ k ih =>
    let B := 4*D*(d+1)
    have pos : 0 < B := Nat.mul_pos (by omega) (by omega)
    have lo : 4*D ≤ B := Nat.le_mul_of_pos_right _ (by omega)
    rw [threshold,Nat.max_le]
    constructor
    · have h := Nat.pow_le_pow_right (n := B) pos
        (show 1 ≤ (d+2)^(k+1) from Nat.pow_pos (by omega))
      rw [Nat.pow_one] at h
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ d)) h
    · apply Nat.le_trans (ih _ (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))))
      rw [Nat.pow_succ',Nat.pow_mul]
      apply Nat.pow_le_pow_left
      calc
        4*(2*D*(4*D)^d)*(d+1) = (4*D)^d * 2 * B := by
          unfold B
          ac_rfl
        _ ≤ B^d * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.pow_le_pow_left lo _) (by omega))
        _ = B^(d+2) := by rw [Nat.pow_succ,Nat.pow_succ]

/-- Row IDs having a specified tuple of bin numbers. -/
def bucket (k : Nat) (rows : List Nat) (record : Nat → Nat → Nat) (t : Tuple) :=
  rows.filter (fun r => (List.range k).all (fun j => record r j == t j))

def hot (k τ : Nat) (rows : List Nat) (record : Nat → Nat → Nat) (t : Tuple) : Bool :=
  decide (τ ≤ (bucket k rows record t).length)

private theorem local_hot (k τ : Nat) (rows : List Nat) (record : Nat → Nat → Nat) :
    Local k (hot k τ rows record) := by
  intro s t same
  have eq : bucket k rows record s = bucket k rows record t := by
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq]
    constructor <;> intro hx j hj
    · rw [← same _ hj]
      exact hx j hj
    · rw [same _ hj]
      exact hx j hj
  unfold hot
  rw [eq]

/-- The box hypothesis follows from a lower bound on the number of
distinct heavy records of a single orientation. -/
theorem density {κ k d D τ : Nat} {eligible : Nat → Prop} {record : Nat → Nat → Nat}
    (rows : List Nat) (nd : rows.Nodup) (ok : ∀ r ∈ rows, eligible r)
    (pos : 0 < D) (kn : 0 < κ) (large : threshold d k D ≤ κ)
    (many : κ^k ≤ D*((grid κ k).filter (hot k τ rows record)).length) :
    ∃ box : Bins, (∀ j < k, (box j).Pairwise (· < ·) ∧ d ≤ (box j).length) ∧
      Heavy k τ eligible record box := by
  obtain ⟨box,wide,full⟩ := full_box _ (local_hot k τ rows record) pos kn large many
  refine ⟨box,fun j h => ⟨(wide j h).1,Nat.le_of_eq (wide j h).2.1.symm⟩,?_⟩
  intro t ht
  refine ⟨bucket k rows record t,nd.filter _,of_decide_eq_true (full t ht),?_⟩
  intro r mr
  obtain ⟨mem,hit⟩ := List.mem_filter.mp mr
  exact ⟨ok r mem,fun j hj => eq_of_beq (List.all_eq_true.mp hit j (List.mem_range.mpr hj))⟩

/-- Representatives of all tuples whose coordinates are in range. -/
theorem grid_rep {κ k : Nat} (t : Tuple) (ok : ∀ i < k, t i < κ) :
    ∃ u ∈ grid κ k, ∀ i < k, u i = t i := by
  induction k with
  | zero => exact ⟨_,.head _,by simp⟩
  | succ k ih =>
    obtain ⟨u,m,h⟩ := ih (fun i hi => ok i (by omega))
    refine ⟨extend u k (t k),List.mem_flatMap.mpr ⟨t k,
      List.mem_range.mpr (ok k (by omega)),List.mem_map_of_mem m⟩,?_⟩
    intro i hi
    unfold extend
    split
    · congr; omega
    · exact h i (by omega)

private theorem cover {α β : Type} (xs : List α) (labels : List β)
    (test : β → α → Bool) (all : ∀ x ∈ xs, ∃ l ∈ labels, test l x = true) :
    xs.length ≤ mass labels (fun l => (xs.filter (test l)).length) := by
  rw [swap_mass]
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have one : 0 < (labels.filter (fun l => test l x)).length :=
      List.length_filter_pos_iff.mpr (all _ (.head _))
    specialize ih (fun _ m => all _ (.tail _ m))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

private theorem mono_mass {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : mass xs f ≤ mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (.head _)) (ih (fun _ m => h _ (.tail _ m)))

private theorem cap_mass {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, f x ≤ c) : mass xs f ≤ xs.length*c := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (h x (.head _)) (ih (fun _ m => h _ (.tail _ m)))

abbrev Direction := Nat → Bool

def directions (k : Nat) : List Direction := (grid 2 k).map (fun t j => t j == 1)

theorem direction_count (k : Nat) : (directions k).length = 2^k := by
  rw [directions,List.length_map,grid_size]

def agrees (k : Nat) (face : Nat → Direction) (dir : Direction) (x : Nat) :=
  (List.range k).all (fun j => face x j == dir j)

private theorem has_dir (k : Nat) (face : Nat → Direction) (x : Nat) :
    ∃ dir ∈ directions k, agrees k face dir x = true := by
  let code := fun j => if face x j then 1 else 0
  obtain ⟨t,m,h⟩ := grid_rep (κ := 2) (k := k) code (by intro i _; unfold code; split <;> omega)
  refine ⟨fun j => t j == 1,List.mem_map_of_mem m,List.all_eq_true.mpr ?_⟩
  intro j hj
  dsimp only
  rw [h _ (List.mem_range.mp hj)]
  cases e : face x j <;> simp [code,e]

theorem hot_direction {k τ : Nat} (rows : List Nat) (record : Nat → Tuple)
    (face : Nat → Direction) (t : Tuple) (h : hot k (2^k*τ) rows record t = true) :
    ∃ dir ∈ directions k, hot k τ (rows.filter (agrees k face dir)) record t = true := by
  have n : 2^k*τ ≤ (bucket k rows record t).length := of_decide_eq_true h
  have enough := Nat.le_trans n (cover _ _ _ (fun x _ => has_dir k face x))
  rw [← direction_count] at enough
  obtain ⟨dir,md,hd⟩ := average (directions k) (fun l => ((bucket k rows record t).filter (agrees k face l)).length) τ 1
    (by rw [direction_count]; exact Nat.pow_pos (by decide)) (by rw [Nat.one_mul]; exact enough)
  rw [Nat.one_mul] at hd
  refine ⟨dir,md,decide_eq_true ?_⟩
  simpa only [bucket,List.filter_filter,Bool.and_comm] using hd

/-- Forgetting the signs while counting heavy tuples costs a factor
2^k in the threshold for each bucket and in reciprocal density. -/
theorem signed_density {κ k τ D : Nat} (rows : List Nat) (record : Nat → Tuple)
    (face : Nat → Direction)
    (many : κ^k ≤ D*((grid κ k).filter (hot k (2^k*τ) rows record)).length) :
    ∃ dir ∈ directions k, κ^k ≤ (2^k*D) *
      ((grid κ k).filter (hot k τ (rows.filter (agrees k face dir)) record)).length := by
  let xs := (grid κ k).filter (hot k (2^k*τ) rows record)
  let hit dir := hot k τ (rows.filter (agrees k face dir)) record
  have count := cover xs (directions k) hit
    (fun t m => hot_direction rows record face t (List.mem_filter.mp m).2)
  have increase (dir) (_ : dir ∈ directions k) :
      (xs.filter (hit dir)).length ≤ ((grid κ k).filter (hit dir)).length :=
    (List.filter_sublist.filter (hit dir)).length_le
  have cap := Nat.le_trans count (mono_mass (directions k) _ _ increase)
  have upper := Nat.le_trans many (Nat.mul_le_mul_left D cap)
  let f dir := ((grid κ k).filter (hit dir)).length
  have avg : (directions k).length*κ^k ≤ (2^k*D) * mass (directions k) f := by
    rw [direction_count,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ upper
  exact average (directions k) f _ _ (by rw [direction_count]; exact Nat.pow_pos (by decide)) avg

/-- Count heavy bin tuples without regard to orientation. -/
def support (κ k τ : Nat) (rows : List Nat) (record : Nat → Tuple) :=
  (grid κ k).filter (hot k (2^k*τ) rows record)

/-- Almost all rows hit the heavy support. The exceptions cost at most
(2κ)^k τ rows. This step does not use a density hypothesis. -/
theorem light_bound {κ k τ : Nat} (rows : List Nat) (record : Nat → Tuple)
    (inside : ∀ x ∈ rows, ∀ j < k, record x j < κ) :
    ∃ covered : List Nat, covered.Sublist rows ∧
      rows.length ≤ covered.length + (2*κ)^k*τ ∧
      ∀ x ∈ covered, ∃ t ∈ support κ k τ rows record, ∀ j < k, record x j = t j := by
  let keep x := hot k (2^k*τ) rows record (record x)
  let rest := rows.filter (fun x => !keep x)
  let test (t : Tuple) (x : Nat) := (List.range k).all (fun j => record x j == t j)
  have counts (t : Tuple) (_ : t ∈ grid κ k) :
      (rest.filter (test t)).length ≤ 2^k*τ := by
    by_cases nonempty : 0 < (rest.filter (test t)).length
    · obtain ⟨x,m,h⟩ := List.length_filter_pos_iff.mp nonempty
      have same (j) (hj : j < k) : record x j = t j :=
        eq_of_beq (List.all_eq_true.mp h j (List.mem_range.mpr hj))
      have cold : ¬hot k (2^k*τ) rows record t = true := by
        rw [← local_hot k (2^k*τ) rows record _ _ same]
        have hx := (List.mem_filter.mp m).2
        simpa [keep] using hx
      have small : (bucket k rows record t).length ≤ 2^k*τ :=
        Nat.le_of_lt (Nat.lt_of_not_ge (fun e => cold (decide_eq_true e)))
      exact Nat.le_trans ((show rest.Sublist rows from List.filter_sublist).filter
        (test t)).length_le small
    · omega
  have every (x) (mx : x ∈ rows) : ∃ t ∈ grid κ k, test t x = true := by
    obtain ⟨t,m,h⟩ := grid_rep (record x) (inside x mx)
    exact ⟨t,m,List.all_eq_true.mpr (fun j hj => beq_iff_eq.mpr (h j (List.mem_range.mp hj)).symm)⟩
  refine ⟨rows.filter keep,List.filter_sublist,?_,?_⟩
  · have c := cover rest (grid κ k) test (fun x mx => every x (List.mem_filter.mp mx).1)
    have h := Nat.le_trans c (cap_mass _ _ _ counts)
    rw [grid_size,← Nat.mul_assoc,Nat.mul_comm (κ^k)] at h
    have e : (rows.filter keep).length + rest.length = rows.length := by
      simpa only [List.length_append] using (List.filter_append_perm keep rows).length_eq
    rw [Nat.mul_pow]
    omega
  · intro x mx
    obtain ⟨m,h⟩ := List.mem_filter.mp mx
    obtain ⟨t,mt,ht⟩ := every x m
    have e (j) (hj : j < k) : record x j = t j :=
      eq_of_beq (List.all_eq_true.mp ht j (List.mem_range.mpr hj))
    exact ⟨t,List.mem_filter.mpr ⟨mt,(local_hot k (2^k*τ) rows record _ _ e).symm.trans h⟩,e⟩

/-- The density argument produces reversible packet preparations while
allowing different orientations at each band of every eligible row. -/
theorem dense_packets {κ D k a τ : Nat} {π : Word}
    (p : Pattern k π) (hk : 0 < k) (ha : 0 < a)
    (out : Int → Int) (w : Nat → Word) (d : Data)
    (pieces : List Word) (src : Word) (seen : Visible pieces src)
    (rank : Nat → Nat → Nat) (face : Nat → Direction) (bin : Nat → Nat)
    (ordered : ∀ i j, bin i < bin j → i < j)
    (rows : List Nat) (nd : rows.Nodup)
    (ready : ∀ x ∈ rows, Ready k π out w d pieces rank (face x) x)
    (pos : 0 < D) (kn : 0 < κ) (large : threshold (k*a) k (2^k*D) ≤ κ)
    (many : κ^k ≤ D*(support κ k τ rows (fun x j => bin (rank x j))).length) :
    ∃ bs : List (List Nat), bs.Nodup ∧ bs.length = τ ^ a ∧
      ∀ ys ∈ bs, ys.length = a ∧ ys.Nodup ∧ ys ⊆ rows ∧
        Packet k out w src ys (join p.slots k).length := by
  let record x j := bin (rank x j)
  obtain ⟨dir,_,lots⟩ := signed_density (κ := κ) (k := k) (τ := τ) rows record face many
  have ok (x) (hx : x ∈ rows.filter (agrees k face dir)) :
      x ∈ rows ∧ Ready k π out w d pieces rank dir x := by
    obtain ⟨m,h⟩ := List.mem_filter.mp hx
    obtain ⟨live,run,actual⟩ := ready x m
    refine ⟨m,live,run,?_⟩
    intro j hj
    have e : face x j = dir j := eq_of_beq (List.all_eq_true.mp h j (List.mem_range.mpr hj))
    rw [← e]
    exact actual j hj
  have pd : 0 < 2^k*D := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  obtain ⟨box,wide,heavy⟩ := density _ (nd.filter _) ok pd kn large lots
  obtain ⟨bs,nb,lb,g⟩ := packet_batches p hk ha out w d pieces src seen rank dir bin ordered
    box wide rows heavy
  refine ⟨bs,nb,lb,?_⟩
  intro ys my
  obtain ⟨l,n,h,_,prog⟩ := g ys my
  exact ⟨l,n,h,prog⟩

/-- Density version of the batch theorem, allowing different input
orientations at every band of every eligible row. The count is of
ordered row lists and every row belongs to the supplied pool. -/
theorem dense_programs {κ D k a τ : Nat} {π : Word}
    (p : Pattern k π) (hk : 0 < k) (ha : 0 < a)
    (out : Int → Int) (w : Nat → Word) (d : Data)
    (pieces : List Word) (src : Word) (seen : Visible pieces src)
    (rank : Nat → Nat → Nat) (face : Nat → Direction) (bin : Nat → Nat)
    (ordered : ∀ i j, bin i < bin j → i < j)
    (rows : List Nat) (nd : rows.Nodup)
    (ready : ∀ x ∈ rows, Ready k π out w d pieces rank (face x) x)
    (pos : 0 < D) (kn : 0 < κ) (large : threshold (k*a) k (2^k*D) ≤ κ)
    (many : κ^k ≤ D*(support κ k τ rows (fun x j => bin (rank x j))).length) :
    ∃ bs : List (List Nat), bs.Nodup ∧ bs.length = τ ^ a ∧
      ∀ ys ∈ bs, ys.length = a ∧ ys.Nodup ∧ ys ⊆ rows ∧
        ∃ us, Visible us src ∧
          Program us (ys.map w).flatten.length (join p.slots k).length
            ((ys.map w).flatMap (openings out)) ((ys.map w).flatMap (internal out)) := by
  obtain ⟨bs,nb,lb,g⟩ := dense_packets p hk ha out w d pieces src seen rank face bin ordered
    rows nd ready pos kn large many
  refine ⟨bs,nb,lb,?_⟩
  intro ys my
  obtain ⟨l,n,h,prep⟩ := g ys my
  exact ⟨l,n,h,prep.program⟩

end BurntLimit.Boxes
