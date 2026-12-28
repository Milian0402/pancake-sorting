import rate.Register
import rate.Protected

/-!
The internal bond inventory and the item labels determine the unordered
pieces, including isolated items. Assigning the physical order and signs
of those pieces therefore suffices to register the result of a batch.
-/
namespace BurntLimit.Rate.Register
open Centers.Projection Batching Tally Ledger Incidences Splices Payment Runs Runs.Receipt Boxes

variable {ps qs : Chain} {a b x y : Int} {es : Edges} {u w : Word}

private theorem unique (nd : (labelsOf es).Nodup)
    (l : (a,x) ∈ es) (r : (a,y) ∈ es) : x = y := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨avoid,d⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp l with h|m <;> rcases List.mem_cons.mp r with k|n
    · exact (Prod.mk.inj (h.trans k.symm)).2
    · subst e; exact (avoid (List.mem_map.mpr ⟨_,n,rfl⟩)).elim
    · subst e; exact (avoid (List.mem_map.mpr ⟨_,m,rfl⟩)).elim
    · exact ih d m n

private def Follow (es : Edges) (u : Word) : Prop :=
  directed u ⊆ es ∧ -u.getLastD 0 ∉ labelsOf es

private theorem path_eq (nd : (labelsOf es).Nodup)
    (l : Follow es (a::u)) (r : Follow es (a::w)) : u = w := by
  induction u generalizing a w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w => exact (l.2 (List.mem_map_of_mem (r.1 (.head _)))).elim
  | cons b u ih =>
    cases w with
    | nil => exact (r.2 (List.mem_map_of_mem (l.1 (.head _)))).elim
    | cons c w =>
      have e : b = c := unique nd (l.1 (.head _)) (r.1 (.head _))
      subst c
      exact congrArg (List.cons b) (ih (a := b) (fun_follow l) (fun_follow r))
where
  fun_follow {a b : Int} {u : Word} (h : Follow es (a::b::u)) : Follow es (b::u) :=
    ⟨fun _ m => h.1 (.tail _ m),h.2⟩

private theorem follow (v : Valid ps.flatten) (m : u ∈ ps) (ne : u ≠ []) :
    Follow (ps.flatMap bonds) u ∧ Follow (ps.flatMap bonds) (flip u) := by
  have d := (List.nodup_append.mp ((boundary_perm ps).nodup (distinct_faces v))).2.2
  have last (w : Word) (hz : w ≠ []) (sub : outside w ⊆ outside u) :
      -w.getLastD 0 ∉ labelsOf (ps.flatMap bonds) := by
    intro hit
    have mem : -w.getLastD 0 ∈ outside w := by
      cases w with
      | nil => contradiction
      | cons => exact .tail _ (.head _)
    exact d _ hit _ (List.mem_flatMap.mpr ⟨_,m,sub mem⟩) rfl
  refine ⟨⟨fun _ l => List.mem_flatMap.mpr ⟨_,m,List.mem_append_left _ l⟩,
      last _ ne (fun _ x => x)⟩,fun _ l => List.mem_flatMap.mpr ⟨_,m,List.mem_append_right _ l⟩,
      last _ (by simp [flip,ne]) ?_⟩
  exact fun _ mx => outside_flip _ _ mx

private theorem starts (ne : w ≠ []) (m : a ∈ outside w) :
    ∃ ys : Word, a::ys = w ∨ a::ys = flip w := by
  cases w with
  | nil => contradiction
  | cons x w =>
    rcases List.mem_cons.mp m with rfl|e
    · exact ⟨_,.inl rfl⟩
    obtain rfl := List.mem_singleton.mp e
    have h : (flip (x::w)).head? = some (-(x::w).getLastD 0) := by
      simp only [flip,List.head?_map,List.head?_reverse,List.getLast?_eq_some_getLast ne]
      rfl
    obtain ⟨ys,e⟩ := List.head?_eq_some_iff.mp h
    exact ⟨ys,.inr e.symm⟩

private theorem pieces_in (p : Scan.Pieces ps) (q : Scan.Pieces qs)
    (labels : (ps.flatten.map Int.natAbs).Perm (qs.flatten.map Int.natAbs))
    (stock : (ps.flatMap bonds).Perm (qs.flatMap bonds)) : ps.map blockKey ⊆ qs.map blockKey := by
  have inv := (boundary_perm ps).symm.trans ((face_perm p.valid q.valid labels).trans
    (boundary_perm qs))
  have same : (labelsOf (ps.flatMap bonds)).Perm (labelsOf (qs.flatMap bonds)) :=
    stock.map _
  have ext : (boundary ps).Perm (boundary qs) :=
    (List.perm_append_left_iff _).mp (inv.trans (same.symm.append_right _))
  have nd := (List.nodup_append.mp ((boundary_perm qs).nodup (distinct_faces q.valid))).1
  intro u m
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,ws,rfl⟩ := List.exists_cons_of_ne_nil (p.nonempty _ mw)
  have out := ext.subset (List.mem_flatMap.mpr ⟨_,mw,show a ∈ outside (a::ws) from .head _⟩)
  obtain ⟨z,mz,hz⟩ := List.mem_flatMap.mp out
  obtain ⟨ys,eq⟩ := starts (q.nonempty _ mz) hz
  have l := (follow p.valid mw (p.nonempty _ mw)).1
  have left : Follow (qs.flatMap bonds) (a::ws) :=
    ⟨List.Subset.trans l.1 stock.subset,fun h => l.2 (same.mem_iff.mpr h)⟩
  have r := follow q.valid mz (q.nonempty _ mz)
  have right : Follow (qs.flatMap bonds) (a::ys) := by
    rcases eq with e|e
    · rw [e];exact r.1
    · rw [e];exact r.2
  obtain rfl := path_eq nd left right
  exact List.mem_map.mpr ⟨z,mz,(blockKey_eq.mpr eq).symm⟩

/-- A preserved piece stays whole, up to orientation. New bonds may use
only slots that were internal already, so neither of its free ends can
have been attached to another piece. -/
theorem intact (p : Scan.Pieces ps) (q : Scan.Pieces qs)
    (labels : (ps.flatten.map Int.natAbs).Perm (qs.flatten.map Int.natAbs))
    (inside : labelsOf (qs.flatMap bonds) ⊆ labelsOf (ps.flatMap bonds))
    (mw : w ∈ ps) (kept : bonds w ⊆ qs.flatMap bonds) :
    blockKey w ∈ qs.map blockKey := by
  have inv := (boundary_perm ps).symm.trans ((face_perm p.valid q.valid labels).trans
    (boundary_perm qs))
  have apart := (List.nodup_append.mp ((boundary_perm ps).nodup (distinct_faces p.valid))).2.2
  have ext : boundary ps ⊆ boundary qs := by
    intro x m
    exact (List.mem_append.mp (inv.subset (List.mem_append_right _ m))).resolve_left
      (fun hit => apart _ (inside hit) _ m rfl)
  have nd := (List.nodup_append.mp ((boundary_perm qs).nodup (distinct_faces q.valid))).1
  obtain ⟨a,ws,rfl⟩ := List.exists_cons_of_ne_nil (p.nonempty _ mw)
  have out := ext (List.mem_flatMap.mpr ⟨_,mw,show a ∈ outside (a::ws) from .head _⟩)
  obtain ⟨z,mz,hz⟩ := List.mem_flatMap.mp out
  obtain ⟨ys,eq⟩ := starts (q.nonempty _ mz) hz
  have l := (follow p.valid mw (p.nonempty _ mw)).1
  have left : Follow (qs.flatMap bonds) (a::ws) :=
    ⟨fun _ m => kept (List.mem_append_left _ m),fun h => l.2 (inside h)⟩
  have r := follow q.valid mz (q.nonempty _ mz)
  have right : Follow (qs.flatMap bonds) (a::ys) := by
    rcases eq with e|e
    · rw [e];exact r.1
    · rw [e];exact r.2
  obtain rfl := path_eq nd left right
  exact List.mem_map.mpr ⟨z,mz,(blockKey_eq.mpr eq).symm⟩

theorem piece_keys (p : Scan.Pieces ps) : (ps.map blockKey).Nodup := by
  have nd := p.valid.1
  rw [List.map_flatten] at nd
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp (List.pairwise_flatten.mp nd).2)
  intro x y mx _ dis e
  obtain ⟨a,w,rfl⟩ := List.exists_cons_of_ne_nil (p.nonempty _ mx)
  apply dis _ (.head _) a.natAbs _ rfl
  rcases blockKey_eq.mp e.symm with rfl | rfl
  · exact .head _
  · exact List.mem_map.mpr ⟨-a,by simp [flip],by simp⟩

theorem same_pieces (p : Scan.Pieces ps) (q : Scan.Pieces qs)
    (labels : (ps.flatten.map Int.natAbs).Perm (qs.flatten.map Int.natAbs))
    (stock : (ps.flatMap bonds).Perm (qs.flatMap bonds)) :
    (ps.map blockKey).Perm (qs.map blockKey) := by
  apply List.perm_iff_count.mpr
  intro w
  have := List.nodup_iff_count.mp (piece_keys p) w
  have := List.nodup_iff_count.mp (piece_keys q) w
  have eq : w ∈ ps.map blockKey ↔ w ∈ qs.map blockKey :=
    ⟨fun m => pieces_in p q labels stock m,fun m => pieces_in q p labels.symm stock.symm m⟩
  rw [← List.count_pos_iff,← List.count_pos_iff] at eq
  omega

private theorem idx_ok {ws : Chain} (m : w ∈ ws) : ws[ws.idxOf w]? = some w := by
  induction ws with
  | nil => contradiction
  | cons b ws ih =>
    by_cases h : b = w
    · simp [h]
    · simp [List.idxOf_cons,show (b == w) = false by simpa using h,
        ih ((List.mem_cons.mp m).resolve_left (Ne.symm h))]

private theorem indices (ws : Chain) (nd : ws.Nodup) :
    ws.map ws.idxOf = List.range ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨avoid,d⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.length_cons,List.range_succ_eq_map,← ih d,List.map_map]
    congr 1
    · simp
    · apply List.map_inj_left.mpr
      intro a m
      have h : w ≠ a := fun e => avoid (e ▸ m)
      simp [List.idxOf_cons,show (w == a) = false by simpa using h]

/-- Every physical ordering, including arbitrary orientations, gives a
snapshot on the canonical list. Its rank map is the inverse permutation
used by Runs.arrange. -/
theorem signed_order (done : List Nat) (p : Scan.Pieces ps)
    (perm : (ps.map blockKey).Perm (qs.map blockKey)) :
    ∃ t : Snapshot, t.done = done ∧ t.neg.Sublist (List.range ps.length) ∧
      t.order.Perm (List.range ps.length) ∧ arrange ps t = qs := by
  let ranks := (ps.map blockKey).map (qs.map blockKey).idxOf
  let turned (i : Nat) := decide (ps[i]? ≠ qs[Boxes.get ranks i]?)
  let t : Snapshot := ⟨done,(List.range ps.length).filter turned,ranks⟩
  have n : ps.length = qs.length := by simpa using perm.length_eq
  have order : t.order.Perm (List.range ps.length) := by
    have e := indices _ (perm.nodup (piece_keys p))
    rw [List.length_map,← n] at e
    exact (perm.map _).trans (List.Perm.of_eq e)
  refine ⟨t,rfl,List.filter_sublist,order,?_⟩
  have len : (arrange ps t).length = qs.length := by simp [arrange,n]
  apply List.ext_getElem len
  intro j _ hj
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (order.mem_iff.mpr
    (List.mem_range.mpr (show j < ps.length by omega)))
  have lt : i < ps.length := by rw [order.length_eq,List.length_range] at hi;exact hi
  have rank : Boxes.get t.order i = j := by simp [Boxes.get,List.getElem?_eq_getElem hi,eq]
  have atj : (qs.map blockKey).idxOf (blockKey ps[i]) = j := by
    simpa [t,ranks] using eq
  have matchKey := idx_ok (perm.subset (List.mem_map_of_mem (List.getElem_mem lt)))
  rw [atj,List.getElem?_map,List.getElem?_eq_getElem hj] at matchKey
  have keyeq : blockKey qs[j] = blockKey ps[i] := Option.some.inj matchKey
  have entry := arrange_at order i lt
  rw [rank,List.getElem?_eq_getElem (by omega : j < (arrange ps t).length)] at entry
  rw [Option.some.inj entry]
  have neg : i ∈ t.neg ↔ ps[i] ≠ qs[j] := by
    change Boxes.get ranks i = j at rank
    simp [t,turned,lt,rank,hj]
  split
  · rename_i m
    exact ((blockKey_eq.mp keyeq).resolve_left (Ne.symm (neg.mp m))).symm
  · rename_i m
    exact Classical.byContradiction (fun h => m (neg.mpr h))

private theorem words_eq (p : Scan.Pieces ps) {xs ys : Chain}
    (l : xs.map blockKey ⊆ ps.map blockKey) (r : ys.map blockKey ⊆ ps.map blockKey)
    (e : xs.flatten = ys.flatten) : xs = ys := by
  have nd := (List.nodup_append.mp ((boundary_perm ps).nodup (distinct_faces p.valid))).1
  have start (w : Word) (m : blockKey w ∈ ps.map blockKey) :
      ∃ a u, w = a::u ∧ Follow (ps.flatMap bonds) (a::u) := by
    obtain ⟨z,mz,h⟩ := List.mem_map.mp m
    have ne := p.nonempty _ mz
    have both := follow p.valid mz ne
    rcases blockKey_eq.mp h.symm with rfl|rfl
    · obtain ⟨a,u,rfl⟩ := List.exists_cons_of_ne_nil ne
      exact ⟨a,u,rfl,both.1⟩
    · obtain ⟨a,u,t⟩ := List.exists_cons_of_ne_nil (show flip z ≠ [] by simp [flip,ne])
      exact ⟨a,u,t,t ▸ both.2⟩
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨_,_,rfl,_⟩ := start _ (r (.head _))
      contradiction
  | cons x xs ih =>
    obtain ⟨a,u,rfl,one⟩ := start _ (l (.head _))
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨b,w,rfl,two⟩ := start _ (r (.head _))
      obtain rfl : a = b := (List.cons.inj e).1
      obtain rfl := path_eq nd one two
      exact congrArg (List.cons _) (ih (fun _ m => l (.tail _ m))
        (fun _ m => r (.tail _ m)) (List.append_cancel_left e))

theorem equivalent {s : Snapshot} (ps : Chain) (p : s.order.Perm (List.range ps.length)) :
    (ps.map blockKey).Perm ((arrange ps s).map blockKey) := by
  let getKey := fun i : Nat => blockKey (ps[i]?.getD [])
  have eq : (List.range ps.length).map getKey = ps.map blockKey := by
    apply List.ext_getElem (by simp)
    intro i _ h
    have lt : i < ps.length := by simpa using h
    simp [getKey,List.getElem?_eq_getElem lt]
  rw [← Scan.render,← eq]
  apply List.Perm.trans ((Scan.signed_perm p).symm.map getKey)
  apply List.Perm.of_eq
  rw [List.map_map,List.map_map]
  apply List.map_inj_left.mpr
  intro x _
  simp [getKey,Scan.piece,Scan.display]
  split <;> simp [blockKey_flip]

theorem unique_order (p : Scan.Pieces ps) {s t : Snapshot} (done : s.done = t.done)
    (u : s.neg.Sublist (List.range ps.length)) (v : t.neg.Sublist (List.range ps.length))
    (l : s.order.Perm (List.range ps.length)) (r : t.order.Perm (List.range ps.length))
    (e : (arrange ps s).flatten = (arrange ps t).flatten) : s = t := by
  have act := words_eq p (equivalent _ l).symm.subset (equivalent _ r).symm.subset e
  rw [← Scan.render,← Scan.render] at act
  apply Scan.injective done u v l r
  apply List.ext_getElem (by simp [Scan.signed])
  intro i hi hj
  let a := (Scan.signed ps.length s)[i]
  let b := (Scan.signed ps.length t)[i]
  have lt : a.1 < ps.length := List.mem_range.mp ((Scan.signed_perm l).subset
    (List.mem_map_of_mem (List.getElem_mem hi)))
  have rt : b.1 < ps.length := List.mem_range.mp ((Scan.signed_perm r).subset
    (List.mem_map_of_mem (List.getElem_mem hj)))
  have eq : Scan.piece ps a = Scan.piece ps b := by
    have e' := congrArg (fun ws => ws[i]?) act
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at e'
    exact Option.some.inj e'
  change a = b
  simp only [Scan.piece,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem rt,Option.getD_some] at eq
  have norm (w : Word) (d : Bool) : blockKey (Scan.display w d) = blockKey w := by
    cases d <;> simp [Scan.display,blockKey_flip]
  have same := congrArg blockKey eq
  rw [norm,norm] at same
  have idx : a.1 = b.1 := by
    have lookup (j : Nat) (m : j < ps.length) : (ps.map blockKey).idxOf (blockKey ps[j]) = j := by
      have atj := congrArg (fun ws => ws[j]?) (indices _ (piece_keys p))
      exact Option.some.inj (by simpa [m] using atj)
    exact (lookup _ lt).symm.trans ((congrArg (ps.map blockKey).idxOf same).trans (lookup _ rt))
  apply Prod.ext idx
  have ne : ps[b.1] ≠ flip ps[b.1] := by
    have one := (List.pairwise_flatMap.mp p.nodup).1 _ (List.getElem_mem rt)
    intro e'
    have h := congrArg (fun z : Word => z.headD 0) e'
    dsimp only at h
    rw [Scan.first_turn] at h
    exact (List.nodup_cons.mp one).1 (List.mem_singleton.mpr h)
  simp only [idx] at eq
  cases h : a.2 <;> cases k : b.2
  · rfl
  · exact (ne (by simpa [h,k,Scan.display] using eq)).elim
  · exact (ne (by simpa [h,k,Scan.display] using eq.symm)).elim
  · rfl

end BurntLimit.Rate.Register
