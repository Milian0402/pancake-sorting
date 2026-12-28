import rate.SignedOrders

/-!
A subround state is a subset of row indices and a signed order on the
pieces for that subset. The new layer is computed before looking at
any actual execution. Its candidate states include the outcome of
every legal packet play on whole pieces.
-/
namespace BurntLimit.Rate.Register
open Centers.Projection Batching Tally Ledger Incidences Splices Payment Runs Runs.Receipt Boxes
open scoped Classical

structure Book where
  ids : List Nat
  once : ids.Nodup
  origin : Chain
  labels : List Nat
  fixed : Edges
  out : Int → Int
  row : Nat → Word
  width : Nat
  owner : Int → Nat
  cutID : Int → Int
  arity : Nat
  data : List Nat → Tiles.Data
  later : Nat
  cuts : Edges
  made : Edges

namespace Book
variable (B : Book) {done xs : List Nat} {s : Snapshot} {j m a : Nat}

def bands (done xs : List Nat) := bandWords B.arity (B.data done) xs

def pending (done : List Nat) := B.ids.filter (fun i => decide (i ∉ done))
def opened (xs : List Nat) := (xs.map B.row).flatMap (openings B.out)
def created (xs : List Nat) := (xs.map B.row).flatMap (internal B.out)
def stock (done : List Nat) := B.fixed ++ B.created done ++ B.opened (B.pending done)

def Fits (done : List Nat) (ps : Chain) :=
  Scan.Pieces ps ∧ (ps.flatten.map Int.natAbs).Perm B.labels ∧
    (ps.flatMap bonds).Perm (B.stock done)

noncomputable def pieces (done : List Nat) :=
  if done = [] ∧ B.Fits done B.origin then B.origin else Classical.epsilon (B.Fits done)

def Feasible (j m : Nat) (done : List Nat) :=
  (B.pending done).length = m ∧ B.Fits done (B.pieces done) ∧ (B.pieces done).length = j

noncomputable def candidates (j m : Nat) :=
  (choices B.ids).filter (fun d => decide (B.Feasible j m d))

noncomputable def orders (d : List Nat) :=
  (Runs.initial (B.pieces d) 0 [] []).states.map (fun x => { x with done := d })

noncomputable def layer (j m : Nat) : Layer where
  size := j
  states := (B.candidates j m).flatMap B.orders
  distinct := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro d _
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (Runs.initial (B.pieces d) 0 [] []).distinct
      intro x y mx my ne eq
      have ex := (mem_initial.mp mx).1
      have ey := (mem_initial.mp my).1
      apply ne
      cases x;cases y;simp_all only [Snapshot.mk.injEq]
    · apply List.Pairwise.imp _ ((choices_nodup B.once).filter _)
      intro d e ne x mx y my eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp my
      exact ne (congrArg Snapshot.done eq)
  atState x :=
    let left := B.pending x.done
    ⟨(arrange (B.pieces x.done) x).flatten,(left.map B.row).flatten.length+B.later,
      B.opened left ++ B.cuts,B.created left ++ B.made⟩

theorem member : s ∈ (B.layer j m).states ↔
    s.done.Sublist B.ids ∧ B.Feasible j m s.done ∧
      s.neg.Sublist (List.range (B.pieces s.done).length) ∧
      s.order.Perm (List.range (B.pieces s.done).length) := by
  constructor
  · intro p
    obtain ⟨d,k,h⟩ := List.mem_flatMap.mp p
    obtain ⟨u,v⟩ := List.mem_filter.mp k
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp h
    exact ⟨mem_choices.mp u,of_decide_eq_true v,(mem_initial.mp mx).2⟩
  · rintro ⟨sub,ok,neg,ord⟩
    exact List.mem_flatMap.mpr ⟨s.done,List.mem_filter.mpr ⟨mem_choices.mpr sub,decide_eq_true ok⟩,
      List.mem_map.mpr ⟨⟨[],s.neg,s.order⟩,mem_initial.mpr ⟨rfl,neg,ord⟩,rfl⟩⟩

noncomputable def table (j m a : Nat) : Table (B.layer j m) (B.layer (j+a) (m-a)) where
  out := B.out
  row := B.row
  width := B.width
  owner := B.owner
  cutID := B.cutID
  anchors t ys := Receipt.anchors (B.bands (t.done.filter (fun i => decide (i ∉ ys))) ys)
  determined := by
    intro s ms t mt eq h
    obtain ⟨_,ok,neg,ord⟩ := (B.member.mp ms)
    obtain ⟨_,_,neg',ord'⟩ := (B.member.mp mt)
    change (arrange (B.pieces s.done) s).flatten = (arrange (B.pieces t.done) t).flatten at h
    rw [← eq] at neg' ord' h
    exact unique_order ok.2.1.1 eq neg neg' ord ord' h

private theorem keep_bonds (ws : Chain) :
    ((ws.map blockKey).flatMap bonds).Perm (ws.flatMap bonds) := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
    apply List.Perm.append _ ih
    unfold blockKey
    split
    · exact .refl _
    · simp only [bonds,flip_flip]; exact List.perm_append_comm

theorem physical (ms : s ∈ (B.layer j m).states) :
    B.Fits s.done (arrange (B.pieces s.done) s) := by
  obtain ⟨_,⟨_,⟨p,labels,stock⟩,_⟩,_,order⟩ := B.member.mp ms
  have kin := equivalent _ order
  obtain ⟨_,_,path⟩ := reorder_blocks kin
  refine ⟨⟨path.keeps_valid p.valid,?_⟩,path.keeps_labels.symm.trans labels,
    (keep_bonds _).symm.trans ((kin.symm.flatMap_right _).trans ((keep_bonds _).trans stock))⟩
  intro w mw e
  obtain ⟨u,mu,h⟩ := List.mem_map.mp (kin.symm.subset (List.mem_map_of_mem mw))
  apply p.nonempty _ mu
  subst w
  simpa [blockKey_eq,flip] using h

/-- A feasible physical decomposition automatically supplies the state
at its actual ranks, even when the canonical choice has a different order. -/
theorem insert {qs : Chain} (sub : done.Sublist B.ids) (size : (B.pending done).length = m)
    (ok : B.Fits done qs) (num : qs.length = j) :
    ∃ t ∈ (B.layer j m).states, t.done = done ∧ arrange (B.pieces done) t = qs := by
  have canonical : B.Fits done (B.pieces done) := by
    unfold pieces
    split
    · exact (by assumption : done = [] ∧ B.Fits done B.origin).2
    · exact Classical.epsilon_spec ⟨qs,ok⟩
  have perm := same_pieces canonical.1 ok.1 (canonical.2.1.trans ok.2.1.symm)
    (canonical.2.2.trans ok.2.2.symm)
  obtain ⟨t,d,u,v,eq⟩ := signed_order done canonical.1 perm
  refine ⟨t,B.member.mpr ?_,d,eq⟩
  rw [d]
  exact ⟨sub,⟨size,canonical,by simpa [num] using perm.length_eq⟩,u,v⟩

def advance (done xs : List Nat) := B.ids.filter (fun i => decide (i ∈ done ∨ i ∈ xs))

private theorem select {us vs : List Nat} (sub : us.Sublist vs) (nd : vs.Nodup) :
    vs.filter (fun i => decide (i ∈ us)) = us := by
  induction sub with
  | slnil => rfl
  | cons a rel ih =>
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons,if_neg (fun m => fresh (rel.subset (of_decide_eq_true m))),ih d]
  | @cons_cons l u a _ ih =>
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons,if_pos (by simp)]
    have test : u.filter (fun i => decide (i ∈ a::l)) =
        u.filter (fun i => decide (i ∈ l)) := by
      apply List.filter_congr
      intro i m
      have ne : i ≠ a := fun e => fresh (e ▸ m)
      simp [ne]
    rw [test,ih d]

theorem earlier (sub : done.Sublist B.ids) (live : xs ⊆ B.pending done) :
    done = (B.advance done xs).filter (fun i => decide (i ∉ xs)) := by
  rw [advance,List.filter_filter]
  refine (select sub B.once).symm.trans (List.filter_congr ?_)
  intro i _
  by_cases m : i ∈ xs
  · have := of_decide_eq_true (List.mem_filter.mp (live m)).2
    simp [m,this]
  · simp [m]

private theorem pick_perm {us : List Nat} (d : us.Nodup) (nd : xs.Nodup)
    (sub : xs ⊆ us) : (us.filter (fun i => decide (i ∈ xs))).Perm xs := by
  apply List.perm_iff_count.mpr
  intro i
  have := List.nodup_iff_count.mp (d.filter (fun i => decide (i ∈ xs))) i
  have := List.nodup_iff_count.mp nd i
  have eq : i ∈ us.filter (fun i => decide (i ∈ xs)) ↔ i ∈ xs := by
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨sub m,m⟩⟩
  rw [← List.count_pos_iff,← List.count_pos_iff] at eq
  omega

theorem done_perm (sub : done.Sublist B.ids) (nd : xs.Nodup) (live : xs ⊆ B.pending done) :
    (B.advance done xs).Perm (xs ++ done) := by
  let f := fun i => decide (i ∈ xs)
  have old := B.earlier sub live
  have incl : xs ⊆ B.advance done xs := fun _ m =>
    List.mem_filter.mpr ⟨(List.mem_filter.mp (live m)).1,decide_eq_true (.inr m)⟩
  refine (List.filter_append_perm f _).symm.trans
    ((pick_perm (B.once.filter _) nd incl).append (List.Perm.of_eq ?_))
  simpa [f] using old.symm

theorem pending_perm (nd : xs.Nodup) (live : xs ⊆ B.pending done) :
    (B.pending done).Perm (xs ++ B.pending (B.advance done xs)) := by
  let f := fun i => decide (i ∈ xs)
  refine (List.filter_append_perm f _).symm.trans
    ((pick_perm (B.once.filter _) nd live).append (List.Perm.of_eq ?_))
  rw [pending,List.filter_filter,pending]
  apply List.filter_congr
  intro i mi
  simp [advance,f,mi,Bool.and_comm]

theorem exchanged (sub : done.Sublist B.ids) (nd : xs.Nodup) (live : xs ⊆ B.pending done) :
    ∃ fixed, (B.stock done).Perm (fixed ++ B.opened xs) ∧
      (fixed ++ B.created xs).Perm (B.stock (B.advance done xs)) := by
  let remain := B.opened (B.pending (B.advance done xs))
  refine ⟨B.fixed ++ B.created done ++ remain,?_,?_⟩
  · have eq := ((B.pending_perm nd live).map B.row).flatMap_right (openings B.out)
    rw [List.map_append,List.flatMap_append] at eq
    rw [List.append_assoc]
    exact (eq.trans List.perm_append_comm).append_left _
  · have eq := ((B.done_perm sub nd live).map B.row).flatMap_right (internal B.out)
    rw [List.map_append,List.flatMap_append] at eq
    have pe : (B.created (B.advance done xs)).Perm (B.created xs ++ B.created done) := eq
    apply List.perm_iff_count.mpr
    intro e
    have := List.perm_iff_count.mp pe e
    simp only [stock,remain,List.count_append] at this ⊢
    omega

private theorem update {t : Snapshot} (ms : s ∈ (B.layer j m).states)
    (mt : t ∈ (B.layer (j+a) (m-a)).states)
    (nd : xs.Nodup) (live : xs ⊆ B.pending s.done)
    (done : t.done = B.advance s.done xs) :
    (B.table j m a).Update s t xs (Receipt.anchors (B.bands s.done xs))
      ((B.layer (j+a) (m-a)).atState t).stack := by
  have old := B.earlier (B.member.mp ms).1 live
  rw [← done] at old
  have inv := (B.pending_perm nd live).map B.row
  rw [← done,List.map_append] at inv
  refine ⟨mt,rfl,?_,old,?_,?_,?_⟩
  · exact congrArg (fun d => Receipt.anchors (B.bands d xs)) old.symm
  · have eq := inv.flatten.length_eq
    rw [List.flatten_append,List.length_append] at eq
    change ((B.pending s.done).map B.row).flatten.length+B.later =
      ((B.pending t.done).map B.row).flatten.length+B.later+(xs.map B.row).flatten.length
    omega
  · have eq := (inv.flatMap_right (openings B.out)).append_right B.cuts
    rw [List.flatMap_append,List.append_assoc] at eq
    exact eq
  · have eq := (inv.flatMap_right (internal B.out)).append_right B.made
    rw [List.flatMap_append,List.append_assoc] at eq
    exact eq

/-- Registration in the concrete successor layer. The only geometric
condition on the chosen bands is that they are whole current pieces. -/
theorem play {us vs : List Chain} (ms : s ∈ (B.layer j m).states)
    (length : xs.length = a) (nd : xs.Nodup) (live : xs ⊆ B.pending s.done)
    (whole : (B.bands s.done xs).map blockKey ⊆ (B.pieces s.done).map blockKey)
    (vis : Visible us.flatten ((B.layer j m).atState s).stack)
    (perm : (us.map key).Perm (vs.map key))
    (batch : Batch B.out vs.flatten (xs.map B.row))
    (inv : (vs.flatten.map blockKey).Perm ((B.bands s.done xs).map blockKey)) :
    ∃ is prep, PreparedBands (B.bands s.done xs) vs.flatten ((B.layer j m).atState s).stack
      vs.length is prep ∧
      ∀ dest, Log B.out prep (xs.map B.row).flatten.reverse dest →
        ∃ t, (B.table j m a).Update s t xs (Receipt.anchors (B.bands s.done xs)) dest := by
  obtain ⟨sub,⟨size,_,count⟩,_,order⟩ := B.member.mp ms
  obtain ⟨valid,labels,stock⟩ := B.physical ms
  obtain ⟨fixed,before,after⟩ := B.exchanged sub nd live
  have keys := equivalent _ order
  obtain ⟨is,prep,ready,_,exec⟩ := register valid.valid valid.nonempty
    (List.Subset.trans whole keys.subset) (stock.trans before) vis perm batch inv
  refine ⟨is,prep,ready,?_⟩
  intro dest log
  obtain ⟨qs,flat,v,ne,num,endInv⟩ := exec _ log
  have names := (ready.1.path.trans log.path).keeps_labels
  rw [← flat] at names
  have fit : B.Fits (B.advance s.done xs) qs := ⟨⟨v,ne⟩,names.symm.trans labels,endInv.trans after⟩
  have left := (B.pending_perm nd live).length_eq
  rw [List.length_append] at left
  have same := keys.length_eq
  rw [List.length_map,List.length_map] at same
  rw [List.length_map] at num
  obtain ⟨t,mt,done,eq⟩ := B.insert (done := B.advance s.done xs)
    List.filter_sublist (m := m-a) (by omega) fit (j := j+a) (by omega)
  have last : ((B.layer (j+a) (m-a)).atState t).stack = dest := by
    change (arrange (B.pieces t.done) t).flatten = dest
    rw [done,eq,flat]
  exact ⟨t,last ▸ B.update ms mt nd live done⟩

end Book
end BurntLimit.Rate.Register
