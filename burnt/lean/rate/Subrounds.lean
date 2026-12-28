import rate.Execution
import Receipt
import rate.Bins

/-!
Physical transitions for the quantitative restart argument. At a fixed
point of a subround, k counts all rows of the group, r is their common
arity, m rows remain in the subround, and the next play uses a rows
and at most q packets. Only the local registration of a packet order
is needed. Multiplicity follows from decoding the marks.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Boxes Completions Runs
open Runs.Receipt

variable {P Q U : Layer} {n k r a m q b : Nat} {ss : List Snapshot}

/-- The order and orientation of the selected pieces do not affect
which item ends are marked. In particular the register can reconstruct
its markers in row order, without knowing how the packets were packed. -/
theorem marker_inventory {u v : List Word} (perm : (u.map blockKey).Perm (v.map blockKey)) :
    tagged (Receipt.anchors u) = tagged (Receipt.anchors v) := by
  let ends := fun w : Word => [(w.head?.getD 0).natAbs,((flip w).head?.getD 0).natAbs]
  have norm (xs : List Word) :
      ((xs.map blockKey).flatMap ends).Perm (Receipt.anchors xs) := by
    change ((xs.map blockKey).flatMap ends).Perm (xs.flatMap ends)
    induction xs with
    | nil => exact .nil
    | cons w xs ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
      refine List.Perm.append ?_ ih
      unfold blockKey
      split
      · exact .refl _
      · simp only [ends,flip_flip]
        exact List.Perm.swap _ _ _
  have p := (norm u).symm.trans ((perm.flatMap_right ends).trans (norm v))
  funext i
  simp only [tagged,p.mem_iff]

def PreparedBands (xs vs : List Word) (src : Word) (b : Nat) (is : List Nat) (prep : Word) :=
  Setup (tagged (Receipt.anchors xs)) src is prep ∧ is.length ≤ 2*b ∧ Visible vs prep

theorem prepare_bands {us vs : List (List Word)} {xs : List Word} {src : Word}
    (seen : Visible us.flatten src) (perm : (us.map key).Perm (vs.map key))
    (all : (vs.flatten.map blockKey).Perm (xs.map blockKey)) :
    ∃ is prep, PreparedBands xs vs.flatten src vs.length is prep := by
  obtain ⟨is,prep,move,cost,vis⟩ := Receipt.prepare seen perm
  rw [marker_inventory all] at move
  exact ⟨is,prep,move,cost,vis⟩

/-- A display at each possible state of the current layer. The order and
signs identify pieces. Slots of all unplayed bands must be disjoint.
Only prefix counts and the successor update are needed for reversal. -/
structure Gate (n k r m a q : Nat) (P Q : Layer) where
  count : Q.size = P.size + a
  size : Q.size ≤ n
  table : Receipt.Table P Q
  stage : Stage k P.size r
  view : ∀ s ∈ P.states, View (P := P) stage s
  fixed : ∀ s, ∀ ms : s ∈ P.states,
    (view s ms).out = table.out ∧ (view s ms).row = table.row
  pool : ∀ s ∈ P.states, (stage.pool s.done).Nodup ∧ (stage.pool s.done).length = m
  distinct : ∀ s ∈ P.states, ∀ i ∈ stage.pool s.done,
    ((List.range r).map (readRank (stage.slot s.done) s.order i)).Nodup
  valid : ∀ s ∈ P.states, Valid (P.atState s).stack
  names : ∀ s ∈ P.states, table.Named (stage.pool s.done)
  recover : ∀ s ∈ P.states, ∀ x ∈ stage.pool s.done, ∀ i ∈ table.row x,
    table.cutID (-table.out i) = i
  /-- Only packets displaying the selected whole pieces qualify. Of
  the legal preparations, choose one that registers the resulting stack. -/
  register : ∀ s, ∀ ms : s ∈ P.states, ∀ xs : List Nat, xs.length = a → xs.Nodup →
    xs ⊆ stage.pool s.done →
    let bands := bandWords r (view s ms).data xs
    ∀ us vs : List (List Word), Visible us.flatten (P.atState s).stack →
    (us.map key).Perm (vs.map key) → vs.length ≤ q →
    Batch table.out vs.flatten (xs.map table.row) →
    (vs.flatten.map blockKey).Perm (bands.map blockKey) →
    let ready := PreparedBands bands vs.flatten (P.atState s).stack vs.length
    (∃ is prep, ready is prep) →
    ∃ is prep, ready is prep ∧
      ∀ dest, Log table.out prep (table.Visits xs).reverse dest →
        ∃ t, table.Update s t xs (Receipt.anchors bands) dest

def bits (r a q : Nat) := Receipt.Table.bits (2*q) (2*(a*r))

namespace Gate
variable (G : Gate n k r m a q P Q)

def choices (s : Snapshot) (ms : s ∈ P.states) (xs : List Nat) : Prop :=
  xs.length = a ∧ xs.Nodup ∧ xs ⊆ G.stage.pool s.done ∧
    ∃ t, t ≤ q ∧ BandPacket r (G.view s ms).data G.table.out G.table.row (P.atState s).stack xs t

theorem perform {s : Snapshot} (ms : s ∈ P.states) {xs : List Nat} (ok : G.choices s ms xs) :
    ∃ t ∈ Q.states, (∃ i, G.table.Record (2*q) (2*(a*r)) a s xs t i) ∧
      Transfer (P.atState s) (Q.atState t) q := by
  obtain ⟨len,nd,sub,t,limit,us,vs,vis,perm,num,bands,batch,inv⟩ := ok
  have cap := Nat.le_trans (Nat.le_of_eq num) limit
  obtain ⟨is,prep,⟨move,cost,seen⟩,reg⟩ := G.register s ms xs len nd sub us vs vis perm cap
    batch inv (prepare_bands vis perm inv)
  obtain ⟨dest,log,extra,last⟩ := log_batch batch seen
  obtain ⟨t,up⟩ := reg dest log
  have eq := up.word
  subst dest
  have v := log.path.keeps_valid (move.path.keeps_valid (G.valid _ ms))
  obtain ⟨lost,new,sz,tax,first⟩ := bond_loss move.path
  have names : G.table.Named xs := fun _ h => G.names _ ms _ (sub h)
  refine ⟨t,up.mem,⟨code (2*(a*r)) is,ms,v,up.earlier,names,len,?_,?_,?_⟩,?_⟩
  · intro j hj
    obtain ⟨ys,hy,hj⟩ := List.mem_flatten.mp (List.mem_reverse.mp hj)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact G.recover _ ms i (sub hi) _ hj
  · have size := inv.length_eq
    rw [List.length_map,List.length_map] at size
    rw [up.anchors,anchors_length,← size,← len]
    exact Nat.mul_le_mul_left _ bands
  · exact ⟨prep,is,by omega,rfl,by rw [up.anchors]; exact move,log⟩
  apply Transfer.of_walk _ up.steps up.opened up.installed
  refine ⟨is.length,lost,new++extra,?_,by omega,by omega,List.perm_iff_count.mpr ?_⟩
  · rw [Nat.add_comm]
    have path := log.path
    rw [List.length_reverse] at path
    exact move.path.trans path
  · intro l
    have aa := List.perm_iff_count.mp first l
    have bb := List.perm_iff_count.mp last l
    simp only [List.count_append] at aa bb ⊢
    omega

theorem grow {c : Nat} (sub : ss.Sublist P.states)
    (many : ∀ s, ∀ ms : s ∈ ss, ∃ cs : List (List Nat), cs.Nodup ∧ c ≤ cs.length ∧
      ∀ xs ∈ cs, G.choices s (sub.subset ms) xs) :
    ss.length*c ≤ (reached P Q q ss).length*2^bits r a q := by
  obtain ⟨decode,dec⟩ := G.table.decoder (2*q) (2*(a*r)) a
  apply Nat.le_trans _ (Nat.le_of_eq (Nat.one_mul _))
  apply decoder_count (sub.nodup P.distinct) decode
  intro s ms
  obtain ⟨cs,nd,size,act⟩ := many s ms
  refine ⟨cs,nd,by rwa [Nat.one_mul],?_⟩
  intro xs m
  obtain ⟨t,mt,⟨i,recov⟩,step⟩ := G.perform (sub.subset ms) (act _ m)
  obtain ⟨hi,rev⟩ := dec _ _ _ _ recov
  exact ⟨t,mem_reached.mpr ⟨mt,s,ms,step⟩,i,hi,rev⟩

end Gate

theorem Gate.one (G : Gate n k r m 1 r P Q) (sub : ss.Sublist P.states) :
    ss.length*m ≤ (reached P Q r ss).length*2^bits r 1 r := by
  apply G.grow sub
  intro s ms
  have p := sub.subset ms
  obtain ⟨nd,len⟩ := G.pool s p
  refine ⟨(G.stage.pool s.done).map (fun i => [i]),?_,by simp [len],?_⟩
  · exact List.pairwise_map.mpr (nd.imp (fun ne eq => ne (List.cons.inj eq).1))
  intro xs h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have step := (G.view s p).one i hi (G.distinct _ p i hi)
  rw [(G.fixed _ p).1,(G.fixed _ p).2] at step
  exact ⟨rfl,by simp,by simpa using hi,step⟩

/-- All orders of a short tail are kept. In particular this is a
factorial lower bound on histories, with an inverse record per row. -/
inductive Sweep (n k r : Nat) : Nat → Layer → Layer → Prop
  | nil {P : Layer} : P.size ≤ n → Sweep n k r 0 P P
  | cons {P U Q : Layer} {m : Nat} :
      Gate n k r (m+1) 1 r P U → Sweep n k r m U Q → Sweep n k r (m+1) P Q

theorem Sweep.size (s : Sweep n k r m P Q) :
    Q.size = P.size + m ∧ Q.size ≤ n := by
  induction s with
  | nil p => exact ⟨rfl,p⟩
  | cons g _ ih => have := g.count; omega

def RouteFamily (P Q : Layer) (ss ts : List Snapshot) (q : Nat) :=
  ∀ t ∈ ts, ∃ s ∈ ss, Transfer (P.atState s) (Q.atState t) q

theorem Sweep.expand (s : Sweep n k r m P Q) (sub : ss.Sublist P.states) :
    ∃ zs : List Snapshot, zs.Sublist Q.states ∧ ss.length*fac m ≤ zs.length*2^(bits r 1 r*m) ∧
      RouteFamily P Q ss zs (m*r) := by
  induction s generalizing ss with
  | nil =>
    refine ⟨ss,sub,by simp [fac],?_⟩
    exact fun t mt => ⟨t,mt,by rw [Nat.zero_mul]; exact Transfer.stay _⟩
  | @cons P U Q m G _ ih =>
    let ys := reached P U r ss
    have grow := G.one sub
    obtain ⟨zs,ok,count,link⟩ := ih (ss := ys) List.filter_sublist
    refine ⟨zs,ok,?_,?_⟩
    · rw [fac,← Nat.mul_assoc,Nat.mul_succ (bits r 1 r),Nat.pow_add,← Nat.mul_assoc zs.length]
      exact Nat.le_trans (Nat.mul_le_mul_right _ grow)
        (by rw [Nat.mul_right_comm (reached P U r ss).length]; exact Nat.mul_le_mul_right _ count)
    · intro t mt
      obtain ⟨x,mx,act⟩ := link _ mt
      obtain ⟨_,i,mi,take⟩ := mem_reached.mp mx
      exact ⟨i,mi,by rw [Nat.succ_mul,Nat.add_comm]; exact take.trans act⟩

def coefficient (r a : Nat) := (2^r*(C r a + r*r)*4^r).log2+1
def logCost (k m d : Nat) := (d+3*k+1)/(m/2)+1
def side (k r a m d : Nat) := 2^(coefficient r a + logCost k m d)
def widthBins (r B : Nat) := 2*(2*(B^2))^r
def thin (r a B : Nat) := 2^r*((C r a + r*r)*B^(2*r-1))

variable {d j B y τ : Nat}

theorem side_cost (hr : 0 < r) (large : 2^(coefficient r a + y) ≤ B) :
    thin r a B * 4^r * 2^y ≤ (B^2)^r := by
  calc
    _ = B^(2*r-1) * ((2^r*(C r a + r*r)*4^r)*2^y) := by unfold thin; ac_rfl
    _ ≤ B^(2*r-1) * 2^(coefficient r a + y) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self))
    _ ≤ B^(2*r-1)*B := Nat.mul_le_mul_left _ large
    _ = _ := by rw [← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ 2*r),Nat.pow_mul]

def Ranked (f : Stage k j r) (m : Nat) (s : Snapshot) :=
  s.done.Sublist (List.range k) ∧ s.neg.Sublist (List.range j) ∧
  s.order.Perm (List.range j) ∧
  (f.pool s.done).Nodup ∧ (ranks r (f.slot s.done) (f.pool s.done)).Nodup ∧
  ranks r (f.slot s.done) (f.pool s.done) ⊆ List.range j ∧
  m = (f.pool s.done).length

def recordCount (f : Stage k j r) (τ B : Nat) (s : Snapshot) :=
  (active (B^2) r τ (f.pool s.done) (f.slot s.done) (rankBin j (B^2)) s.order).length

open scoped Classical

/-- Count all bad states, including all choices of processed subset
and all sign vectors. No independence of the retained family is used. -/
theorem failed (f : Stage k j r) (hr : 0 < r)
    (enough : widthBins r B ≤ m) (bp : 0 < B) (large : 2^(coefficient r a + y) ≤ B)
    (nd : ss.Nodup) (valid : ∀ s ∈ ss, Ranked f m s)
    (bad : ∀ s ∈ ss, recordCount f (m/widthBins r B) B s ≤ thin r a B) :
    ss.length * (2^y)^(m/2) ≤ 2^k * 2^m * 2^((B^2)^r) * ordersCount j := by
  let L := (2^m * 2^((B^2)^r) * fac j) / (2^y)^(m/2)
  have pos : 0 < (2^y)^(m/2) := Nat.pow_pos (Nat.pow_pos (by decide))
  have bound : ss.length ≤ (choices (List.range k)).length *
      ((choices (List.range j)).length * L) := by
    apply count_cases (fun done s => s.done = done)
      (fun s m => ⟨_,mem_choices.mpr (valid s m).1,rfl⟩)
    intro done _ ts sub same
    apply count_cases (fun neg s => s.neg = neg)
      (fun s m => ⟨_,mem_choices.mpr (valid s (sub.subset m)).2.1,rfl⟩)
    intro neg _ zs sub' signs
    by_cases empty : zs = []
    · simp [empty]
    obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ empty
    have all := sub'.trans sub
    have same' (s) (p : s ∈ zs) : s.done = x.done := (same _ (sub'.subset p)).trans
      (same _ (sub'.subset mx)).symm
    have distinct : (zs.map Snapshot.order).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (all.nodup nd)
      intro a b ma mb ne eq
      have h := (same' a ma).trans (same' b mb).symm
      have l := (signs a ma).trans (signs b mb).symm
      cases a; cases b
      exact ne (by simp_all only)
    have ord (p) (m : p ∈ zs.map Snapshot.order) : p.Perm (List.range j) := by
      obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
      exact (valid _ (all.subset ms)).2.2.1
    obtain ⟨_,_,_,d,slots,range,round⟩ := valid x (all.subset mx)
    have fit := Tiles.Branches.length_le slots range
    rw [ranks_length,List.length_range,← round] at fit
    have bins : B^2 ≤ j := by
      have t := Nat.le_self_pow (Nat.ne_of_gt hr) (2*B^2)
      unfold widthBins at enough
      have := Nat.le_mul_of_pos_right m hr
      omega
    have light : m/2 + (2*B^2)^r*(m/widthBins r B) ≤ (f.pool x.done).length := by
      have size := Nat.mul_div_le m (widthBins r B)
      rw [widthBins,Nat.mul_assoc] at size
      unfold widthBins
      omega
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [← List.length_map (f := Snapshot.order)]
    apply scarcity hr round (by omega) light bins bp distinct ord d slots range _ (side_cost hr large)
    intro p mp
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mp
    rw [← same' s ms]
    exact bad _ (all.subset ms)
  rw [choices_length,choices_length,List.length_range,List.length_range] at bound
  calc
    _ ≤ 2^k * (2^j * L) * (2^y)^(m/2) := Nat.mul_le_mul_right _ bound
    _ = 2^k * 2^j * (L * (2^y)^(m/2)) := by ac_rfl
    _ ≤ 2^k * 2^j * (2^m * 2^((B^2)^r) * fac j) :=
      Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by unfold ordersCount; ac_rfl

def DenseAt (d j c : Nat) : Prop := ordersCount j ≤ c*2^d

theorem many (f : Stage k j r) (hr : 0 < r) (few : m ≤ k) (hm : 2 ≤ m)
    (enough : widthBins r B ≤ m) (large : 2^(coefficient r a + logCost k m d) ≤ B)
    (nd : ss.Nodup) (valid : ∀ s ∈ ss, Ranked f m s) (dense : DenseAt d j ss.length) :
    ∃ ys : List Snapshot, ys.Sublist ss ∧ ss.length ≤ 2*ys.length ∧
      ∀ s ∈ ys, thin r a B < recordCount f (m/widthBins r B) B s := by
  let test := fun s => decide (thin r a B < recordCount f (m/widthBins r B) B s)
  let rest := fun s => !test s
  have bp := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) large
  have bad := failed f hr enough bp large (nd.filter rest)
    (fun s m => valid s (List.mem_filter.mp m).1)
    (fun s m => by simpa [rest,test] using (List.mem_filter.mp m).2)
  have size : (B^2)^r ≤ m := Nat.le_trans
    (Nat.le_trans (Nat.pow_le_pow_left (by omega : B^2 ≤ 2*B^2) _)
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) enough
  let y := logCost k m d
  have limit : k + m + (B^2)^r + d + 1 ≤ y*(m/2) := by
    have := Nat.lt_mul_div_succ (d+3*k+1) (by omega : 0 < m/2)
    rw [Nat.mul_comm]
    unfold y logCost
    omega
  have small : (ss.filter rest).length * 2 ≤ ss.length := by
    apply Nat.le_of_mul_le_mul_right _
      (show 0 < 2^k * 2^m * 2^((B^2)^r) * 2^d from
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
          Nat.one_le_two_pow) Nat.one_le_two_pow)
    calc
      _ = (ss.filter rest).length * 2^(k + m + (B^2)^r + d + 1) := by
        simp only [Nat.pow_add,Nat.pow_one]; ac_rfl
      _ ≤ (ss.filter rest).length * (2^y)^(m/2) := by
        rw [← Nat.pow_mul 2 y]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) limit)
      _ ≤ 2^k * 2^m * 2^((B^2)^r) * ordersCount j := bad
      _ ≤ 2^k * 2^m * 2^((B^2)^r) * (ss.length * 2^d) := Nat.mul_le_mul_left _ dense
      _ = _ := by ac_rfl
  have part (ts : List Snapshot) :
      (ts.filter test).length + (ts.filter rest).length = ts.length := by
    induction ts with
    | nil => rfl
    | cons s ts ih =>
      rw [List.filter_cons,List.filter_cons]
      have h : rest s = !test s := rfl
      cases ht : test s <;> simp [h,ht] <;> omega
  have := part ss
  exact ⟨_,List.filter_sublist (p := test),by omega,
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2⟩

variable {g v t : Nat}

private theorem grow_orders (size : j+a ≤ n) :
    ordersCount (j+a) ≤ ordersCount j * (2*n)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [ordersCount,← Nat.add_assoc,fac,Nat.pow_succ]
    calc
      _ = ordersCount (j+a) * (2*(j+a+1)) := by unfold ordersCount; ac_rfl
      _ ≤ ordersCount j * (2*n)^a * (2*n) :=
        Nat.mul_le_mul (ih (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- g bounds the loss log₂(8 N/m) for every full batch, and hence
also log₂(N/k) for a tail. -/
def tailPrice (g r k : Nat) := k*(g + 3 + bits r 1 r)

theorem tail_charge (hm : 2*m ≤ k) (ratio : n ≤ k*2^g) :
    (2*n)^m * 2^(bits r 1 r*m) ≤ fac m * 2^tailPrice g r k := by
  have sub : k-m + m = k := Nat.sub_add_cancel (by omega)
  have f := Runs.interleavings (k-m) m
  rw [sub] at f
  have choose : (k-m)^m ≤ 2^k*fac m := by
    have right := Nat.le_trans (factorial_ratio (by omega : m ≤ k)) f
    have pos : 0 < fac (k-m) := (Nat.pos_of_mul_pos_left (Runs.pos_orders (k-m)))
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans right (Nat.le_of_eq (by ac_rfl))) pos
  have cap : 2*n ≤ (k-m)*2^(g+2) := by
    have le := Nat.mul_le_mul_right (2^g) (show k ≤ 2*(k-m) by omega)
    rw [Nat.mul_assoc 2] at le
    rw [Nat.pow_add,← Nat.mul_assoc]
    omega
  calc
    _ ≤ ((k-m)*2^(g+2))^m * 2^(bits r 1 r*m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cap _)
    _ = (k-m)^m * (2^((g+2)*m) * 2^(bits r 1 r*m)) := by rw [Nat.mul_pow,Nat.pow_mul 2 (g+2) m,Nat.mul_assoc]
    _ ≤ 2^k*fac m * (2^((g+2)*m) * 2^(bits r 1 r*m)) := Nat.mul_le_mul_right _ choose
    _ = fac m * 2^(k + ((g+2)*m + bits r 1 r*m)) := by
      rw [Nat.pow_add,Nat.pow_add]; ac_rfl
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.mul_le_mul_left (g+2+bits r 1 r) (show m ≤ k by omega)
      rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul] at this
      unfold tailPrice
      rw [Nat.mul_comm k]
      simp only [Nat.add_mul]
      omega

theorem Sweep.run (s : Sweep n k r m P Q) (sub : ss.Sublist P.states)
    (dense : DenseAt d P.size ss.length) (hm : 2*m ≤ k) (ratio : n ≤ k*2^g) :
    ∃ zs : List Snapshot, zs.Sublist Q.states ∧ DenseAt (d+tailPrice g r k) Q.size zs.length ∧
      RouteFamily P Q ss zs (m*r) := by
  obtain ⟨eq,size⟩ := s.size
  rw [eq] at size
  obtain ⟨zs,ok,grow,path⟩ := s.expand sub
  refine ⟨zs,ok,?_,path⟩
  rw [eq]
  unfold DenseAt
  have pos : 0 < fac m := Nat.pos_of_mul_pos_left (Runs.pos_orders m)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ (ss.length*2^d * (2*n)^m)*fac m :=
      Nat.mul_le_mul_right _ (Nat.le_trans (grow_orders size) (Nat.mul_le_mul_right _ dense))
    _ = ss.length*fac m * (2^d * (2*n)^m) := by ac_rfl
    _ ≤ zs.length*2^(bits r 1 r*m) * (2^d * (2*n)^m) := Nat.mul_le_mul_right _ grow
    _ = zs.length*2^d * ((2*n)^m * 2^(bits r 1 r*m)) := by ac_rfl
    _ ≤ zs.length*2^d * (fac m * 2^tailPrice g r k) :=
      Nat.mul_le_mul_left _ (tail_charge hm ratio)
    _ = _ := by rw [Nat.pow_add 2 d]; ac_rfl

def widthPower (k r a m d : Nat) := 1 + r*(1 + 2*(coefficient r a + logCost k m d))
def nextCost (k r a m d g : Nat) := d+1+bits r a (rack r)+a*(g+widthPower k r a m d)

theorem width_eq (k r a m d : Nat) :
    widthBins r (side k r a m d) = 2^(widthPower k r a m d) := by
  rw [widthBins,side,widthPower,Nat.pow_add 2 1,Nat.pow_one,
    Nat.mul_comm r,Nat.pow_mul,Nat.pow_add 2 1,Nat.pow_one,
    Nat.mul_comm 2 (coefficient r a + logCost k m d),Nat.pow_mul]

theorem full_charge {w : Nat} (ratio : 8*n ≤ m*2^g) (fit : 2^w ≤ m) :
    2*n ≤ (m/2^w) * 2^(g+w) := by
  have twofold : m ≤ 2*(m/2^w * 2^w) := by
    have := Nat.mod_add_div' m (2^w)
    have := Nat.mod_lt m (by exact Nat.one_le_two_pow : 0 < 2^w)
    have := Nat.le_mul_of_pos_left (2^w) (Nat.div_pos fit Nat.one_le_two_pow)
    omega
  have upper := Nat.le_trans ratio (Nat.mul_le_mul_right _ twofold)
  rw [Nat.mul_assoc 2] at upper
  rw [Nat.add_comm g w,Nat.pow_add,← Nat.mul_assoc]
  omega

theorem full_density {l u : Nat} (dense : DenseAt d j l)
    (size : j+a ≤ n) (ratio : 8*n ≤ m*2^g) (fit : 2^(widthPower k r a m d) ≤ m)
    (grow : l * (m/2^(widthPower k r a m d))^a ≤ u*2^bits r a (rack r)*2) :
    DenseAt (nextCost k r a m d g) (j+a) u := by
  let w := widthPower k r a m d
  let t := m/2^w
  have pos : 0 < t := Nat.div_pos fit Nat.one_le_two_pow
  unfold DenseAt
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^a from Nat.pow_pos pos)
  calc
    _ ≤ (l*2^d * (t*2^(g+w))^a) * t^a :=
      Nat.mul_le_mul_right _ (Nat.le_trans (grow_orders size)
        (Nat.mul_le_mul dense (Nat.pow_le_pow_left (full_charge ratio fit) _)))
    _ = l*t^a * (2^d*2^(a*(g+w))*t^a) := by
      rw [Nat.mul_pow,Nat.mul_comm a (g+w),Nat.pow_mul 2 (g+w)]; ac_rfl
    _ ≤ u*2^bits r a (rack r)*2 * (2^d*2^(a*(g+w))*t^a) :=
      Nat.mul_le_mul_right _ grow
    _ = _ := by
      rw [nextCost,Nat.pow_add 2 (d+1+bits r a (rack r)),Nat.pow_add 2 (d+1),Nat.pow_add 2 d,
        Nat.pow_one]
      unfold w
      ac_rfl

end BurntLimit.Rate
