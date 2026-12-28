import Propagation
import Splices

/-!
Physical execution over a changing family of signed orders.
The hypotheses refer to individual batches. They give a display at
each incoming state and a bounded inverse record for each transition.
Density, nonemptiness at the end, and accumulated preparation cost
are conclusions, all for the same execution.
-/

namespace BurntLimit.Runs
open Boxes Completions Centers.Projection Batching Tiles Ledger
open Splices (Walk)
open scoped Classical

variable {n h R L j d a b c k w x y u v : Nat}

/-- The ledger lists the remaining obligations on this side. -/
structure Point where
  stack : Word
  visits : Nat
  cuts : Edges
  made : Edges

def Transfer (p q : Point) (packets : Nat) : Prop :=
  ∃ v, p.visits = q.visits + v ∧
    Walk p.stack q.stack v packets (p.cuts ++ q.made) (p.made ++ q.cuts)

namespace Transfer

variable {p q r : Point} {cuts made : Edges}

theorem stay (p : Point) : Transfer p p 0 :=
  ⟨0,rfl,0,[],[],.done _,by simp,by simp,by simpa using
    (List.perm_append_comm (l₁ := p.cuts) (l₂ := p.made)).append_left (bonds p.stack)⟩

theorem trans (l : Transfer p q x) (t : Transfer q r y) : Transfer p r (x+y) := by
  obtain ⟨a,ma,i,di,ei,pi,ci,li,bi⟩ := l
  obtain ⟨b,mb,j,dj,ej,pj,cj,lj,bj⟩ := t
  refine ⟨a+b,by omega,i+j,di++dj,ei++ej,?_,by omega,by rw [List.length_append]; omega,?_⟩
  · rw [show a+b+(i+j) = a+i+(b+j) by omega]
    exact pi.trans pj
  · apply List.perm_iff_count.mpr
    intro e
    have left := List.perm_iff_count.mp bi e
    have right := List.perm_iff_count.mp bj e
    simp only [List.count_append] at left right ⊢
    omega

theorem of_walk (walk : Walk p.stack q.stack u x cuts made)
    (time : p.visits = q.visits + u)
    (opened : p.cuts.Perm (cuts++q.cuts)) (installed : p.made.Perm (made++q.made)) :
    Transfer p q x := by
  obtain ⟨i,d,e,path,cost,lost,bal⟩ := walk
  refine ⟨u,time,i,d,e,path,cost,lost,List.perm_iff_count.mpr ?_⟩
  intro z
  have act := List.perm_iff_count.mp bal z
  have cut := List.perm_iff_count.mp opened z
  have join := List.perm_iff_count.mp installed z
  simp only [List.count_append] at act cut join ⊢
  omega

theorem finish (move : Transfer p q x) (done : q.visits = 0)
    (cut : q.cuts = []) (made : q.made = []) :
    Walk p.stack q.stack p.visits x p.cuts p.made := by
  obtain ⟨v,e,a⟩ := move
  simpa only [e,done,Nat.zero_add,cut,made,List.append_nil] using a

end Transfer

/-- Only candidates are listed here. At each step we retain the
subfamily actually reached by the chosen executions. -/
structure Layer where
  size : Nat
  states : List Snapshot
  distinct : states.Nodup
  atState : Snapshot → Point

variable {P Q T : Layer}

/-- Local presentation of one type at the current ranks. -/
structure View (f : Stage n P.size k) (s : Snapshot) where
  action : Word
  out : Int → Int
  row : Nat → Word
  data : Data
  pieces : List Word
  face : Nat → Direction
  seen : Visible pieces (P.atState s).stack
  ready : ∀ i ∈ f.pool s.done,
    Ready k action out row data pieces (readRank (f.slot s.done) s.order) (face i) i

variable {s : Snapshot} {f : Stage n P.size k}

def View.plays (V : View (P := P) f s) (ys : List Nat) (dst : Word) : Prop :=
  Walk (P.atState s).stack dst (ys.map V.row).flatten.length (rack k)
    ((ys.map V.row).flatMap (openings V.out)) ((ys.map V.row).flatMap (internal V.out))

theorem View.choices (V : View (P := P) f s) (ok : f.Supplied c (2*base n w) a s) :
    ∃ cs : List (List Nat), cs.Nodup ∧ n^a ≤ (2*(2*base n w))^(degreeBatches c k a)*cs.length ∧
      ∀ ys ∈ cs, ys.length = a ∧ ys.Nodup ∧ ys ⊆ f.pool s.done ∧
        ∃ q, q ≤ rack k ∧ Boxes.Packet k V.out V.row (P.atState s).stack ys q := by
  exact ok V.action V.out V.row V.data V.pieces (P.atState s).stack V.seen V.face V.ready

/-- A legal batch must have a realization with residual data and a
bounded inverse record. Only one such realization is required. -/
structure Full (n c k a b : Nat) (P Q : Layer) where
  count : Q.size = P.size + a
  size : Q.size ≤ n
  stage : Stage n P.size k
  valid : ∀ s ∈ P.states, stage.ValidAt c s
  presentation : ∀ s ∈ P.states, View (P := P) stage s
  decode : Snapshot → Nat → Snapshot × List Nat
  realize : ∀ s, ∀ m : s ∈ P.states, ∀ ys : List Nat,
    ys.length = a → ys.Nodup → ys ⊆ stage.pool s.done →
    let V := presentation s m
    (∃ q, q ≤ rack k ∧ Boxes.Packet k V.out V.row (P.atState s).stack ys q) →
    ∃ t ∈ Q.states, ∃ i < 2^b, decode t i = (s,ys) ∧
      V.plays ys (Q.atState t).stack ∧
      (P.atState s).visits = (Q.atState t).visits + (ys.map V.row).flatten.length ∧
      (P.atState s).cuts.Perm (((ys.map V.row).flatMap (openings V.out)) ++ (Q.atState t).cuts) ∧
      (P.atState s).made.Perm (((ys.map V.row).flatMap (internal V.out)) ++ (Q.atState t).made)

noncomputable def reached (P Q : Layer) (u : Nat) (ss : List Snapshot) : List Snapshot :=
  Q.states.filter fun t => decide (∃ s ∈ ss, Transfer (P.atState s) (Q.atState t) u)

theorem mem_reached {ss : List Snapshot} {t : Snapshot} :
    t ∈ reached P Q u ss ↔ t ∈ Q.states ∧ ∃ s ∈ ss, Transfer (P.atState s) (Q.atState t) u := by
  simp [reached]

theorem Full.propagate (F : Full n c k a b P Q)
    (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) (hn : 0 < n)
    (big : sparseN c (2*(2*base n w)) k a ≤ n)
    (ss : List Snapshot) (sub : ss.Sublist P.states) (large : Dense n w P.size ss.length) :
    Dense n (w+fee b a (degreeBatches c k a)) Q.size (reached P Q (rack k) ss).length := by
  let E := base n w
  let H := degreeBatches c k a
  let zs := reached P Q (rack k) ss
  have size := F.size
  rw [F.count] at size
  have active := many_supplied F.stage hc (show 1 ≤ E from Nat.one_le_two_pow)
    hk ha hn big (by omega) ss (sub.nodup P.distinct) (fun s m => F.valid s (sub.subset m))
    (Nat.le_trans large (Nat.mul_le_mul_left _ (base_bound hn w)))
  obtain ⟨ys,sy,long,works⟩ := active
  have count : ys.length * n^a ≤ (2*(2*E))^H * (zs.length * 2^b) := by
    apply decoder_count (sy.nodup (sub.nodup P.distinct)) F.decode
    intro s m
    have ms := sub.subset (sy.subset m)
    obtain ⟨cs,nd,num,g⟩ := (F.presentation s ms).choices (works s m)
    refine ⟨cs,nd,num,?_⟩
    intro x hx
    obtain ⟨l,d,ok,p⟩ := g x hx
    obtain ⟨t,mt,i,hi,recov,walk,v,cut,made⟩ := F.realize s ms x l d ok p
    have step := Transfer.of_walk (p := P.atState s) (q := Q.atState t) walk v cut made
    exact ⟨t,mem_reached.mpr ⟨mt,s,sy.subset m,step⟩,i,hi,recov⟩
  rw [F.count]
  apply full_step hn size large
  calc
    _ ≤ 2*ys.length*n^a := Nat.mul_le_mul_right _ long
    _ = 2*(ys.length*n^a) := Nat.mul_assoc ..
    _ ≤ 2*((2*(2*E))^H*(zs.length * 2^b)) := Nat.mul_le_mul_left _ count
    _ = zs.length*2^b*(2*(2*(2*E))^H) := by ac_rfl

private theorem single_key (a : Word) : key [flip a] = key [a] := by
  change key (reflect [a]) = key [a]
  unfold key
  rw [reflect_reflect]
  split <;> split
  · exact List.le_antisymm (by assumption) (by assumption)
  · rfl
  · rfl
  · rcases List.le_total [a] (reflect [a]) with h | h <;> contradiction

private theorem as_list (bs : List Band) :
    Batching.layout (fun _ => []) bs = bs.map Band.word := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [Batching.layout,ih]

private theorem flat_single (xs : List Nat) (f : Nat → Word) :
    (xs.map (fun x => [f x])).flatten = xs.map f := by
  induction xs <;> simp_all

/-- Every remaining singleton is individually executable in any order
of its pieces, with at most one packet per band. -/
theorem View.one (V : View (P := P) f s) (i : Nat) (m : i ∈ f.pool s.done)
    (distinct : ((List.range k).map (readRank (f.slot s.done) s.order i)).Nodup) :
    ∃ q, q ≤ k ∧ Boxes.BandPacket k V.data V.out V.row (P.atState s).stack [i] q := by
  obtain ⟨ne,⟨q,run,_⟩,atRank⟩ := V.ready i m
  let rank := readRank (f.slot s.done) s.order i
  let le := fun j l => decide (rank j ≤ rank l)
  let js := (List.range k).mergeSort le
  have perm := List.mergeSort_perm (List.range k) le
  have sorted : (js.map rank).Pairwise (· < ·) := by
    have weak : (js.map rank).Pairwise (· ≤ ·) := by
      apply List.pairwise_map.mpr
      simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort (le := le)
        (by intro a b c; simp [le]; omega) (by intro a b; simp [le]; omega) (List.range k)
    exact weak.imp₂ (fun _ _ lt diff => by omega) ((perm.map rank).symm.nodup distinct)
  let plain := fun j => (V.data i j).word
  let word := fun j => if V.face i j then plain j else flip (plain j)
  have visible := Boxes.project _ _ V.seen js rank word sorted
    (fun j mj => atRank j (List.mem_range.mp (perm.mem_iff.mp mj)))
  let us := js.map (fun j => [word j])
  let vs := (columns k).map (fun j => [plain j])
  have keys : (us.map key).Perm (vs.map key) := by
    have eq : key ∘ (fun j => [word j]) = key ∘ (fun j => [plain j]) := by
      funext j
      simp only [word,Function.comp_apply]
      split
      · rfl
      · exact single_key _
    unfold us vs
    rw [List.map_map,List.map_map,eq]
    exact (perm.trans (List.reverse_perm _).symm).map _
  have show' : Visible us.flatten (P.atState s).stack := by
    rw [show us = _ from (rfl : us = js.map (fun j => [word j])),flat_single js word]
    exact visible
  have len : vs.length = k := by simp [vs,columns]
  refine ⟨vs.length,Nat.le_of_eq len,us,vs,show',keys,rfl,?_,?_,?_⟩
  · unfold vs
    rw [flat_single _ plain]
    simp [columns]
  · have lay : vs.flatten = Batching.layout (fun _ => []) (order V.data i k) := by
      rw [as_list]
      unfold vs order
      rw [flat_single _ plain,List.map_map]
      rfl
    rw [lay]
    exact .next ne run .done
  · unfold vs
    rw [flat_single _ plain]
    simp [bandWords,plain]

theorem View.single (V : View (P := P) f s) (i : Nat) (m : i ∈ f.pool s.done)
    (distinct : ((List.range k).map (readRank (f.slot s.done) s.order i)).Nodup) :
    ∃ q, q ≤ rack k ∧ Boxes.Packet k V.out V.row (P.atState s).stack [i] q := by
  obtain ⟨q,le,p⟩ := V.one i m distinct
  have := Nat.le_mul_of_pos_right (k+1) (show 0 < 3^(2*k) from Nat.pow_pos (by decide))
  exact ⟨q,by unfold rack; omega,p.packet⟩

/-- Local data for the next singleton of a tail of length d. -/
structure Single (n k b d : Nat) (P Q : Layer) where
  count : Q.size = P.size + 1
  stage : Stage n P.size k
  rows : ∀ s ∈ P.states, (stage.pool s.done).Nodup ∧ (stage.pool s.done).length = d
  distinct : ∀ s ∈ P.states, ∀ i ∈ stage.pool s.done,
    ((List.range k).map (readRank (stage.slot s.done) s.order i)).Nodup
  presentation : ∀ s ∈ P.states, View (P := P) stage s
  decode : Snapshot → Nat → Snapshot × Nat
  realize : ∀ s, ∀ m : s ∈ P.states, ∀ x ∈ stage.pool s.done,
    let V := presentation s m
    (∃ q, q ≤ rack k ∧ Boxes.Packet k V.out V.row (P.atState s).stack [x] q) →
    ∃ t ∈ Q.states, ∃ i < 2^b, decode t i = (s,x) ∧
      V.plays [x] (Q.atState t).stack ∧
      (P.atState s).visits = (Q.atState t).visits + (V.row x).length ∧
      (P.atState s).cuts.Perm (openings V.out (V.row x) ++ (Q.atState t).cuts) ∧
      (P.atState s).made.Perm (internal V.out (V.row x) ++ (Q.atState t).made)

theorem Single.expand (F : Single n k b d P Q)
    (ss : List Snapshot) (sub : ss.Sublist P.states) :
    ss.length*d ≤ (reached P Q (rack k) ss).length*2^b := by
  apply Nat.le_trans _ (Nat.le_of_eq (Nat.one_mul _))
  apply decoder_count (sub.nodup P.distinct) F.decode
  intro s m
  have ms := sub.subset m
  obtain ⟨nd,len⟩ := F.rows s ms
  refine ⟨_,nd,by simp [len],?_⟩
  intro x hx
  have run := (F.presentation s ms).single _ hx (F.distinct s ms x hx)
  obtain ⟨t,mt,i,hi,recov,walk,v,cut,made⟩ := F.realize s ms x hx run
  have step : Transfer (P.atState s) (Q.atState t) (rack k) :=
    Transfer.of_walk walk (by simpa using v) (by simpa using cut) (by simpa using made)
  exact ⟨t,mem_reached.mpr ⟨mt,s,m,step⟩,i,hi,recov⟩

inductive Tail (n k b : Nat) : Nat → Layer → Layer → Prop
  | empty {P : Layer} : P.size ≤ n → Tail n k b 0 P P
  | more {d : Nat} {P T Q : Layer} : Single n k b (d+1) P T → Tail n k b d T Q → Tail n k b (d+1) P Q

theorem Tail.size (F : Tail n k b d P Q) : Q.size = P.size+d ∧ Q.size ≤ n := by
  induction F with
  | empty e => exact ⟨rfl,e⟩
  | more step _ ih => have := step.count; omega

theorem Tail.expand (F : Tail n k b d P Q)
    (ss : List Snapshot) (sub : ss.Sublist P.states) :
    ∃ zs : List Snapshot, zs.Sublist Q.states ∧ ss.length*fac d ≤ zs.length*(2^b)^d ∧
      ∀ t ∈ zs, ∃ s ∈ ss, Transfer (P.atState s) (Q.atState t) (d*rack k) := by
  induction F generalizing ss with
  | empty =>
    refine ⟨ss,sub,by simp [fac],?_⟩
    exact fun t mt => ⟨t,mt,by rw [Nat.zero_mul]; exact Transfer.stay _⟩
  | @more d P T Q step _ ih =>
    let ys := reached P T (rack k) ss
    have grow := step.expand ss sub
    obtain ⟨zs,ok,count,link⟩ := ih ys List.filter_sublist
    refine ⟨zs,ok,?_,?_⟩
    · calc
        ss.length * fac (d+1) = ss.length*(d+1)*fac d := by rw [fac,Nat.mul_assoc]
        _ ≤ ys.length * 2^b * fac d := Nat.mul_le_mul_right _ grow
        _ = ys.length * fac d * 2^b := Nat.mul_right_comm ..
        _ ≤ zs.length * (2^b)^d * 2^b := Nat.mul_le_mul_right _ count
        _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]
    · intro t mt
      obtain ⟨mid,m,left⟩ := link _ mt
      obtain ⟨_,s,ms,right⟩ := mem_reached.mp m
      rw [Nat.succ_mul,Nat.add_comm]
      exact ⟨s,ms,right.trans left⟩

/-- Each layer either consumes a full batch or finishes a type.
Indices are row count, packet allowance, tail count, density work. -/
inductive Agenda (n h R L b : Nat) :
    Layer → Layer → Nat → Nat → Nat → Nat → Prop
  | done {P : Layer} : Agenda n h R L b P P 0 0 0 0
  | batch {P T Q : Layer} {k r p t u : Nat}
      (active : 0 < k) (small : k ≤ R)
      (step : Full n (cutoff h R L) k (span h R) b P T)
      (rest : Agenda n h R L b T Q r p t u) :
      Agenda n h R L b P Q (span h R+r) (rack k+p) t (stageFee h R L b k+u)
  | finish {P T Q : Layer} {k d r p t u : Nat}
      (small : k ≤ R) (few : d < 2*(n/cutoff h R L+1))
      (step : Tail n k b d P T)
      (rest : Agenda n h R L b T Q r p t u) :
      Agenda n h R L b P Q (d+r) (d*rack k+p) (t+1) ((2+b)*n+u)

namespace Agenda

variable {r p t : Nat}

theorem bill (F : Agenda n h R L b P Q r p t u) : Bill n h R L r p t := by
  induction F with
  | done => exact .nil
  | batch _ small _ _ ih => exact .full small (Nat.le_refl _) ih
  | finish small few _ _ ih => exact .tail small few (Nat.le_refl _) ih

theorem work (F : Agenda n h R L b P Q r p t u) (hp : 0 < h) :
    u ≤ maximumFee h R L b * r + (2+b)*n*t := by
  induction F with
  | done => simp
  | batch _ small _ _ ih =>
    have e := Nat.le_trans (stage_le h L b small)
      (Nat.le_mul_of_pos_right _ (span_pos hp R))
    rw [Nat.mul_add]
    omega
  | finish _ _ _ _ ih =>
    rw [Nat.mul_add,Nat.mul_succ ((2+b)*n)]
    omega

theorem fits (F : Agenda n h R L b P Q r p t u) (hp : 0 < h)
    (rows : r ≤ n) (types : t ≤ L) : u ≤ ceilingIndex h R L b*n := by
  rw [ceilingIndex,Nat.add_mul,Nat.mul_right_comm (2+b)]
  exact Nat.le_trans (F.work hp)
    (Nat.add_le_add (Nat.mul_le_mul_left _ rows) (Nat.mul_le_mul_left _ types))

theorem propagate (F : Agenda n h R L b P Q r p t u) (hp : 0 < h)
    (big : start h R L b ≤ n) (room : w+u ≤ ceilingIndex h R L b*n)
    (ss : List Snapshot) (sub : ss.Sublist P.states) (large : Dense n w P.size ss.length) :
    ∃ zs : List Snapshot, zs.Sublist Q.states ∧ Dense n (w+u) Q.size zs.length ∧
      ∀ z ∈ zs, ∃ s ∈ ss, Transfer (P.atState s) (Q.atState z) p := by
  have hc := cutoff_pos hp R L
  have hn := Nat.lt_of_lt_of_le hc (Nat.max_le.mp big).1
  induction F generalizing w ss with
  | done =>
    exact ⟨ss,sub,large,fun z m => ⟨z,m,Transfer.stay _⟩⟩
  | @batch P T Q k r p t u active small step _ ih =>
    have need := uniform (w := w) hn big small (by omega)
    have next := step.propagate hc active (span_pos hp R) hn need ss sub large
    rw [← Nat.add_assoc] at room ⊢
    obtain ⟨zs,ok,count,link⟩ := ih room _ List.filter_sublist next
    refine ⟨zs,ok,count,?_⟩
    intro z mz
    obtain ⟨mid,m,last⟩ := link _ mz
    obtain ⟨_,s,ms,first⟩ := mem_reached.mp m
    exact ⟨s,ms,first.trans last⟩
  | @finish P T Q k d r p t u small few step _ ih =>
    obtain ⟨eq,bound⟩ := step.size
    obtain ⟨ys,sy,grow,prev⟩ := step.expand ss sub
    rw [eq] at bound
    have next : Dense n (w+(2+b)*n) T.size ys.length := eq.symm ▸ tail_step hn bound large grow
    rw [← Nat.add_assoc] at room ⊢
    obtain ⟨zs,ok,count,link⟩ := ih room ys sy next
    refine ⟨zs,ok,count,?_⟩
    intro z mz
    obtain ⟨mid,m,last⟩ := link _ mz
    obtain ⟨s,ms,first⟩ := prev _ m
    exact ⟨s,ms,first.trans last⟩

/-- Start with all signed orders, or any family satisfying the same
size lower bound. Restricting to reachable states at every stage
still leaves at least one complete execution within the budget. -/
theorem execute (F : Agenda n h R L b P Q r p t u) (hp : 0 < h)
    (big : start h R L b ≤ n) (rows : r ≤ n) (types : t ≤ L)
    (all : ordersCount P.size ≤ P.states.length) :
    Charges n h R L r p ∧ p ≤ n/h ∧
      ∃ s ∈ P.states, ∃ z ∈ Q.states, Transfer (P.atState s) (Q.atState z) p := by
  have pay : Charges n h R L r p := ⟨t,types,F.bill⟩
  have initial : Dense n 0 P.size P.states.length :=
    Nat.le_trans all (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
  obtain ⟨zs,ok,count,link⟩ := F.propagate hp big (by simpa using F.fits hp rows types)
    P.states (.refl _) initial
  have ne : zs ≠ [] := by
    intro e
    unfold Dense at count
    have := pos_orders Q.size
    simp [e] at count
    omega
  obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨s,ms,step⟩ := link _ m
  exact ⟨pay,pay.bound hp (Nat.max_le.mp big).1 rows,s,ms,z,ok.subset m,step⟩

theorem walk (F : Agenda n h R L b P Q r p t u) (hp : 0 < h)
    (big : start h R L b ≤ n) (rows : r ≤ n) (types : t ≤ L)
    (all : ordersCount P.size ≤ P.states.length)
    (terminal : ∀ z ∈ Q.states,
      (Q.atState z).visits = 0 ∧ (Q.atState z).cuts = [] ∧ (Q.atState z).made = []) :
    Charges n h R L r p ∧ p ≤ n/h ∧ ∃ s ∈ P.states, ∃ z ∈ Q.states,
      Walk (P.atState s).stack (Q.atState z).stack (P.atState s).visits p
        (P.atState s).cuts (P.atState s).made := by
  obtain ⟨charge,bound,s,ms,z,mz,step⟩ := F.execute hp big rows types all
  obtain ⟨v,e,f⟩ := terminal z mz
  exact ⟨charge,bound,s,ms,z,mz,step.finish v e f⟩

end Agenda

end BurntLimit.Runs
