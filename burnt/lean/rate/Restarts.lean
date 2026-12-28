import rate.Subrounds
import rate.Patterns

/-!
The loss of density in one large group. Instead of summing logarithms
of reciprocal pool sizes, use the integer potential
   (loss + reserve) × remaining ^ power.
Each full batch decreases the potential. At a tail its first factor
can at most double. This keeps the grid bound uniform at every step.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Boxes Completions Runs

variable {P Q U : Layer} {n k r a m q b d g x y j h : Nat} {ss : List Snapshot}

def power (r : Nat) := 1 + 32*r
def reserve (g r a : Nat) := 1 + bits r a (rack r) + (g+1+r*(1+2*coefficient r a)) +
    (g+3+bits r 1 r)

theorem reserve_pos (g r a : Nat) : 0 < reserve g r a := by unfold reserve; omega

private theorem log_cost_bound (m2 : 2 ≤ m) (mk : m ≤ k) (sk : k ≤ x) :
    m*logCost k m d ≤ 16*(d+x) := by
  let v := (d+3*k+1)/(m/2)
  have div : m/2*v ≤ d+3*k+1 := Nat.mul_div_le _ _
  have bound : m*v ≤ 3*(m/2*v) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  change m*(v+1) ≤ _
  rw [Nat.mul_succ]
  omega

private theorem increase_loss (m2 : 2 ≤ m) (mk : m ≤ k) (ha : 0 < a) :
    m*(nextCost k r a m d g + k*reserve g r a) ≤
      (m+power r*a)*(d+k*reserve g r a) := by
  let z := d+k*reserve g r a
  let v := 1 + bits r a (rack r)
  let t := g+1+r*(1+2*coefficient r a)
  have small : m*(v+a*t) ≤ a*z := by
    have le : v+a*t ≤ a*reserve g r a := by
      have step := Nat.le_mul_of_pos_left v ha
      change v+a*t ≤ a*(v+t+(g+3+bits r 1 r))
      rw [Nat.mul_add a (v+t),Nat.mul_add a v]
      omega
    exact Nat.le_trans (Nat.mul_le_mul mk le) (by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  have large := log_cost_bound (d := d) m2 mk
    (Nat.le_mul_of_pos_right _ (reserve_pos g r a))
  have lp : m*(a*(2*r*logCost k m d)) ≤ 32*r*a*z := by
    calc
      _ = a*(2*r)*(m*logCost k m d) := by ac_rfl
      _ ≤ a*(2*r)*(16*z) := Nat.mul_le_mul_left _ large
      _ = _ := by grind
  have split : nextCost k r a m d g + k*reserve g r a =
      z + (v+a*t) + a*(2*r*logCost k m d) := by
    unfold nextCost z v t widthPower
    grind
  rw [split,Nat.mul_add,Nat.mul_add,Nat.add_mul]
  change _ ≤ m*z + power r*a*z
  rw [power,Nat.add_mul,Nat.one_mul,Nat.add_mul]
  omega

private theorem bernoulli (ha : a ≤ m) (p : Nat) :
    (m+p*a)*(m-a)^p ≤ m*m^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have step : (m+(p+1)*a)*(m-a) ≤ m*(m+p*a) := by
      rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_mul,Nat.mul_comm a,
        Nat.mul_comm m (m+p*a)]
      have le := Nat.mul_le_mul_right a (show m-a ≤ m+p*a by omega)
      have eq := Nat.mul_add (m+p*a) (m-a) a
      rw [Nat.sub_add_cancel ha] at eq
      omega
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_left_comm m (m^p)]
    calc
      _ = (m+(p+1)*a)*(m-a)*(m-a)^p := by ac_rfl
      _ ≤ m*(m+p*a)*(m-a)^p := Nat.mul_le_mul_right _ step
      _ ≤ m*(m*m^p) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

theorem shrink (m2 : 2 ≤ m) (mk : m ≤ k) (ha : 0 < a) (am : a ≤ m) :
    (nextCost k r a m d g+k*reserve g r a)*(m-a)^power r ≤
      (d+k*reserve g r a)*m^power r := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (increase_loss m2 mk ha))
  rw [Nat.mul_right_comm,Nat.mul_left_comm m]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (bernoulli am _)) (Nat.le_of_eq (by ac_rfl))

def rounds (h : Nat) := h*h
def period (h : Nat) := h*rounds h
def amp (h r : Nat) := (2*period h)^power r
def factorAt (h r a g j : Nat) := reserve g r a * (2*amp h r)^j
def overhead (h r a g : Nat) := factorAt h r a g (rounds h)

/-- The hypothesis on the grid side is needed before each full batch.
It only depends on the parameters fixed at the start of the group. -/
def gridCap (h r a g : Nat) :=
  1 + r*(1 + 2*(coefficient r a + period h*(16*(overhead h r a g + 1))))

structure Room (n k h r a g : Nat) : Prop where
  positive : 2 ≤ h
  arity : 0 < r
  short : r ≤ 2*h
  copies : 2 ≤ a
  capacity : rack r ≤ a
  ratio : 8*n*period h ≤ k*2^g
  large : 2*a*period h ≤ k
  grid : 2^gridCap h r a g * period h ≤ k

namespace Room

variable (R : Room n k h r a g)
include R

theorem period_pos : 0 < period h := by
  have p := R.positive
  exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))

theorem k_pos : 0 < k := Nat.lt_of_lt_of_le
  (Nat.mul_pos (Nat.mul_pos (by decide) (by have := R.copies;omega)) R.period_pos) R.large

theorem amp_pos : 0 < amp h r := Nat.pow_pos (Nat.mul_pos (by decide) R.period_pos)

theorem tailRatio : n ≤ k*2^g :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))
    (Nat.le_trans (Nat.le_mul_of_pos_right _ R.period_pos) R.ratio)

theorem small_tail (ht : m*period h ≤ k) : 2*m ≤ k := by
  have hh := R.positive
  have pp := Nat.le_mul_of_pos_right h (Nat.mul_pos (by omega : 0 < h) (by omega : 0 < h))
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left m (by unfold period rounds;omega)) ht

theorem fit (full : k < m*period h) : 2*a ≤ m ∧ k ≤ (m-a)*(2*period h) := by
  have le : 2*a ≤ m :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans R.large (Nat.le_of_lt full)) R.period_pos
  refine ⟨le,?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.le_of_lt full) (Nat.mul_le_mul_right _ (by omega))

theorem fits (full : k < m*period h) (few : m ≤ k)
    (bound : d ≤ k*overhead h r a g) : 2^(widthPower k r a m d) ≤ m := by
  have fits := (R.fit full).1
  have copies := R.copies
  have lg : logCost k m d ≤ period h*(16*(overhead h r a g+1)) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m)
    apply Nat.le_trans (log_cost_bound (by omega) few (Nat.le_refl k))
    calc
      _ ≤ 16*(k*overhead h r a g+k) := Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _)
      _ = k*(16*(overhead h r a g+1)) := by rw [Nat.mul_left_comm k,Nat.mul_succ]
      _ ≤ m*period h*(16*(overhead h r a g+1)) := Nat.mul_le_mul_right _ (Nat.le_of_lt full)
      _ = _ := Nat.mul_assoc ..
  have le : widthPower k r a m d ≤ gridCap h r a g :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_left lg _)) _)) _
  apply Nat.le_of_mul_le_mul_right _ R.period_pos
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))
    (Nat.le_trans R.grid (Nat.le_of_lt full))

theorem bound_next (lt : j < rounds h) :
    factorAt h r a g j * amp h r ≤ overhead h r a g := by
  have grow := Nat.pow_le_pow_right (Nat.mul_pos (by decide : 0 < 2) R.amp_pos) lt
  rw [Nat.pow_succ] at grow
  apply Nat.le_trans _ (Nat.mul_le_mul_left (reserve g r a) grow)
  rw [factorAt,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

end Room

/-- The subround input is local. For each candidate ordering the
corresponding row presentations must be registered at the next layer. -/
inductive Round (n k h r a : Nat) : Nat → Layer → Layer → Prop
  | tail {m : Nat} {P Q : Layer} :
      m*period h ≤ k → Sweep n k r m P Q → Round n k h r a m P Q
  | batch {m : Nat} {P U Q : Layer} :
      k < m*period h → (G : Gate n k r m a (rack r) P U) →
      (∀ s ∈ P.states, Ranked G.stage m s) →
      Round n k h r a (m-a) U Q → Round n k h r a m P Q

theorem RouteFamily.trans {u v : Nat} {ts zs : List Snapshot}
    (l : RouteFamily P U ss ts u) (r : RouteFamily U Q ts zs v) :
    RouteFamily P Q ss zs (u+v) := by
  intro t mt
  obtain ⟨mid,hm,act⟩ := r t mt
  obtain ⟨s,ms,prev⟩ := l mid hm
  exact ⟨s,ms,prev.trans act⟩

def Allows (k h r a g j m d : Nat) : Prop :=
  let v := d+k*reserve g r a
  let L := k*factorAt h r a g j
  v ≤ L*amp h r ∧ v*m^power r ≤ L*k^power r

theorem allows_start (R : Room n k h r a g) (few : m ≤ k)
    (ready : d+k*reserve g r a ≤ k*factorAt h r a g j) :
    Allows k h r a g j m d :=
  ⟨Nat.le_trans ready (Nat.le_mul_of_pos_right _ R.amp_pos),
   Nat.mul_le_mul ready (Nat.pow_le_pow_left few _)⟩

theorem allows_next (R : Room n k h r a g) (few : m ≤ k)
    (full : k < m*period h) (bound : Allows k h r a g j m d) :
    Allows k h r a g j (m-a) (nextCost k r a m d g) := by
  obtain ⟨size,scaled⟩ := R.fit full
  have ha := R.copies
  have smaller := Nat.le_trans (shrink (by omega) few (by omega : 0 < a) (by omega)) bound.2
  refine ⟨?_,smaller⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (m-a)^power r from Nat.pow_pos (by omega))
  apply Nat.le_trans smaller
  rw [Nat.mul_assoc (k*factorAt h r a g j),amp,← Nat.mul_pow,Nat.mul_comm (2*period h)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scaled _)

theorem allows_end (bound : Allows k h r a g j m d) :
    (d+tailPrice g r k)+k*reserve g r a ≤ k*factorAt h r a g (j+1) := by
  have tail : tailPrice g r k ≤ k*reserve g r a := Nat.mul_le_mul_left _
    (by unfold reserve; omega)
  have change : k*factorAt h r a g (j+1) = 2*(k*factorAt h r a g j*amp h r) := by
    rw [factorAt,factorAt,Nat.pow_succ];ac_rfl
  rw [change]
  have paid := bound.1
  omega

theorem Gate.run (G : Gate n k r m a (rack r) P Q)
    (rank : ∀ s ∈ P.states, Ranked G.stage m s)
    (R : Room n k h r a g) (few : m ≤ k) (full : k < m*period h)
    (bound : Allows k h r a g j m d) (time : j < rounds h)
    (sub : ss.Sublist P.states) (dense : DenseAt d P.size ss.length) :
    ∃ ys : List Snapshot, ys.Sublist Q.states ∧
      DenseAt (nextCost k r a m d g) Q.size ys.length ∧ RouteFamily P Q ss ys (rack r) := by
  let B := side k r a m d
  let w := widthPower k r a m d
  have fit : 2^w ≤ m := R.fits full few (by
    have := bound.1
    have z := Nat.mul_le_mul_left k (R.bound_next time)
    rw [← Nat.mul_assoc] at z
    omega)
  have size := (R.fit full).1
  have copies := R.copies
  have large : widthBins r B ≤ m := by rw [width_eq];exact fit
  obtain ⟨ys,sy,long,works⟩ := many G.stage R.arity few (by omega) large (Nat.le_refl B)
    (sub.nodup P.distinct) (fun s m => rank s (sub.subset m)) dense
  let zs := reached P Q (rack r) ys
  have grow : ys.length*(m/widthBins r B)^a ≤ zs.length*2^bits r a (rack r) := by
    apply G.grow (sy.trans sub)
    intro s ms
    have inP := sub.subset (sy.subset ms)
    let V := G.view s inP
    have pos : 0 < widthBins r B := by rw [width_eq]; exact Nat.one_le_two_pow
    obtain ⟨cs,nd,num,ok⟩ := packets R.arity copies (Nat.div_pos large pos)
      V.out V.row V.data V.pieces _ V.seen (readRank (G.stage.slot s.done) s.order) V.face
      (rankBin P.size (B^2)) (bin_ordered P.size (B^2)) _
      (G.pool _ inP).1 V.ready (show 0 < B from Nat.one_le_two_pow) (works _ ms)
    refine ⟨cs,nd,Nat.le_of_eq num.symm,?_⟩
    intro xs mx
    obtain ⟨len,distinct,pool,act⟩ := ok xs mx
    refine ⟨len,distinct,pool,?_⟩
    rw [← (G.fixed _ inP).1,← (G.fixed _ inP).2]
    exact act
  have ratio : 8*n ≤ m*2^g := by
    apply Nat.le_of_mul_le_mul_right _ R.period_pos
    exact Nat.le_trans R.ratio (by rw [Nat.mul_right_comm m]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt full))
  have sz := G.size
  rw [G.count] at sz
  refine ⟨zs,List.filter_sublist,?_,?_⟩
  · rw [G.count]
    apply full_density dense sz ratio fit
    rw [width_eq] at grow
    apply Nat.le_trans (Nat.mul_le_mul_right _ long)
    rw [Nat.mul_assoc,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ grow
  · intro t mt
    obtain ⟨_,s,ms,step⟩ := mem_reached.mp mt
    exact ⟨s,sy.subset ms,step⟩

theorem Round.run (plan : Round n k h r a m P Q)
    (R : Room n k h r a g) (few : m ≤ k) (time : j < rounds h)
    (sub : ss.Sublist P.states) (dense : DenseAt d P.size ss.length)
    (bound : Allows k h r a g j m d) :
    ∃ (ys : List Snapshot) (loss q : Nat), ys.Sublist Q.states ∧
      DenseAt loss Q.size ys.length ∧ RouteFamily P Q ss ys q ∧
      loss+k*reserve g r a ≤ k*factorAt h r a g (j+1) ∧
      q*period h ≤ m*period h + k*r := by
  induction plan generalizing ss d with
  | @tail m P Q ht tail =>
    obtain ⟨ys,sy,rich,walk⟩ := tail.run sub dense (R.small_tail ht) R.tailRatio
    refine ⟨ys,_,_,sy,rich,walk,allows_end bound,?_⟩
    rw [Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right _ ht) (Nat.le_add_left _ _)
  | @batch m P U Q full G rank _ ih =>
    obtain ⟨ys,sy,rich,walk⟩ := G.run rank R few full bound time sub dense
    obtain ⟨zs,loss,q,sz,more,rest,low,pay⟩ :=
      ih (by omega) sy rich (allows_next R few full bound)
    refine ⟨zs,loss,_,sz,more,walk.trans rest,low,?_⟩
    have cap := Nat.mul_le_mul_right (period h) R.capacity
    have fit := (R.fit full).1
    rw [Nat.add_mul]
    rw [Nat.sub_mul] at pay
    have := Nat.mul_le_mul_right (period h) (by omega : a ≤ m)
    omega

/-- Split k rows into at most h² subrounds. The input describes
candidate layers, without prescribing any trajectory. -/
inductive Session (n k h r a : Nat) : Nat → Nat → Layer → Layer → Prop
  | nil {P : Layer} : Session n k h r a 0 0 P P
  | cons {t m l : Nat} {P U Q : Layer} :
      Round n k h r a m P U → Session n k h r a t l U Q →
      Session n k h r a (t+1) (m+l) P Q

variable {t : Nat}

theorem Session.run (s : Session n k h r a t m P Q)
    (R : Room n k h r a g) (few : m ≤ k) (time : j+t ≤ rounds h)
    (sub : ss.Sublist P.states) (dense : DenseAt d P.size ss.length)
    (bound : d+k*reserve g r a ≤ k*factorAt h r a g j) :
    ∃ (ys : List Snapshot) (loss q : Nat), ys.Sublist Q.states ∧
      DenseAt loss Q.size ys.length ∧ RouteFamily P Q ss ys q ∧
      loss+k*reserve g r a ≤ k*factorAt h r a g (j+t) ∧
      q*period h ≤ m*period h + t*(k*r) := by
  induction s generalizing ss d j with
  | nil =>
    refine ⟨ss,d,0,sub,dense,?_,bound,by simp⟩
    exact fun z h => ⟨_,h,Transfer.stay _⟩
  | @cons t m l P U Q step _ ih =>
    obtain ⟨ys,_,_,sy,rich,walk,lo,price⟩ := step.run R (by omega) (by omega : j < rounds h)
      sub dense (allows_start R (by omega) bound)
    obtain ⟨zs,loss,q,sz,more,rest,low,pay⟩ := ih (by omega) (by omega : j+1+t ≤ rounds h) sy rich lo
    refine ⟨zs,loss,_,sz,more,walk.trans rest,?_,?_⟩
    · rwa [show j+(t+1) = j+1+t by omega]
    · rw [Nat.add_mul,Nat.add_mul,Nat.succ_mul]
      omega

/-- At the end of one group there is a large family of signed orders
reachable with at most three packet charges per row. -/
theorem Session.complete (s : Session n k h r a t k P Q)
    (R : Room n k h r a g) (time : t ≤ rounds h)
    (all : ordersCount P.size ≤ P.states.length) :
    ∃ (ys : List Snapshot) (q : Nat), ys.Sublist Q.states ∧
      DenseAt (k*overhead h r a g) Q.size ys.length ∧ RouteFamily P Q P.states ys q ∧
      q ≤ 3*k := by
  have large : DenseAt 0 P.size P.states.length := by simpa [DenseAt] using all
  have start : 0+k*reserve g r a ≤ k*factorAt h r a g 0 := by simp [factorAt]
  obtain ⟨ys,loss,q,sy,rich,walk,low,pay⟩ := s.run R (Nat.le_refl _) (by simpa using time :
    0+t ≤ rounds h) (List.Sublist.refl _) large start
  have grow := Nat.mul_le_mul_left (reserve g r a) (Nat.pow_le_pow_right
    (Nat.mul_pos (by decide : 0 < 2) R.amp_pos) time)
  rw [Nat.zero_add] at low
  have le : loss ≤ k*overhead h r a g := Nat.le_trans (Nat.le_trans
    (Nat.le_add_right _ _) low) (Nat.mul_le_mul_left k grow)
  refine ⟨ys,q,sy,Nat.le_trans rich (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)),
    walk,?_⟩
  apply Nat.le_of_mul_le_mul_right _ R.period_pos
  have extra := Nat.mul_le_mul time (Nat.mul_le_mul_left k R.short)
  rw [show rounds h*(k*(2*h)) = 2*(k*period h) by unfold period; ac_rfl] at extra
  rw [Nat.mul_assoc]
  omega

end BurntLimit.Rate
