import Dependencies
import Windows

/-!
Physical trial pools. The graph used for pruning is fixed by the signed
input and the reference display. The choices, phases and components in
this file are the same ones seen by the clock and schedule interfaces.
-/

namespace BurntLimit.Physical

open Phases Incidences Trimming Assembly

variable {xs ys : List Int} {disp : List Phase → Display}
  {n h W D M : Nat} {past : List Phase} {bad : Nat → Bool} {ps : List Piece}

/-- Data supplied before clocks or row programs are chosen. -/
structure Prepared (xs ys : List Int) (disp : List Phase → Display) (h : Nat)
    (past : List Phase) (bad : Nat → Bool) (ps : List Piece)
    (p : Pool xs.length h) : Prop where
  trace : Trace disp (requests xs ys) (size xs ys) h past
  phases : past.length ≤ 6*h
  stable : ready xs ys past (disp past) h bad
  partition : ps.flatten = sites xs ys past
  pieces_ok : ∀ a ∈ ps, legal (disp past) bad h a
  few : h*ps.length ≤ 22*size xs ys + h
  count : p.N = size xs ys
  pairs : p.F = countPairs past
  splits : p.splits = initialSplits xs ys
  order : p.pieces = pieces (disp past) ps
  blocked : p.blocked = bad
  graph : p.graph = Dependencies.physical xs ys past (disp past) ps
  distinct : p.pieces.flatten.Nodup
  trimmed : ∀ copies i, i ∈ p.trials copies →
    Admissible xs ys disp h past bad ps (p.kept copies i)
  components : Dependencies.Coherent xs ys past (disp past) ps →
    ∀ copies i, i ∈ p.trials copies → ∀ j, ∃ vs : List Nat,
      vs.length ≤ (h+2)^(h*h+h*h) * h ∧
      ∀ k, Connected (p.graph (p.kept copies i)) j k → k ∈ vs
  adjacent : ∀ i, i+1 < (sites xs ys past).length → ¬ h ∣ i+1 → ¬ h ∣ i+2 →
    normal (disp past) ((sites xs ys past)[i]?.getD []) →
    normal (disp past) ((sites xs ys past)[i+1]?.getD []) → Dependencies.Fit ps i 2

private theorem fit_pair {i : Nat} (t : Together ps i) : Dependencies.Fit ps i 2 := by
  obtain ⟨l,p,r,rfl,lo,up⟩ := t
  induction l generalizing i with
  | nil =>
    simp only [List.flatten_nil,List.length_nil,Nat.zero_add] at lo up
    rw [List.nil_append,Dependencies.Fit,if_pos (by omega)]
    exact up
  | cons a l ih =>
    rw [List.flatten_cons,List.length_append] at lo up
    rw [List.cons_append,Dependencies.Fit,if_neg (by omega)]
    exact ih (by omega) (by omega)

/-- For every display evolution, build a pool on the original words,
including the dependency graph and the pruned trials. Coherence is
needed only when invoking the component bound. -/
theorem prepare (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs)) (hp : 0 < h)
    (ordered : ∀ ps, Positioned (disp ps)) :
    ∃ past bad ps p, Prepared xs ys disp h past bad ps p := by
  obtain ⟨past,bad,ps,t,l,ok,flat,lg,ct,near,make⟩ :=
    prepare_input_adjacent v u ne labels hp ordered
  obtain ⟨p,pn,pf,sp,pp,pb,pg⟩ :=
    make (Dependencies.physical xs ys past (disp past) ps)
  have once : p.pieces.flatten.Nodup := by
    rw [pp,flatten_pieces,flat]
    exact (physical_tails v u labels t).symm.nodup (retained_nodup _ _ _)
  unfold Neighbors at near
  rw [flat] at near
  refine ⟨past,bad,ps,p,t,l,ok,flat,lg,ct,pn,pf,sp,pp,pb,pg,once,?_,?_,
    fun i hi a b na nb => fit_pair (near i hi a b na nb)⟩
  · intro copies i hi
    exact all_trials v u ne labels t l ok flat lg ct p pp pb hi
  intro c copies i hi j
  have pick := choice_mem p hi
  have nd := ((picks_sublist pick).trans List.filter_sublist).nodup once
  rw [pp,pb] at pick
  have before := admissible v u ne labels t l ok flat lg ct pick (.refl _)
  unfold Pool.kept Trimming.keep
  rw [pg,pn]
  exact Dependencies.physical_components v u labels before (ordered _) hp c nd
    (p.choice copies i).2 j

variable {p : Pool xs.length h} {copies : Nat}

/-- The budget used by the plans at a given clock outcome. -/
def budget (clock : Assembly.Clocks p copies W D M) (i : Nat) :=
  W * (xs.length / h + clock.loss i + delta clock.cells i)

/-- The chosen index simultaneously satisfies the weighted estimate,
the input-incidence conditions and (given coherence) the component
bound. All statements use the same recomputed graph. -/
structure Good (disp : List Phase → Display) (ys : List Int) (past : List Phase)
    (bad : Nat → Bool) (ps : List Piece) (clock : Assembly.Clocks p copies W D M)
    (i : Nat) : Prop where
  mem : i ∈ p.trials copies
  cost : p.N + 8 * budget clock i ≤
    2 * ((p.kept copies i).length + p.F) + allowance W * (xs.length/h)
  contacts : Admissible xs ys disp h past bad ps (p.kept copies i)
  small : Dependencies.Coherent xs ys past (disp past) ps →
    ∀ j, ∃ vs : List Nat, vs.length ≤ (h+2)^(h*h+h*h) * h ∧
      ∀ k, Connected (p.graph (p.kept copies i)) j k → k ∈ vs

theorem Prepared.choose (q : Prepared xs ys disp h past bad ps p)
    (clock : Assembly.Clocks p copies W D M) (hp : 0 < h) (pos : 0 < copies)
    (hn : h ≤ xs.length) (large : fluctuationThreshold h M D ≤ xs.length) :
    ∃ i, Good disp ys past bad ps clock i := by
  obtain ⟨i,hi,cost⟩ := selected (ensemble hp pos clock) hp hn large
  rw [Nat.mul_assoc 8] at cost
  exact ⟨i,hi,cost,q.trimmed copies i hi,fun c => q.components c copies i hi⟩

/-- Only one trial needs physical schedules. -/
theorem Good.sort {clock : Assembly.Clocks p copies W D M} {i : Nat}
    (q : Good disp ys past bad ps clock i)
    (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (plan : Install xs ys clock.cells i ((p.kept copies i).length + p.F) p.N
      (budget clock i)) :
    ∃ m, Path xs ys m ∧ 2*m ≤ 3*xs.length + allowance W * (xs.length/h) := by
  obtain ⟨m,path,cost⟩ := plan.input.sort plan.goal v u labels plan.enough
  have := p.contracted
  have := plan.visits
  have := q.cost
  exact ⟨m,path,by omega⟩

/-- The geometric construction. The first display is the
computed reference. Later displays can depend on all earlier phases.
The schedules are required only on outcomes passing the weighted test. -/
def Closing (xs ys : List Int) (h W D M : Nat) : Prop :=
  ∃ later : List Phase → Display, (∀ ps, ps ≠ [] → Positioned (later ps)) ∧
    let ds := evolve xs ys later
    ∀ past bad ps p, Prepared xs ys ds h past bad ps p →
      ∃ copies, 0 < copies ∧ ∃ clock : Assembly.Clocks p copies W D M,
        ∀ i, Good ds ys past bad ps clock i →
          Nonempty (Install xs ys clock.cells i ((p.kept copies i).length + p.F)
            p.N (budget clock i))

theorem Closing.route (close : Closing xs ys h W D M)
    (v : Valid xs) (u : Valid ys) (ne : ys ≠ [])
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (hp : 0 < h) (hn : h ≤ xs.length) (large : fluctuationThreshold h M D ≤ xs.length) :
    ∃ m, Path xs ys m ∧ 2*m ≤ 3*xs.length + allowance W * (xs.length/h) := by
  obtain ⟨later,ord,supply⟩ := close
  obtain ⟨past,bad,ps,p,q⟩ := prepare v u ne labels hp (evolve_order xs ys ord)
  obtain ⟨copies,pos,clock,finish⟩ := supply past bad ps p q
  obtain ⟨i,good⟩ := q.choose clock hp pos hn large
  obtain ⟨plan⟩ := finish i good
  exact good.sort v u labels plan

/-- Only instances failing both direct tests require the construction.
W is uniform in h. D, M and the starting size may grow with h. -/
def Geometry : Prop :=
  ∃ W : Nat, ∀ h : Nat, 4 ≤ h → ∃ D M start : Nat, ∀ n : Nat, start ≤ n →
    ∀ xs : List Int, (xs.map Int.natAbs).Perm (List.range' 1 n) →
      commonCount xs (sorted n) + 3*n/4 < n →
      commonCount xs (negative n) + n/h < n →
      Closing xs (sorted n) h W D M

/-- The two direct tests and the passage to the diameter are common to
all ways of constructing the remaining sorting routes. -/
def Routes : Prop :=
  ∃ W : Nat, ∀ h : Nat, 4 ≤ h → ∃ D M start : Nat, ∀ n : Nat, start ≤ n →
    ∀ xs : List Int, (xs.map Int.natAbs).Perm (List.range' 1 n) →
      commonCount xs (sorted n) + 3*n/4 < n →
      commonCount xs (negative n) + n/h < n →
      Valid xs → Valid (sorted n) → sorted n ≠ [] →
      (xs.map Int.natAbs).Perm ((sorted n).map Int.natAbs) →
      h ≤ xs.length → fluctuationThreshold h M D ≤ xs.length →
      ∃ m, Path xs (sorted n) m ∧ 2*m ≤ 3*xs.length + allowance W * (xs.length/h)

theorem upper_of_routes (build : Routes) : Upper diameter := by
  obtain ⟨W,build⟩ := build
  refine ⟨max 25 (allowance W),?_⟩
  intro h hh
  obtain ⟨D,M,start,close⟩ := build h hh
  refine ⟨fun _ => 0, fun k _ => ⟨0,by simp⟩,
    max (max h start) (fluctuationThreshold h M D),?_⟩
  intro n hn
  have hp : 0 < h := by omega
  have point : 2 * diameter n ≤ 3*n + max 25 (allowance W) * (n/h) := by
    refine diameter_mul_le n 2 _ (by decide) ?_
    intro xs perm
    by_cases easy : n ≤ commonCount xs (sorted n) + 3*n/4 ∨ n ≤ commonCount xs (negative n) + n/h
    · obtain ⟨m,path,le⟩ := direct_bound (direct_of_contacts perm easy) hp (by omega)
      have := Nat.mul_le_mul_right (n/h) (Nat.le_max_left 25 (allowance W))
      exact ⟨m,path,by omega⟩
    have lab : ((sorted n).map Int.natAbs).Perm (List.range' 1 n) := by
      simp [sorted,List.map_map,Function.comp_def]
    have len : xs.length = n := by simpa using perm.length_eq
    have ne : sorted n ≠ [] := by
      intro eq
      have l := lab.length_eq
      simp [eq] at l
      omega
    obtain ⟨m,path,le⟩ := close n (by omega) xs perm (by omega) (by omega)
      (valid_of_labels perm) (valid_of_labels lab) ne (perm.trans lab.symm)
      (by omega) (by omega)
    rw [len] at le
    have := Nat.mul_le_mul_right (n/h) (Nat.le_max_right 25 (allowance W))
    exact ⟨m,path,by omega⟩
  have scale := Nat.mul_le_mul_left h point
  rw [Nat.mul_add, Nat.mul_left_comm h (max 25 (allowance W))] at scale
  have rem := Nat.mul_le_mul_left (max 25 (allowance W)) (Nat.mul_div_le n h)
  omega

theorem upper_of_geometry (build : Geometry) : Upper diameter := by
  apply upper_of_routes
  obtain ⟨W,build⟩ := build
  refine ⟨W,?_⟩
  intro h hh
  obtain ⟨D,M,start,close⟩ := build h hh
  refine ⟨D,M,start,?_⟩
  intro n hn xs perm a b v u ne labels
  exact (close n hn xs perm a b).route v u ne labels (by omega)

theorem limit_of_geometry (build : Geometry) : TendsToThreeHalves diameter :=
  limit_of_upper diameter sufficient_diameter (upper_of_geometry build)

end BurntLimit.Physical
