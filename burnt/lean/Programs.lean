import Batching
import Ledger
import Bridge

/-!
Symbolic executions for both stacks. Unlike a Path, a Program works on
a list of still visible bands and specifies no intermediate stack.
It can alternate projected rows with arbitrary signed regroupings.
The budget charges for each packet at each regrouping.
-/

namespace BurntLimit

open Batching Ledger Centers.Projection

/-- Indices are visible bands, visits, packet count, cuts and contacts.
A redraw forgets information, e.g. by splitting a band into subwords.
A visit can use several linked marks on the same band. -/
inductive Program : List Word → Nat → Nat → Edges → Edges → Prop
  | done {u} : Program u 0 0 [] []
  | redraw {u v a k c m}
      (weaken : ∀ s, Visible u s → Visible v s)
      (rest : Program v a k c m) : Program u a k c m
  | pack {us vs : List (List Word)} {a k c m}
      (perm : (us.map key).Perm (vs.map key))
      (rest : Program vs.flatten a k c m) :
      Program us.flatten a (vs.length + k) c m
  | row {bs : List Band} {f : Nat → List Word} {w : Word} {q : Tape}
      {out : Int → Int} {a k c m}
      (ne : w ≠ []) (r : Run out w (display bs) q)
      (rest : Program ((gaps q).flatMap (units f)) a k c m) :
      Program (layout f bs) (w.length + a) k (openings out w ++ c) (internal out w ++ m)

variable {u : List Word} {a k : Nat} {c m wanted lost : Edges} {xs ys : Word}

theorem Program.ofBatch {out : Int → Int} {rows : List Word} (p : Batch out u rows) :
    Program u rows.flatten.length 0 (rows.flatMap (openings out)) (rows.flatMap (internal out)) := by
  induction p with
  | done => exact .done
  | next ne r _ ih =>
    rw [List.flatten_cons,List.length_append,List.flatMap_cons,List.flatMap_cons]
    exact .row ne r ih

/-- Each paid setup can destroy at most one physical bond per flip.
Neither the number of rows nor the lengths of hidden words affects the
number of extra flips. -/
theorem Program.execute (p : Program u a k c m) (showing : Visible u xs) :
    ∃ (dst : Word) (t : Nat) (damage extra : Edges), Path xs dst (a+t) ∧
      t ≤ 2*k ∧ damage.length ≤ 2*t ∧
      (bonds dst ++ c ++ damage).Perm (bonds xs ++ m ++ extra) := by
  induction p generalizing xs with
  | done => exact ⟨xs,0,[],[],.done _,by simp,by simp,.refl _⟩
  | redraw weaken _ ih => exact ih (weaken _ showing)
  | @pack us vs a k c m perm _ ih =>
    obtain ⟨mid,i,first,cost,vis⟩ := prepare showing perm
    obtain ⟨l,r,eq,le,changed⟩ := bond_loss first
    obtain ⟨dst,t,d,e,rest,ct,cd,h⟩ := ih vis
    refine ⟨dst,i+t,l++d,r++e,?_,by omega,by rw [List.length_append]; omega,?_⟩
    · rw [show a+(i+t) = i+(a+t) by omega]
      exact first.trans rest
    · apply List.perm_iff_count.mpr
      intro z
      have h₀ := List.perm_iff_count.mp changed z
      have h₁ := List.perm_iff_count.mp h z
      simp only [List.count_append] at h₀ h₁ ⊢
      omega
  | @row bs f w q out a k c m ne r _ ih =>
    obtain ⟨g,eq,vis⟩ := fill_display f bs showing
    have first := r.path (wordAt_turn g)
    obtain ⟨l,_,step⟩ := r.ledger ne (wordAt_turn g)
    rw [eq] at step first
    obtain ⟨dst,t,d,e,rest,ct,cd,h⟩ := ih (see_gaps f g vis q)
    refine ⟨dst,t,d,l++e,by rw [Nat.add_assoc]; exact first.trans rest,ct,cd,?_⟩
    apply List.perm_iff_count.mpr
    intro z
    have h₀ := List.perm_iff_count.mp step z
    have h₁ := List.perm_iff_count.mp h z
    simp only [List.count_append] at h₀ h₁ ⊢
    omega

/-- An installation plan promises a collection of signed contacts up to
a list of failures. Every field concerns the input and symbolic data only. -/
structure Sheet (src : Word) (target : Edges) where
  bands : List Word
  visits : Nat
  packets : Nat
  cuts : Edges
  made : Edges
  misses : Edges
  visible : Visible bands src
  schedule : Program bands visits packets cuts made
  supply : Supplies src cuts made target misses

def Sheet.time (s : Sheet xs wanted) := s.visits + 2*s.packets
def Sheet.loss (s : Sheet xs wanted) := s.misses.length + 4*s.packets

theorem Sheet.walk (s : Sheet xs wanted) :
    ∃ (dst : Word) (t : Nat) (d e : Edges), Path xs dst t ∧ t ≤ s.time ∧
      d.length ≤ s.loss ∧ (bonds dst ++ d).Perm (wanted ++ e) := by
  obtain ⟨dst,t,d,e,p,cost,damage,run⟩ := s.schedule.execute s.visible
  obtain ⟨rest,h⟩ := s.supply
  refine ⟨dst,_,d++s.misses,rest++e,p,by unfold time; omega,?_,?_⟩
  · rw [List.length_append]
    unfold loss
    omega
  · apply List.perm_iff_count.mpr
    intro z
    have h₀ := List.perm_iff_count.mp run z
    have h₁ := List.perm_iff_count.mp h z
    simp only [List.count_append] at h₀ h₁ ⊢
    omega

/-- Two symbolic schedules yield two physical walks and at most k
remaining pieces. Each count includes both orientations of a bond. -/
theorem Sheet.pair (p : Sheet xs wanted) (q : Sheet ys wanted)
    (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (size : 2*xs.length + p.loss + q.loss ≤ wanted.length + 2*k) :
    ∃ (l r : Word) (i j : Nat), Path xs l i ∧ Path ys r j ∧ Shared l r k ∧
      i + j ≤ p.time + q.time := by
  obtain ⟨l,i,dl,el,left,it,il,lh⟩ := p.walk
  obtain ⟨r,j,dr,er,right,jt,jl,rh⟩ := q.walk
  exact ⟨l,r,i,j,left,right,finish v u labels left right lh rh (by omega),by omega⟩

theorem Sheet.sort (p : Sheet xs wanted) (q : Sheet ys wanted)
    (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (size : 2*xs.length + p.loss + q.loss ≤ wanted.length + 2*k) :
    ∃ m, Path xs ys m ∧ m ≤ p.time + q.time + 2*k := by
  obtain ⟨l,r,i,j,left,right,h,time⟩ := p.pair q v u labels size
  obtain ⟨t,path,le⟩ := h.route
  exact ⟨_,(left.trans path).trans right.reverse,by omega⟩

variable {n h W D M : Nat}

/-- All checks concern the initial words, projected rows, packet counts
and planned contact multisets. No endpoint partition or Path is supplied. -/
def Ensemble.Planned (e : Ensemble n h W D M) (xs ys : Word) : Prop :=
  ∀ x ∈ e.trials, ∃ (target : Edges) (p : Sheet xs target) (q : Sheet ys target),
    p.time + q.time + (e.kept x).length + e.F ≤
      2 * e.N + W * (n / h + e.loss x + delta e.cells x) ∧
    2 * xs.length + p.loss + q.loss ≤
      target.length + 2 * (W * (n / h + e.loss x + delta e.cells x))

theorem Ensemble.executes_of_planned (e : Ensemble n h W D M)
    (v : Valid xs) (u : Valid ys)
    (labels : (xs.map Int.natAbs).Perm (ys.map Int.natAbs))
    (plans : e.Planned xs ys) : e.Executes xs ys := by
  intro x hx
  obtain ⟨_,p,q,budget,size⟩ := plans x hx
  obtain ⟨l,r,i,j,left,right,⟨ps,qs,rfl,rfl,perm,bound⟩,le⟩ := p.pair q v u labels size
  exact ⟨ps,qs,i,j,left,right,perm,by omega,bound⟩

/-- Two directly decidable tests for the cases needing no schedules. -/
theorem direct_of_contacts (labels : (xs.map Int.natAbs).Perm (List.range' 1 n))
    (enough : n ≤ commonCount xs (sorted n) + 3*n/4 ∨
      n ≤ commonCount xs (negative n) + n/h) : Direct xs n h := by
  have len := labels.length_eq
  simp only [List.length_map, List.length_range'] at len
  have pos : (sorted n).map Int.natAbs = List.range' 1 n := by
    simp [sorted,List.map_map,Function.comp_def]
  have lift (zs : Word) (k : Nat) (eq : zs.map Int.natAbs = List.range' 1 n)
      (cost : n ≤ commonCount xs zs + k) : Shared xs zs k := by
    have target := List.Perm.of_eq eq
    obtain ⟨ps,qs,l,r,p,c⟩ := shared_bonds (valid_of_labels labels)
      (valid_of_labels target) (labels.trans target.symm)
    exact ⟨ps,qs,l,r,p,by omega⟩
  exact enough.imp (lift _ _ pos) (lift _ _ (negative_labels n))

end BurntLimit
