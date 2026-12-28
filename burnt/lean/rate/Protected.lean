import rate.Scan
import InitialOrders

/-!
Relate the boundary scan to a signed layer. A candidate is read in
physical rank order using the very piece ordering of Runs.arrange.
No code for the order, exposure tree or choice of good bonds is input.
-/
namespace BurntLimit.Rate
open Boxes Runs Centers.Projection

namespace Scan

variable {n i j g : Nat} {s t : Snapshot} {before : List Word}

def read (s : Snapshot) (j : Nat) : Choice :=
  let i := (s.order.idxOf? j).getD 0
  (i, decide (i ∈ s.neg))

def signed (n : Nat) (s : Snapshot) : Order := (List.range n).map (read s)

theorem read_order (p : s.order.Perm (List.range n)) (i : Nat) (hi : i < n) :
    read s (Boxes.get s.order i) = (i,decide (i ∈ s.neg)) := by
  have len : s.order.length = n := by simpa using p.length_eq
  have h : i < s.order.length := by omega
  have nd := p.nodup_iff.mpr List.nodup_range
  have e : s.order.idxOf? (Boxes.get s.order i) = some i := by
    simp only [Boxes.get,List.getElem?_eq_getElem h,Option.getD_some]
    exact List.idxOf?_eq_some_iff.mpr ⟨h,rfl,
      fun j lt => List.pairwise_iff_getElem.mp nd j i (Nat.lt_trans lt h) h lt⟩
  simp [read,e]

private theorem at_rank (p : s.order.Perm (List.range n)) (i : Nat) (hi : i < n) :
    Boxes.get s.order i ∈ List.range n := by
  apply p.mem_iff.mp
  have h : i < s.order.length := by rw [p.length_eq,List.length_range];exact hi
  simp [Boxes.get,List.getElem?_eq_getElem h]

theorem signed_perm (p : s.order.Perm (List.range n)) :
    ((signed n s).map Prod.fst).Perm (List.range n) := by
  have h : (s.order.map (read s)).map Prod.fst = List.range n := by
    have len : s.order.length = n := by simpa using p.length_eq
    apply List.ext_getElem (by simp [len])
    intro i hi _
    have lt : i < n := by simpa [len] using hi
    have e := read_order p i lt
    unfold Boxes.get at e
    simp [List.getElem?_eq_getElem (by omega : i < s.order.length)] at e
    simp [e]
  exact ((p.symm.map _).map _).trans (h ▸ List.Perm.refl _)

private theorem subset_filter {xs ys : List Nat} (sub : xs.Sublist ys) (nd : ys.Nodup) :
    ys.filter (fun i => decide (i ∈ xs)) = xs := by
  induction sub with
  | slnil => rfl
  | cons a h ih =>
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons,if_neg (fun m => fresh (h.subset (of_decide_eq_true m))),ih d]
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

theorem injective (done : s.done = t.done) (u : s.neg.Sublist (List.range n))
    (v : t.neg.Sublist (List.range n)) (p : s.order.Perm (List.range n))
    (q : t.order.Perm (List.range n)) (e : signed n s = signed n t) : s = t := by
  have same (i) (hi : i < n) : Boxes.get s.order i = Boxes.get t.order i ∧
      decide (i ∈ s.neg) = decide (i ∈ t.neg) := by
    have one := List.map_inj_left.mp e _ (at_rank p i hi)
    rw [read_order p i hi] at one
    obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (q.mem_iff.mpr (at_rank p i hi))
    have obs : Boxes.get t.order j = Boxes.get s.order i := by
      simpa only [Boxes.get,List.getElem?_eq_getElem hj,Option.getD_some] using ej
    rw [← obs,read_order q j (by rw [q.length_eq,List.length_range] at hj; exact hj)] at one
    obtain ⟨rfl,ne⟩ := Prod.mk.inj one
    exact ⟨obs.symm,ne⟩
  have rn : s.order.length = n := by simpa using p.length_eq
  have tn : t.order.length = n := by simpa using q.length_eq
  have order : s.order = t.order := by
    apply List.ext_getElem (by omega)
    intro i hi hj
    simpa [Boxes.get,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using
      (same i (by omega)).1
  have signs : s.neg = t.neg := by
    rw [← subset_filter u List.nodup_range,← subset_filter v List.nodup_range]
    exact List.filter_congr (fun i m => (same i (List.mem_range.mp m)).2)
  cases s;cases t; simp_all only

def display (w : Word) (b : Bool) := if b then flip w else w

def piece (before : List Word) (x : Choice) :=
  display (before[x.1]?.getD []) x.2

theorem render (before : List Word) (s : Snapshot) :
    (signed before.length s).map (piece before) = arrange before s := by
  rw [signed,List.map_map]
  apply List.map_inj_left.mpr
  intro i _
  unfold piece display read
  simp only [Function.comp_apply,decide_eq_true_eq]
  rfl

theorem first_turn (w : Word) : (flip w).headD 0 = -w.getLastD 0 := by
  cases w with
  | nil => simp [flip]
  | cons x xs =>
    simp only [flip,List.headD_eq_head?_getD,List.head?_map,List.head?_reverse,
      List.getLast?_eq_some_getLast (List.cons_ne_nil x xs),List.getLastD]
    rfl

theorem turn_last (w : Word) : -(flip w).getLastD 0 = w.headD 0 := by
  rw [← first_turn,flip_flip]

def front (w : Word) (b : Bool) := (display w b).headD 0

def raw (before : List Word) (x : Choice) : Int :=
  if h : x.1 < before.length then front before[x.1] x.2
  else Int.ofNat ((before.flatten.map Int.natAbs).sum+x.1+1)

theorem occur {w : Word} (ne : w ≠ []) (b : Bool) : (front w b).natAbs ∈ w.map Int.natAbs := by
  cases b with
  | false =>
    cases w with
    | nil => contradiction
    | cons x xs => exact .head _
  | true =>
    simp only [front,display,if_true,first_turn,Int.natAbs_neg]
    apply List.mem_map_of_mem
    cases w with
    | nil => contradiction
    | cons x xs => exact List.getLast_mem ne

private theorem below {xs : List Nat} (m : i ∈ xs) : i ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with rfl|u
    · omega
    · exact Nat.le_trans (ih u) (Nat.le_add_left _ _)

structure Pieces (before : List Word) : Prop where
  valid : Valid before.flatten
  nonempty : ∀ w ∈ before, w ≠ []

theorem Pieces.abs (v : Pieces before) (hi : i < before.length) (b : Bool) :
    (raw before (i,b)).natAbs ∈ before[i].map Int.natAbs := by
  simp only [raw,dif_pos hi]
  exact occur (v.nonempty _ (List.getElem_mem hi)) b

theorem Pieces.disjoint (v : Pieces before) (hi : i < before.length) (hj : j < before.length)
    (lt : i < j) (b : Bool) :
    (raw before (i,b)).natAbs ≠ (raw before (j,b)).natAbs := by
  have nd := v.valid.1
  rw [List.map_flatten] at nd
  have dis := (List.pairwise_flatten.mp nd).2
  have h := List.pairwise_iff_getElem.mp (List.pairwise_map.mp dis) i j hi hj lt
  exact h _ (v.abs hi b) _ (v.abs hj b)

def Pieces.tips (v : Pieces before) : Tips where
  head := raw before
  distinct := by
    intro i j b eq
    have low (i) (hi : i < before.length) :
        (raw before (i,b)).natAbs ≤ (before.flatten.map Int.natAbs).sum := by
      apply below
      rw [List.map_flatten]
      exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (List.getElem_mem hi),v.abs hi b⟩
    by_cases hi : i < before.length
    · by_cases hj : j < before.length
      · rcases Nat.lt_trichotomy i j with u|u|u
        · exact (v.disjoint hi hj u b eq).elim
        · exact u
        · exact (v.disjoint hj hi u b eq.symm).elim
      · have := low i hi
        rw [eq] at this
        simp only [raw,dif_neg hj,Int.natAbs] at this; omega
    · by_cases hj : j < before.length
      · have := low j hj
        rw [← eq] at this
        simp only [raw,dif_neg hi,Int.natAbs] at this; omega
      · simp only [raw,dif_neg hi,dif_neg hj,Int.natAbs] at eq; omega

def exposed (w : Word) : List Int := [w.headD 0,-w.getLastD 0]

theorem Pieces.slots (v : Pieces before) (perm : s.order.Perm (List.range before.length)) :
    (v.tips.slots (signed before.length s).reverse).Perm (before.flatMap exposed) := by
  let xs := (signed before.length s).reverse
  have p : (xs.map Prod.fst).Perm (List.range before.length) := by
    unfold xs; rw [List.map_reverse]
    exact (List.reverse_perm _).trans (signed_perm perm)
  have readBefore : (List.range before.length).map (fun i => before[i]?.getD []) = before := by
    apply List.ext_getElem (by simp)
    intro i _ h
    simp [List.getElem?_eq_getElem h]
  let f (i : Nat) := exposed (before[i]?.getD [])
  have eq : (List.range before.length).flatMap f = before.flatMap exposed := by
    have q := congrArg (List.flatMap exposed) readBefore
    rw [List.flatMap_map] at q
    exact q
  rw [← eq]
  apply List.Perm.trans _ (p.flatMap_right f)
  rw [List.flatMap_map]
  change (v.tips.slots xs).Perm _
  unfold Tips.slots
  have sub (l : Order) (h : l ⊆ xs) :
      (l.flatMap fun x => [v.tips.last x,v.tips.head x]).Perm
        (l.flatMap (fun x => f x.1)) := by
    induction l with
    | nil => exact .nil
    | cons x l ih =>
      rw [List.flatMap_cons,List.flatMap_cons]
      apply List.Perm.append _ (ih (fun _ m => h (.tail _ m)))
      have hi := List.mem_range.mp (p.mem_iff.mp (List.mem_map_of_mem (h (.head _))))
      obtain ⟨i,b⟩ := x
      change i < before.length at hi
      cases b
      · simp only [f,exposed,tips,Tips.last,raw,dif_pos hi,front,display,Bool.not_false,
          if_true,Bool.false_eq_true,if_false,first_turn,List.getElem?_eq_getElem hi,Option.getD_some]
        exact .swap _ _ _
      · simp only [f,exposed,tips,Tips.last,raw,dif_pos hi,front,display,Bool.not_true,
          if_true,Bool.false_eq_true,if_false,first_turn,List.getElem?_eq_getElem hi,Option.getD_some]
        exact .refl _
  exact sub xs (fun _ m => m)

/-- The order supplied to this function is bottom to top. Each pair
lists the top end of the lower piece and the bottom end of its
predecessor, in that order. -/
def seams : List Word → Links
  | [] | [_] => []
  | x :: y :: xs => (x.headD 0,-y.getLastD 0) :: seams (y::xs)

theorem Pieces.seams_eq (v : Pieces before) (perm : s.order.Perm (List.range before.length)) :
    v.tips.boundaries (signed before.length s).reverse = seams (arrange before s).reverse := by
  have ends (x : Choice) (hi : x.1 < before.length) :
      v.tips.head x = (piece before x).headD 0 ∧
      v.tips.last x = -(piece before x).getLastD 0 := by
    obtain ⟨i,b⟩ := x
    change i < before.length at hi
    cases b <;> simp only [tips,Tips.last,raw,dif_pos hi,front,display,piece,
      List.getElem?_eq_getElem hi,Option.getD_some,Bool.not_false,Bool.not_true,
      if_true,Bool.false_eq_true,if_false,first_turn,turn_last] <;> exact ⟨trivial,trivial⟩
  have h (xs : Order) (sub : ∀ x ∈ xs, x.1 < before.length) :
      v.tips.boundaries xs = seams (xs.map (piece before)) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [Tips.boundaries,List.map_cons,List.map_cons,seams,(ends x (sub _ (.head _))).1,
          (ends y (sub _ (.tail _ (.head _)))).2,ih (fun _ m => sub _ (.tail _ m)),List.map_cons]
  rw [← render,← List.map_reverse]
  exact h _ (fun x mx => List.mem_range.mp ((signed_perm perm).mem_iff.mp
    (List.mem_map_of_mem (List.mem_reverse.mp mx))))

def Registered (P : Layer) (before : List Word) (done : List Nat) :=
  P.size = before.length ∧ ∀ s ∈ P.states,
    s.done = done ∧ s.neg.Sublist (List.range before.length) ∧
    s.order.Perm (List.range before.length) ∧
    (P.atState s).stack = (arrange before s).flatten

theorem initial_registered (before : List Word) (v : Nat) (cuts made : Ledger.Edges) :
    Registered (Runs.initial before v cuts made) before [] := by
  refine ⟨rfl,?_⟩
  intro s m
  obtain ⟨d,u,p⟩ := mem_initial.mp m
  exact ⟨d,u,p,rfl⟩

theorem Pieces.nodup (v : Pieces before) : (before.flatMap exposed).Nodup := by
  have nd := v.valid.1
  rw [List.map_flatten] at nd
  obtain ⟨single,pairs⟩ := List.pairwise_flatten.mp nd
  apply List.pairwise_flatMap.mpr
  constructor
  · intro w m
    have ok : Valid w := ⟨single _ (List.mem_map_of_mem m),
      fun z => v.valid.2 (List.mem_flatten.mpr ⟨w,m,z⟩)⟩
    have out := (List.nodup_append.mp (Incidences.unique_ports ok [])).1
    have ne := v.nonempty w m
    cases w with
    | nil => contradiction
    | cons => exact out
  · have side (w) (m : w ∈ before) (x) (mx : x ∈ exposed w) : x.natAbs ∈ w.map Int.natAbs := by
      rcases List.mem_cons.mp mx with rfl|u
      · exact occur (v.nonempty w m) false
      · obtain rfl := List.mem_singleton.mp u
        simpa only [front,display,if_true,first_turn] using occur (v.nonempty w m) true
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp pairs)
    intro w u mw mu dis x mx y my eq
    exact dis _ (side _ mw _ mx) _ (side _ mu _ my) (congrArg Int.natAbs eq)

end Scan
open Scan

/-- A layer in physical coordinates. The hypothesis on the continuation now
only needs a sublist of its actual seams and the short-cycle invariant. -/
def Protected (P : Layer) (g k : Nat) (accept : Point → Prop) : Prop :=
  ∃ (F : Ground) (seed : Links) (before : List Word) (done : List Nat),
    Pieces before ∧ Registered P before done ∧
    (before.flatMap exposed ++ ports seed).Nodup ∧ F.Safe g seed ∧
    ∀ x ∈ P.states, ∀ good : Links,
      let joins := seams (arrange before x).reverse
      good.Sublist joins → joins.length < good.length + k →
      (ports (good ++ seed)).Nodup → F.Safe g (good ++ seed) →
      accept (P.atState x)

theorem Protected.protection {P : Layer} {g k : Nat} {accept : Point → Prop}
    (p : Protected P g k accept) : Protection P g k accept := by
  obtain ⟨F,seed,before,done,v,⟨size,data⟩,free,safe,ok⟩ := p
  refine ⟨v.tips.rule F g seed,signed before.length,?_,?_,?_⟩
  · intro x mx y my e
    obtain ⟨a,u,r,_⟩ := data x mx
    obtain ⟨b,w,t,_⟩ := data y my
    exact Scan.injective (a.trans b.symm) u w r t e
  · intro x mx
    rw [size]
    exact signed_perm (data x mx).2.2.1
  · intro x mx few
    have perm := (data x mx).2.2.1
    have nd := ((v.slots perm).append_right (ports seed)).symm.nodup free
    obtain ⟨good,sub,few',d,endSafe⟩ := v.tips.protect F g seed nd safe few
    rw [v.seams_eq perm] at sub few'
    exact ok _ mx good sub few' d endSafe

/-- The first exposure has no earlier temporary edges. In particular
the signed ends of a singleton piece are distinct by validity. -/
theorem Protected.initial {before : List Word} {value g k : Nat} {cuts made : Ledger.Edges}
    {accept : Point → Prop} (F : Ground) (v : Pieces before)
    (ok : ∀ s ∈ (Runs.initial before value cuts made).states, ∀ good : Links,
      let joins := seams (arrange before s).reverse
      good.Sublist joins → joins.length < good.length + k →
      (ports good).Nodup → F.Safe g good →
      accept ((Runs.initial before value cuts made).atState s)) :
    Protected (Runs.initial before value cuts made) g k accept := by
  refine ⟨F,[],before,[],v,initial_registered _ _ _ _,by simpa [ports] using v.nodup,
    F.empty g,?_⟩
  simpa only [List.append_nil] using ok

end BurntLimit.Rate
