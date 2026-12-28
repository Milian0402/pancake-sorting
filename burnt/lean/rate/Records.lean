import rate.Readings

/-!
The names of actual clock events determine the common-end table.
Only physical ends still serving both schedules enter the matching.
-/
namespace BurntLimit.Rate
open Centers.Projection Batching Ledger Splices Tally Blocks Pairing Payment Incidences

open Readings Clocks
variable {xs ys : Word} {h i N A W : Nat} {red blue E F base : Edges}
    {a : Roster red E h} {b : Roster blue F h}
    {cols : Columns} {fired : List Nat}

variable {x : Trim a} {y : Trim b} {ds la lb : Word}
    {J K : Nat} {keys : List Balance.Key} {es : List End} {ws : List Wheel}

def sharedTip (x : Trim a) (y : Trim b) (ds : Word) (j : Nat) :=
  decide (label ds j ∈ tips a.out x.live ∧ label ds j ∈ tips b.out y.live)

def roleOf (ts : Tokens) (j : Nat) : Bool × Bool :=
  match ts.lookup j with
  | none => (false,false)
  | some z => (z.timed.slot.p,z.timed.slot.q.dir)

theorem agree {ts : Tokens} (nd : (ts.map Prod.fst).Nodup) : Signs ts (roleOf ts) := by
  intro j z m
  have found : ts.lookup j = some z := by
    induction ts with
    | nil => contradiction
    | cons p ps ih =>
      rw [List.map_cons,List.nodup_cons] at nd
      rcases List.mem_cons.mp m with rfl|u
      · simp
      · have neq : p.1 ≠ j := by
          intro e
          exact nd.1 (List.mem_map.mpr ⟨_,u,e.symm⟩)
        obtain ⟨k,r⟩ := p
        have no : (j == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm neq)
        simp [List.lookup,no,ih nd.2 u]
  simp [roleOf,found]

/-- Name each finite clock reading by the real physical end it serves.
On the intersection of the surviving roles the signs and ticks must
be those of the corresponding visits. No aggregate sums are specified. -/
structure Records (x : Trim a) (y : Trim b) (ds : Word)
    (J K : Nat) (keys : List Balance.Key) (ws : List Wheel) (es : List End) (i : Nat) where
  ts : Tokens
  names : (ts.map Prod.fst).Nodup
  inside : ts.map Prod.fst ⊆ List.range ds.length
  actual : ts.map Prod.snd = es.filterMap (fun e => e.role (atTrial ws i))
  both : ∀ j < ds.length, sharedTip x y ds j = true →
    ∃ z, (j,z) ∈ ts ∧ (tick (atTrial ws i) z).1 < J ∧
      (tick (atTrial ws i) z).2.1 ∈ keys ∧ (tick (atTrial ws i) z).2.2 < J+K ∧
      Arrows.Has x ds j z.timed.slot.p ∧ Arrows.Has y ds j z.timed.slot.q.dir

def startName (ds gaps : Word) (j : Nat) := ds.idxOf (label gaps j)

theorem splitting {m : Edges} (nd : ds.Nodup) (ne : xs ≠ [])
    (p : ds.Perm (exposedEnds xs x m)) {j : Nat} (lt : j < ds.length) :
    label ds j ∈ tips a.out x.live ∨
    ∃ k < 2*(1+(x.separated m).length), startName ds (missing xs x m) k = j := by
  have hit : label ds j ∈ ds := by
    simpa only [label_map] using List.mem_map_of_mem (f := label ds) (List.mem_range.mpr lt)
  rcases List.mem_append.mp (p.subset hit) with a|b
  · exact .inl a
  right
  refine ⟨(missing xs x m).idxOf (label ds j),?_,?_⟩
  · rw [← missing_size ne]
    exact List.idxOf_lt_length_iff.mpr b
  · rw [startName,label_find b,find_label nd lt]

def columns (J K : Nat) (keys : List Balance.Key) (ws : List Wheel) (es : List End) :=
  (board J K keys).map (scale ws es)

structure Hardware (xs ys : Word) (x : Trim a) (y : Trim b) (N : Nat)
    (la lb ds : Word) : Prop where
  neX : xs ≠ []
  neY : ys ≠ []
  left : ds.Perm (exposedEnds xs x y.lost)
  right : ds.Perm (exposedEnds ys y x.lost)
  distinct : ds.Nodup
  size : ds.length = 2*(N-x.saved.length-y.saved.length)
  redGraph : Graph x la ds
  blueGraph : Graph y lb ds

namespace Records
variable (data : Records x y ds J K keys ws es i)
    (gear : Hardware xs ys x y N la lb ds) (unique : keys.Nodup)

def groups := (grid J K keys).map (bin (atTrial ws i) data.ts)

theorem present {j : Nat} (lt : j < ds.length) (use : sharedTip x y ds j = true) :
    j ∈ data.groups.flatten ∧
    Arrows.Has x ds j (roleOf data.ts j).1 ∧ Arrows.Has y ds j (roleOf data.ts j).2 := by
  obtain ⟨z,m,a,b,c,p,q⟩ := data.both j lt use
  rw [agree data.names _ _ m]
  exact ⟨List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (member.mpr ⟨a,b,c⟩),mem_bin.mpr ⟨z,m,rfl⟩⟩,p,q⟩

theorem sub : data.groups.flatten ⊆ List.range ds.length := by
  intro j hj
  obtain ⟨l,m,h⟩ := List.mem_flatten.mp hj
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨z,p,_⟩ := mem_bin.mp h
  exact data.inside (List.mem_map.mpr ⟨_,p,rfl⟩)

def table (gear : Hardware xs ys x y N la lb ds) (unique : keys.Nodup) :
    Table (columns J K keys ws es) i (N-x.saved.length-y.saved.length)
      (1+(x.separated y.lost).length) (1+(y.separated x.lost).length) (radius h) where
  a := gear.redGraph.frame
  b := gear.blueGraph.frame
  roles := roleOf data.ts
  before := data.groups
  once := Readings.once data.names (Readings.unique J K unique)
  inside := by rw [← gear.size]; exact data.sub
  sums := totals (agree data.names) ws es J K i keys data.actual
  live := sharedTip x y ds
  startA := startName ds (missing xs x y.lost)
  startB := startName ds (missing ys y x.lost)
  covers := by
    intro j lt
    rw [← gear.size] at lt
    rcases splitting gear.distinct gear.neX gear.left lt with l|m
    · rcases splitting gear.distinct gear.neY gear.right lt with r|n
      · have use : sharedTip x y ds j = true := decide_eq_true ⟨l,r⟩
        exact .inl ⟨(data.present lt use).1,use⟩
      · exact .inr (.inr n)
    · exact .inr (.inl m)

private theorem accepted {r : Roles} {avoid : Avoid} {cs : List (List Nat)} {js : History}
    (p : Built r avoid cs js) :
    (∀ e ∈ js, r e.2 = opposite (r e.1)) ∧ ends js ⊆ cs.flatten := by
  induction p with
  | nil => exact ⟨by simp,by simp [ends]⟩
  | step prior c l q opp _ ih =>
    refine ⟨?_,?_⟩
    · intro e m
      rcases List.mem_cons.mp m with rfl|u
      · exact opp
      · exact ih.1 _ u
    · intro z m
      rw [ends] at m
      rcases List.mem_cons.mp m with rfl|u
      · exact List.mem_flatten.mpr ⟨_,c,l⟩
      rcases List.mem_cons.mp u with rfl|u
      · exact List.mem_flatten.mpr ⟨_,c,q⟩
      · exact ih.2 u

theorem support (gear : Hardware xs ys x y N la lb ds) (unique : keys.Nodup) :
    let t := data.table gear unique
    Arrows.Supported x ds (fun j => (roleOf data.ts j).1) t.joins ∧
    Arrows.Supported y ds (fun j => (roleOf data.ts j).2) t.joins := by
  intro t
  obtain ⟨group,nd,_⟩ := t.count
  obtain ⟨opp,sub⟩ := accepted group
  have roles (j) (m : j ∈ ends t.joins) :
      Arrows.Has x ds j (roleOf data.ts j).1 ∧ Arrows.Has y ds j (roleOf data.ts j).2 := by
    have live := sub m
    rw [Table.cells,← List.filter_flatten] at live
    obtain ⟨mem,ok⟩ := List.mem_filter.mp live
    exact (data.present (List.mem_range.mp (data.sub mem)) ok).2
  exact ⟨⟨gear.distinct,nd,fun e m => congrArg Prod.fst (opp e m),fun j m => (roles j m).1⟩,
         ⟨gear.distinct,nd,fun e m => congrArg Prod.snd (opp e m),fun j m => (roles j m).2⟩⟩

def input (gear : Hardware xs ys x y N la lb ds) (unique : keys.Nodup) :
    let t := data.table gear unique
    x.Matching (connections (label ds) t.joins) t.a t.joins :=
  Arrows.Supported.matching gear.redGraph (data.support gear unique).1

def goal (gear : Hardware xs ys x y N la lb ds) (unique : keys.Nodup) :
    let t := data.table gear unique
    y.Matching (connections (label ds) t.joins) t.b t.joins :=
  Arrows.Supported.matching gear.blueGraph (data.support gear unique).2

end Records

end BurntLimit.Rate
